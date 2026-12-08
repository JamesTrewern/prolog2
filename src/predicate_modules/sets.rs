//! Built-in set predicates.
//!
//! Sets in Prolog² are unordered, duplicate-free collections written with
//! curly braces: `{a, b, c}`.  On the heap they are stored as
//! `(Tag::Set, length)` followed by `length` element cells.
//!
//! Set unification is equality-only (no variable binding) because the lack of
//! element ordering makes correct binding impossible when two or more variables
//! are present.  Predicates like `member/2` that need to enumerate choices use
//! `PredReturn::Choices` to create backtrackable alternatives.

use super::{utils::*, PredReturn, PredicateModule};
use crate::app::SymbolDB;
use crate::bindings::VarBind::Addr;
use crate::{
    heap::{Heap, QueryHeap, Tag},
    hypothesis::ActiveHypothesis,
    predicate_modules::maths::Number,
    program::PredicateTable,
    ResolutionConfig,
};

// ── Internal helpers ──────────────────────────────────────────────────────────

/// The element addresses of the set at `addr`, or `None` if it is not a set.
///
/// Elements are read with [`read_structure_addrs`], which walks each one by
/// its length rather than assuming a cell apiece, so a set may hold compound
/// terms: `{f(a), b}` reads as two elements.
fn read_set(heap: &QueryHeap, addr: usize) -> Option<Vec<usize>> {
    match resolve_to_cell(heap, addr) {
        (Tag::Set, _) => read_structure_addrs(heap, addr),
        _ => None,
    }
}

/// Is `elem` structurally equal to any member of `elements`?
fn set_contains(heap: &QueryHeap, elements: &[usize], elem: usize) -> bool {
    elements.iter().any(|&member| heap.term_equal(member, elem))
}

/// Read both set arguments of a three-argument predicate.
fn read_two_sets(heap: &QueryHeap, goal: usize) -> Option<(Vec<usize>, Vec<usize>)> {
    let first = read_set(heap, goal_arg(heap, goal, 0))?;
    let second = read_set(heap, goal_arg(heap, goal, 1))?;
    Some((first, second))
}

/// Build `elements` into a set and unify it with the goal's third argument.
///
/// Every binary set operation ends this way: the result argument may be
/// unbound, in which case it takes the new set, or already bound, in which
/// case it has to match.
fn finish_set_result(
    heap: &mut QueryHeap,
    goal: usize,
    elements: &[usize],
    symbols: &SymbolDB,
) -> PredReturn {
    let result = goal_arg(heap, goal, 2);
    let new_set = build_set(heap, elements, symbols);
    unify_with_term(heap, result, new_set)
}

fn factorial(mut n: usize) -> usize {
    let mut res = 1;
    while n > 1 {
        res *= n;
        n -= 1;
    }
    res
}

fn n_choose_r(n: usize, r: usize) -> usize {
    factorial(n) / ((factorial(r)) * factorial(n - r))
}

/// Every `k`-element combination of `elems`, flattened end to end.
///
/// The result holds `k` addresses per combination, so combination `i` is
/// `result[i * k..(i + 1) * k]`. Returns empty when `k` is zero or larger
/// than the input.
fn combinations(elems: &[usize], k: usize) -> Vec<usize> {
    if k == 0 || k > elems.len() {
        return vec![];
    }
    let num_sub_sets = n_choose_r(elems.len(), k);
    let mut result = Vec::with_capacity(k * num_sub_sets);
    let mut sub_set = Vec::with_capacity(k);
    combo_rec(elems, k, &mut sub_set, &mut result);
    result
}

fn combo_rec(elems: &[usize], k: usize, sub_set: &mut Vec<usize>, result: &mut Vec<usize>) {
    if sub_set.len() == k {
        result.extend_from_slice(sub_set);
        return;
    }
    for (i, &elem) in elems.iter().enumerate() {
        sub_set.push(elem);
        combo_rec(&elems[i + 1..], k, sub_set, result);
        sub_set.pop();
    }
}

// ── Predicates ────────────────────────────────────────────────────────────────

/// `set_member(?Elem, +Set)` — Elem is a member of Set.
///
/// If `Elem` is bound this is a membership check. If it is unbound, every
/// element is offered as a [`PredReturn::Choices`] alternative, so
/// backtracking enumerates the set.
pub fn set_member_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    _: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let elem = goal_arg(heap, goal, 0);
    let Some(elements) = read_set(heap, goal_arg(heap, goal, 1)) else {
        return PredReturn::False;
    };

    let (Tag::Var, var_id) = resolve_to_cell(heap, elem) else {
        return set_contains(heap, &elements, elem).into();
    };

    if elements.is_empty() {
        return PredReturn::False;
    }
    PredReturn::Choices(
        elements
            .into_iter()
            .map(|element| (vec![(var_id, Addr(element))], vec![]))
            .collect(),
    )
}

/// `subset(?SubSet, +Set, +Size)` — SubSet is a subset of Set with exactly
/// Size elements.
///
/// With `SubSet` bound this checks that it has `Size` elements and that all
/// of them are in `Set`. With `SubSet` unbound, every `Size`-element subset
/// is offered as an alternative.
///
/// Fails if `Size` is not an integer or exceeds the size of `Set`.
pub fn subset_sized(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let size_arg = resolve_to_cell(heap, goal_arg(heap, goal, 2));
    let Ok(Number::Int(size)) = Number::try_from(size_arg) else {
        return PredReturn::False;
    };
    if size < 0 {
        return PredReturn::False;
    }
    let size = size as usize;

    let Some(elements) = read_set(heap, goal_arg(heap, goal, 1)) else {
        return PredReturn::False;
    };
    if size > elements.len() {
        return PredReturn::False;
    }

    let subset_arg = goal_arg(heap, goal, 0);
    let (Tag::Var, var_id) = resolve_to_cell(heap, subset_arg) else {
        // Check mode: the right cardinality, and every element present.
        let Some(subset) = read_set(heap, subset_arg) else {
            return PredReturn::False;
        };
        return (subset.len() == size
            && subset
                .iter()
                .all(|&elem| set_contains(heap, &elements, elem)))
        .into();
    };

    if size == 0 {
        let empty = build_set(heap, &[] as &[usize], symbols);
        return PredReturn::bind_addr(heap, var_id, empty);
    }

    // Each subset is built up front and offered as one alternative. Cells
    // belonging to alternatives that are never taken are unreachable rather
    // than wrong, and go away when the heap is truncated on backtracking.
    let combos = combinations(&elements, size);
    let alternatives: Vec<_> = combos
        .chunks(size)
        .map(|combo| {
            let subset = build_set(heap, combo, symbols);
            (vec![(var_id, Addr(subset))], vec![])
        })
        .collect();

    if alternatives.is_empty() {
        return PredReturn::False;
    }
    PredReturn::Choices(alternatives)
}

/// `set_union(+Set1, +Set2, ?Result)` — Result is the union of Set1 and Set2.
pub fn set_union_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some((first, second)) = read_two_sets(heap, goal) else {
        return PredReturn::False;
    };
    // `build_set` drops duplicates, so the two can simply be concatenated.
    let mut union = first;
    union.extend(second);
    finish_set_result(heap, goal, &union, symbols)
}

/// `set_intersection(+Set1, +Set2, ?Result)` — Result is the intersection.
pub fn set_intersection_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some((first, second)) = read_two_sets(heap, goal) else {
        return PredReturn::False;
    };
    let common: Vec<usize> = first
        .into_iter()
        .filter(|&elem| set_contains(heap, &second, elem))
        .collect();
    finish_set_result(heap, goal, &common, symbols)
}

/// `set_difference(+Set1, +Set2, ?Result)` — Result is Set1 without the
/// elements of Set2.
pub fn set_difference_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some((first, second)) = read_two_sets(heap, goal) else {
        return PredReturn::False;
    };
    let difference: Vec<usize> = first
        .into_iter()
        .filter(|&elem| !set_contains(heap, &second, elem))
        .collect();
    finish_set_result(heap, goal, &difference, symbols)
}

/// `set_symmetric_difference(+Set1, +Set2, ?Result)` — the elements in one
/// set but not both.
pub fn set_symdiff_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some((first, second)) = read_two_sets(heap, goal) else {
        return PredReturn::False;
    };
    let mut symmetric: Vec<usize> = first
        .iter()
        .copied()
        .filter(|&elem| !set_contains(heap, &second, elem))
        .collect();
    symmetric.extend(
        second
            .iter()
            .copied()
            .filter(|&elem| !set_contains(heap, &first, elem)),
    );
    finish_set_result(heap, goal, &symmetric, symbols)
}

/// `set_size(+Set, ?N)` — N is the number of elements in Set.
pub fn set_size_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    _: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some(elements) = read_set(heap, goal_arg(heap, goal, 0)) else {
        return PredReturn::False;
    };
    unify_with_int(heap, goal_arg(heap, goal, 1), elements.len() as isize)
}

/// `set_add(+Set, +Elem, ?Result)` — Result is Set with Elem added, which is
/// Set itself if Elem is already a member.
pub fn set_add_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some(mut elements) = read_set(heap, goal_arg(heap, goal, 0)) else {
        return PredReturn::False;
    };
    let elem = goal_arg(heap, goal, 1);

    // Pushed unconditionally: `build_set` would drop it as a duplicate
    // anyway, so an already-present element needs no special case.
    if !set_contains(heap, &elements, elem) {
        elements.push(elem);
    }
    finish_set_result(heap, goal, &elements, symbols)
}

/// `set_del(+Set, +Elem, ?Result)` — Result is Set without Elem.
pub fn set_del_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some(elements) = read_set(heap, goal_arg(heap, goal, 0)) else {
        return PredReturn::False;
    };
    let elem = goal_arg(heap, goal, 1);
    let remaining: Vec<usize> = elements
        .into_iter()
        .filter(|&member| !heap.term_equal(member, elem))
        .collect();
    finish_set_result(heap, goal, &remaining, symbols)
}

/// `set_to_list(+Set, ?List)` — List holds the elements of Set.
pub fn set_to_list_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some(elements) = read_set(heap, goal_arg(heap, goal, 0)) else {
        return PredReturn::False;
    };
    let list_arg = goal_arg(heap, goal, 1);
    let list = build_list(heap, &elements, symbols);
    unify_with_term(heap, list_arg, list)
}

/// `list_to_set(+List, ?Set)` — Set holds the elements of List with
/// duplicates removed.
pub fn list_to_set_pred(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    let Some(elements) = read_list_addrs(heap, goal_arg(heap, goal, 0)) else {
        return PredReturn::False;
    };
    let set_arg = goal_arg(heap, goal, 1);
    let new_set = build_set(heap, &elements, symbols);
    unify_with_term(heap, set_arg, new_set)
}

// ── Module registration ───────────────────────────────────────────────────────

pub static SETS: PredicateModule = (
    &[
        ("set_member", 2, set_member_pred),
        ("set_union", 3, set_union_pred),
        ("set_intersection", 3, set_intersection_pred),
        ("set_difference", 3, set_difference_pred),
        ("set_symmetric_difference", 3, set_symdiff_pred),
        ("set_size", 2, set_size_pred),
        ("set_add", 3, set_add_pred),
        ("set_del", 3, set_del_pred),
        ("set_to_list", 2, set_to_list_pred),
        ("list_to_set", 2, list_to_set_pred),
        ("subset", 3, subset_sized),
    ],
    &[include_str!("../../builtins/sets.pl")],
);

// ── Tests ─────────────────────────────────────────────────────────────────────

#[cfg(test)]
#[path = "../../unit_tests/predicate_modules/sets.rs"]
mod tests;

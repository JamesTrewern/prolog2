use crate::app::SymbolDB;
use crate::bindings::VarBind::Addr;
use crate::{
    heap::{Heap, QueryHeap, Tag::*},
    hypothesis::ActiveHypothesis,
    program::{PredicateTable, MAX_ARG},
    resolution::unify,
    ResolutionConfig,
};

use super::{utils::*, PredReturn, PredicateModule};

// ---------------------------------------------------------------------------
// Unification / equality
// ---------------------------------------------------------------------------

/// `==/2`: structural equality without unification.
pub fn equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    heap.term_equal(goal + 2, goal + 3).into()
}

/// `=\=/2`: structural inequality without unification.
pub fn not_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (!heap.term_equal(goal + 2, goal + 3)).into()
}

/// `\=/2`: succeeds if the two terms cannot be unified.
pub fn not_unify(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    unify(heap, goal + 2, goal + 3, 63).is_none().into()
}

// ---------------------------------------------------------------------------
// =.. (univ)
// ---------------------------------------------------------------------------

/// `=../2`: convert between a compound term and a list of its functor + args.
pub fn univ(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    symbols: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    let ((comp_tag, comp_value), comp_addr) =
        resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));
    let ((lis_tag, lis_value), lis_addr) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1));
    match (comp_tag, lis_tag) {
        (Comp, Lis) => {
            // Build the equivalent list from compound args, then unify with
            // the existing list. Handles ground lists, partial lists with
            // variable tails, and variables in elements all in one shot.
            let comp_arg_addrs = heap.str_args(comp_addr);
            let built_list = build_list(heap, &comp_arg_addrs, symbols);
            match unify(heap, built_list, lis_addr, MAX_ARG) {
                Some(sub) => PredReturn::Success(sub.bound_vars, vec![]),
                None => false.into(),
            }
        }
        (Comp, Var) => {
            let comp_arg_addrs = heap.str_args(comp_addr);
            let new_list_addr = build_list(heap, &comp_arg_addrs, symbols);
            heap.bind(lis_value, Addr(new_list_addr));
            [lis_value].into()
        }
        (Var, Lis) => {
            let Some(addrs) = read_list_addrs(heap, lis_addr) else {
                return false.into();
            };
            let new_comp_addr = build_compound(heap, &addrs, symbols);
            heap.bind(comp_value, Addr(new_comp_addr));
            [comp_value].into()
        }
        _ => false.into(),
    }
}

// ---------------------------------------------------------------------------
// Type checks
// ---------------------------------------------------------------------------

/// `is_var/1`: succeeds if the argument is an unbound variable.
pub fn is_var(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Var).into()
}

pub fn non_var(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    // goal_arg already derefs, so a Ref cell at this point is always unbound.
    (heap[goal_arg(heap, goal, 0)].0 != Var).into()
}

/// `is_const/1`: succeeds if the argument is a constant (atom).
pub fn is_const(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (heap[goal_arg(heap, goal, 0)].0 == Con).into()
}

/// `is_const/1`: succeeds if the argument is a constant (atom).
pub fn valid_functor(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    let tag = heap[goal_arg(heap, goal, 0)].0;
    (tag == Con || tag == Var).into()
}

/// `is_int/1`: succeeds if the argument is an integer.
pub fn is_int(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (heap[goal_arg(heap, goal, 0)].0 == Int).into()
}

/// `is_float/1`: succeeds if the argument is a float.
pub fn is_float(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (heap[goal_arg(heap, goal, 0)].0 == Flt).into()
}

/// `is_number/1`: succeeds if the argument is an integer or a float.
pub fn is_number(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    matches!(heap[goal_arg(heap, goal, 0)], (Int, _) | (Flt, _)).into()
}

/// `is_string/1`: succeeds if the argument is a string literal.
pub fn is_string(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (heap[goal_arg(heap, goal, 0)].0 == Stri).into()
}

/// `is_compound/1`: succeeds if the argument is a compound term (functor + args).
pub fn is_atomic(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (![Comp, Tup, Set, Lis].contains(&resolve_to_cell(heap, goal_arg(heap, goal, 0)).0)).into()
}

/// `is_compound/1`: succeeds if the argument is a compound term (functor + args).
pub fn is_compound(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Comp).into()
}

/// `is_tup/1`: succeeds if the argument is a tuple.
pub fn is_tup(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Tup).into()
}

/// `is_set/1`: succeeds if the argument is a set.
pub fn is_set(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Set).into()
}

/// `is_list/1`: succeeds if the argument is a proper list (including `[]`).
pub fn is_list(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    let addr = goal_arg(heap, goal, 0);
    match heap[addr] {
        (ELis, _) => PredReturn::True,
        (Lis, _) => read_list_addrs(heap, addr).is_some().into(),
        _ => PredReturn::False,
    }
}

// ---------------------------------------------------------------------------
// Module registration
// ---------------------------------------------------------------------------

pub static DEFAULTS: PredicateModule = (
    &[
        // Unification / equality
        ("==", 2, equal),
        ("=\\=", 2, not_equal),
        ("\\=", 2, not_unify),
        ("=..", 2, univ),
        // Type checks
        ("var", 1, is_var),
        ("nonvar", 1, non_var),
        ("const", 1, is_const),
        ("valid_functor", 1, valid_functor),
        ("int", 1, is_int),
        ("float", 1, is_float),
        ("number", 1, is_number),
        ("string", 1, is_string),
        ("compound", 1, is_compound),
        ("tup", 1, is_tup),
        ("set", 1, is_set),
        ("list", 1, is_list),
    ],
    &[include_str!("../../builtins/defaults.pl")],
);

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
#[path = "../../unit_tests/predicate_modules/defaults.rs"]
mod tests;

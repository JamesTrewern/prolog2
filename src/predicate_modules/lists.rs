//! The list predicate module, [`LISTS`]. Part of `STANDARD_MODULES`.
//!
//! A list is a chain of `(Lis, 0)` cells, each followed inline by its head and
//! its tail, ending in `ELis`. `[a, b]` is stored as `(Lis, 0) | a | (Lis, 0) |
//! b | ELis`. A partial list such as `[a | T]` has a `Var` cell as its last
//! tail.

use crate::app::AppState;
use crate::term_utils::*;
use std::borrow::Cow;

use super::{maths::Number, utils::*, PredReturn, PredicateModule};
use crate::{
    heap::{Heap, QueryHeap, Tag::*, EMPTY_LIS, LIS},
    hypothesis::ActiveHypothesis,
};

// ── Predicates ────────────────────────────────────────────────────────────────

/// `length(+List, ?N)` — N is the number of elements in List.
///
/// Modes:
/// - `length(+List, -N)` — count elements and bind N.
/// - `length(+List, +N)` — check that the list has exactly N elements.
///
/// Fails for partial or improper lists.
pub fn length(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    let len_arg = resolve_to_cell(heap, goal_arg(heap, goal, 1));

    let len = match resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0)) {
        (LIS, list_addr) => match read_list_addrs(heap, list_addr) {
            Some(addrs) => addrs.len(),
            None => return false.into(),
        },
        (EMPTY_LIS, _) => 0,
        _ => return false.into(),
    };

    match len_arg {
        (Var, var_id) => {
            let int_addr = heap.heap_push((Int, len));
            PredReturn::bind_addr(heap, var_id, int_addr)
        }
        (Int, v) => (len == v).into(),
        _ => false.into(),
    }
}

/// `sort(+List, -Sorted)` — Sorted is a sorted copy of List.
///
/// All elements must be of a uniform type:
/// - `Int` / `Flt` — sorted numerically.
/// - `Con` / `Stri` — sorted lexicographically.
///
/// The output argument must be an unbound variable. Fails for mixed-type
/// lists, partial lists, or a bound output argument.
pub fn sort(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let (Var, var_id) = resolve_to_cell(heap, goal_arg(heap, goal, 1)) else {
        return false.into();
    };

    let Some(element_addrs) = read_list_addrs(heap, goal_arg(heap, goal, 0)) else {
        return false.into();
    };

    if element_addrs.is_empty() {
        let empty = heap.heap_push((ELis, 0));
        return PredReturn::bind_addr(heap, var_id, empty);
    }

    let first_tag = resolve_to_cell(heap, element_addrs[0]).0;
    match first_tag {
        Flt | Int => {
            if !element_addrs
                .iter()
                .all(|&a| matches!(resolve_to_cell(heap, a).0, Flt | Int))
            {
                return false.into();
            }
            let mut indexed: Vec<(usize, Number)> = element_addrs
                .into_iter()
                .map(|a| (a, Number::from_cell(resolve_to_cell(heap, a))))
                .collect();
            indexed.sort_by(|(_, n1), (_, n2)| {
                n1.partial_cmp(n2).unwrap_or(std::cmp::Ordering::Equal)
            });
            let sorted_addrs: Vec<usize> = indexed.into_iter().map(|(a, _)| a).collect();
            let list_addr = build_list(heap, &sorted_addrs, symbols);
            PredReturn::bind_addr(heap, var_id, list_addr)
        }
        Stri | Con => {
            if !element_addrs
                .iter()
                .all(|&a| matches!(resolve_to_cell(heap, a).0, Stri | Con))
            {
                return false.into();
            }
            let mut indexed: Vec<(usize, Cow<str>)> = element_addrs
                .into_iter()
                .map(|a| {
                    let s = match resolve_to_cell(heap, a) {
                        (Stri, idx) => Cow::Borrowed(symbols.string(idx)),
                        (Con, id) => const_string(id, symbols),
                        _ => unreachable!("sort: tag changed unexpectedly"),
                    };
                    (a, s)
                })
                .collect();
            indexed.sort_by(|(_, s1), (_, s2)| s1.cmp(s2));
            let sorted_addrs: Vec<usize> = indexed.into_iter().map(|(a, _)| a).collect();
            let list_addr = build_list(heap, &sorted_addrs, symbols);
            PredReturn::bind_addr(heap, var_id, list_addr)
        }
        _ => false.into(),
    }
}

// ── Module registration ───────────────────────────────────────────────────────

pub static LISTS: PredicateModule = (
    &[("length", 2, length), ("sort", 2, sort)],
    &[include_str!("../../builtins/lists.pl")],
);

// ── Tests ─────────────────────────────────────────────────────────────────────

#[cfg(test)]
#[path = "../../unit_tests/predicate_modules/lists.rs"]
mod tests;

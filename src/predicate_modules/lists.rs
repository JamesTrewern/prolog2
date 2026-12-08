//! Built-in list predicates.
//!
//! Lists in Prolog² are singly-linked cons cells terminated by `ELis`.
//! A proper list `[a, b, c]` is stored as:
//!   `(Lis, ptr) → head | (Lis, ptr) → head | … | (ELis, 0)`
//! Partial lists like `[a | T]` have a `Ref` cell as the tail.

use crate::app::SymbolDB;
use std::sync::Arc;

use super::{maths::Number, utils::*, PredReturn, PredicateModule};
use crate::bindings::VarBind::Addr;
use crate::{
    heap::{Heap, QueryHeap, Tag::*, EMPTY_LIS, LIS},
    hypothesis::ActiveHypothesis,
    program::PredicateTable,
    ResolutionConfig,
};

// ── Predicates ────────────────────────────────────────────────────────────────

/// `length(+List, ?N)` — N is the number of elements in List.
///
/// Modes:
/// - `length(+List, -N)` — count elements and bind N.
/// - `length(+List, +N)` — check that the list has exactly N elements.
///
/// Fails for partial or improper lists.
pub fn length(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: &PredicateTable,
    _: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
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
            heap.bind(var_id, Addr(int_addr));
            [var_id].into()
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
    _: &PredicateTable,
    symbols: &SymbolDB,
    _: ResolutionConfig,
) -> PredReturn {
    let (Var, var_id) = resolve_to_cell(heap, goal_arg(heap, goal, 1)) else {
        return false.into();
    };

    let Some(element_addrs) = read_list_addrs(heap, goal_arg(heap, goal, 0)) else {
        return false.into();
    };

    if element_addrs.is_empty() {
        let empty = heap.heap_push((ELis, 0));
        heap.bind(var_id, Addr(empty));
        return [var_id].into();
    }

    let first_tag = heap[element_addrs[0]].0;
    match first_tag {
        Flt | Int => {
            if !element_addrs
                .iter()
                .all(|&a| matches!(heap[a].0, Flt | Int))
            {
                return false.into();
            }
            let mut indexed: Vec<(usize, Number)> = element_addrs
                .into_iter()
                .map(|a| (a, Number::from_cell(heap[a])))
                .collect();
            indexed.sort_by(|(_, n1), (_, n2)| {
                n1.partial_cmp(n2).unwrap_or(std::cmp::Ordering::Equal)
            });
            let sorted_addrs: Vec<usize> = indexed.into_iter().map(|(a, _)| a).collect();
            let list_addr = build_list(heap, &sorted_addrs, symbols);
            heap.bind(var_id, Addr(list_addr));
            [var_id].into()
        }
        Stri | Con => {
            if !element_addrs
                .iter()
                .all(|&a| matches!(heap[a].0, Stri | Con))
            {
                return false.into();
            }
            let mut indexed: Vec<(usize, Arc<str>)> = element_addrs
                .into_iter()
                .map(|a| {
                    let s = match heap[a] {
                        (Stri, idx) => symbols.get_string(idx),
                        (Con, id) => symbols.get_const(id),
                        _ => unreachable!("sort: tag changed unexpectedly"),
                    };
                    (a, s)
                })
                .collect();
            indexed.sort_by(|(_, s1), (_, s2)| s1.cmp(s2));
            let sorted_addrs: Vec<usize> = indexed.into_iter().map(|(a, _)| a).collect();
            let list_addr = build_list(heap, &sorted_addrs, symbols);
            heap.bind(var_id, Addr(list_addr));
            [var_id].into()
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

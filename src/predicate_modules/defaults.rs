//! The default predicate module, [`DEFAULTS`]: term comparison (`==`, `=\=`,
//! `\=`), `=../2` and the type checks such as `var/1` and `compound/1`.
//!
//! Part of `STANDARD_MODULES`, which `App::default` and a config file load.
//! Each function reads its arguments with the helpers in `utils`.

use crate::app::AppState;
use crate::term_utils::*;
use crate::{
    heap::{Heap, QueryHeap, Tag::*},
    hypothesis::ActiveHypothesis,
    program::MAX_ARG_COUNT,
    resolution::unify,
};

use super::{utils::*, PredReturn, PredicateModule};

// ---------------------------------------------------------------------------
// Unification / equality
// ---------------------------------------------------------------------------

/// `==/2`: structural equality without unification.
pub fn equal(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    heap.term_equal(goal_arg(heap, goal, 0), goal_arg(heap, goal, 1))
        .into()
}

/// `=\=/2`: structural inequality without unification.
pub fn not_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    (!heap.term_equal(goal_arg(heap, goal, 0), goal_arg(heap, goal, 1))).into()
}

/// `\=/2`: succeeds if the two terms cannot be unified.
pub fn not_unify(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    let (lhs, rhs) = (goal_arg(heap, goal, 0), goal_arg(heap, goal, 1));
    match unify(heap, lhs, rhs, MAX_ARG_COUNT) {
        Some(substitution) => {
            heap.unbind(&substitution.bound_vars);
            PredReturn::False
        }
        None => PredReturn::True,
    }
}

// ---------------------------------------------------------------------------
// =.. (univ)
// ---------------------------------------------------------------------------

/// `=../2`: convert between a compound term and a list of its functor + args.
pub fn univ(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let ((func_tag, func_value), func_addr) =
        resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));
    let ((lis_tag, lis_value), lis_addr) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1));
    match (func_tag, lis_tag) {
        (Func, Lis) => {
            // Build the equivalent list from compound args, then unify with
            // the existing list. Handles ground lists, partial lists with
            // variable tails, and variables in elements all in one shot.
            let func_arg_addrs = heap.sequence_args(func_addr);
            let built_list = build_list(heap, &func_arg_addrs, symbols);
            match unify(heap, built_list, lis_addr, MAX_ARG_COUNT) {
                Some(sub) => PredReturn::Success(sub.bound_vars, vec![]),
                None => false.into(),
            }
        }
        (Func, Var) => {
            let func_arg_addrs = heap.sequence_args(func_addr);
            let new_list_addr = build_list(heap, &func_arg_addrs, symbols);
            PredReturn::bind_addr(heap, lis_value, new_list_addr)
        }
        (Var, Lis) => {
            let Some(addrs) = read_list_addrs(heap, lis_addr) else {
                return false.into();
            };
            let new_func_addr = build_func(heap, &addrs, symbols);
            PredReturn::bind_addr(heap, func_value, new_func_addr)
        }
        _ => false.into(),
    }
}

// ---------------------------------------------------------------------------
// Type checks
// ---------------------------------------------------------------------------

/// `var/1`: succeeds if the argument is an unbound variable.
pub fn is_var(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Var).into()
}

pub fn non_var(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 != Var).into()
}

/// `const/1`: succeeds if the argument is a constant (atom).
pub fn is_const(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Con).into()
}

/// `valid_functor/1`: succeeds if the argument is a constant or an unbound variable.
pub fn valid_functor(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    let tag = resolve_to_cell(heap, goal_arg(heap, goal, 0)).0;
    (tag == Con || tag == Var).into()
}

/// `int/1`: succeeds if the argument is an integer.
pub fn is_int(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Int).into()
}

/// `float/1`: succeeds if the argument is a float.
pub fn is_float(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Flt).into()
}

/// `number/1`: succeeds if the argument is an integer or a float.
pub fn is_number(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    matches!(
        resolve_to_cell(heap, goal_arg(heap, goal, 0)),
        (Int, _) | (Flt, _)
    )
    .into()
}

/// `string/1`: succeeds if the argument is a string literal.
pub fn is_string(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Stri).into()
}

/// `compound/1`: succeeds if the argument is a compound term, one made of
/// other terms: a functor structure, a tuple, a set or a list. The empty
/// list, set and tuple have no sub terms and are not compound.
pub fn is_compound(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    match resolve_to_cell(heap, goal_arg(heap, goal, 0)) {
        (Func | Lis, _) => PredReturn::True,
        (Tup | Set, elements) => (elements > 0).into(),
        _ => PredReturn::False,
    }
}

/// `func/1`: succeeds if the argument is a functor structure (functor + args).
pub fn is_func(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Func).into()
}

/// `tup/1`: succeeds if the argument is a tuple.
pub fn is_tup(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Tup).into()
}

/// `set/1`: succeeds if the argument is a set.
pub fn is_set(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    (resolve_to_cell(heap, goal_arg(heap, goal, 0)).0 == Set).into()
}

/// `list/1`: succeeds if the argument is a proper list (including `[]`).
pub fn is_list(heap: &mut QueryHeap, _: &ActiveHypothesis, goal: usize, _: AppState) -> PredReturn {
    let (cell, addr) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));
    match cell {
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
        ("func", 1, is_func),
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

//! The types a predicate function is written against.
//!
//! A [`PredicateFunction`] is called by `sld::Env` when a goal names it,
//! and answers with a [`PredReturn`]. A [`PredicateModule`] groups functions
//! with Prolog source, and `App::load_module` registers one.

use crate::app::AppState;
use crate::bindings::{
    BoundVars,
    VarBind::{self, Addr},
};
use crate::{
    heap::{Heap, QueryHeap},
    hypothesis::ActiveHypothesis,
};
use smallvec::SmallVec;

pub(crate) type FnChoice = Vec<(usize, VarBind)>;

/// Return type for predicate functions.
///
/// - [`PredReturn::True`] — success that bound nothing and adds no goals.
/// - [`PredReturn::False`] — failure; the engine backtracks.
/// - [`PredReturn::Success`] — success with the variables it bound, new
///   sub-goals to resolve, or both. Either field may be empty.
/// - [`PredReturn::Choices`] — several alternative successes, tried in turn
///   on backtracking.
pub enum PredReturn {
    True,
    False,
    /// Success with the variables bound and new sub-goals to resolve.
    ///
    /// - First field: ids of the variables bound, unbound again on backtracking.
    /// - Second field: heap addresses of additional sub-goals to schedule (may be empty).
    Success(BoundVars, Vec<usize>),
    /// Multiple alternative results — each tried on backtracking, like clause choices.
    ///
    /// Each element is a `(substitution, sub_goals)` pair. The engine stores
    /// these alternatives and pops one per attempt, applying its substitution
    /// and undoing it on backtrack just like clause choices.
    Choices(Vec<(FnChoice, Vec<usize>)>),
}

impl From<bool> for PredReturn {
    fn from(value: bool) -> Self {
        if value {
            PredReturn::True
        } else {
            PredReturn::False
        }
    }
}

impl<const N: usize> From<[usize; N]> for PredReturn {
    fn from(value: [usize; N]) -> Self {
        PredReturn::Success(SmallVec::from_slice(&value), vec![])
    }
}

impl From<&[usize]> for PredReturn {
    fn from(value: &[usize]) -> Self {
        PredReturn::Success(SmallVec::from_slice(value), vec![])
    }
}

impl PredReturn {
    pub fn bind_addr(heap: &mut QueryHeap, var_id: usize, addr: usize) -> Self {
        heap.bind(var_id, Addr(addr));
        [var_id].into()
    }

    pub fn from_substitution(heap: &mut QueryHeap, sub: &[(usize, VarBind)]) -> Self {
        let mut bound_vars = Vec::with_capacity(sub.len());
        for (var_id, binding) in sub {
            heap.bind(*var_id, *binding);
            bound_vars.push(*var_id);
        }
        bound_vars.as_slice().into()
    }
}

/// Signature for a predicate function.
///
/// Arguments:
/// - `&mut QueryHeap` — the current proof's working heap
/// - `&ActiveHypothesis` — the hypothesis learned so far
/// - `usize` — heap address of the goal term being resolved
/// - `AppState` — the program, symbols and resolution settings
pub type PredicateFunction =
    for<'a> fn(&mut QueryHeap<'a>, &ActiveHypothesis, usize, AppState) -> PredReturn;

/// A predicate module: a tuple of predicate function entries and built-in Prolog source code.
///
/// The two components let you extend the engine in two complementary ways:
///
/// 1. **Predicate functions** — a static slice of `(name, arity, function)` triples wired
///    directly into the engine. Use these for anything that needs to inspect or mutate heap
///    memory, perform I/O, or call into Rust logic that cannot be expressed in Prolog.
///    Each function returns a [`PredReturn`] describing whether the predicate succeeded,
///    failed, or succeeded with variable bindings.
///
/// 2. **Prolog source** — a static slice of `&str` source snippets (typically embedded at
///    compile time with `include_str!`). These are parsed and loaded as ordinary clauses
///    when the module is registered, so they can call each other or any predicate functions
///    in the module.
///
/// Either slice may be empty if the module only uses one mechanism.
///
/// # Example
///
/// ```
/// use prolog2::predicate_modules::{PredicateModule, PredReturn};
///
/// static MY_MODULE: PredicateModule = (
/// &[("always_true", 0, |_heap, _hyp, _goal, _state| PredReturn::True)],
/// &["always_false:-not(always_true)."]
/// );
/// ```
pub type PredicateModule = (
    &'static [(&'static str, usize, PredicateFunction)],
    &'static [&'static str],
);

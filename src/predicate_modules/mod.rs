//! Predicate functions, and the pieces for writing your own.
//!
//! A predicate module is a [`PredicateModule`](crate::predicate_modules::PredicateModule): a slice of
//! `(name, arity, function)` triples implemented in Rust, paired with any
//! Prolog source that builds on them. [`App::load_module`](crate::app::App::load_module)
//! registers one.
//!
//! Each function has the signature [`PredicateFunction`](crate::predicate_modules::PredicateFunction) and returns a
//! [`PredReturn`](crate::predicate_modules::PredReturn) saying whether the goal succeeded, failed, bound variables,
//! or produced several alternatives to try on backtracking.
//!
//! Functions receive the goal as a heap address, so reading arguments and
//! building results means working with cells. [`utils`](crate::predicate_modules::utils) exists for that: it
//! covers reading an argument, producing a value, and unifying that value
//! with an output argument that may arrive either unbound or already bound.
//! Start there rather than indexing the heap directly.
//!
//! The modules below double as worked examples -- [`maths`](crate::predicate_modules::maths) for evaluating
//! nested expressions, [`lists`](crate::predicate_modules::lists) for walking and building structures,
//! [`strings`](crate::predicate_modules::strings) for predicates that accept more than one representation of
//! their input.

/// Built-in defaults
pub mod defaults;
/// Built-in list predicates
pub mod lists;
/// Built-in maths predicates.
pub mod maths;
/// Built-in meta-predicates (`not/1`).
pub mod meta_predicates;
/// Built-in string and atom predicates.
pub mod strings;
/// Helpers for reading goal arguments and building results.
pub mod utils;

pub mod sets;
pub use defaults::DEFAULTS;
pub use lists::LISTS;
pub use maths::MATHS;
pub use meta_predicates::META_PREDICATES;
pub use sets::SETS;
pub use strings::STRINGS;

use crate::app::SymbolDB;
use crate::bindings::{
    BoundVars,
    VarBind::{self, Addr},
};
use crate::{
    heap::{Heap, QueryHeap},
    hypothesis::ActiveHypothesis,
    program::PredicateTable,
    ResolutionConfig,
};
use smallvec::SmallVec;

pub(crate) type FnChoice = Vec<(usize, VarBind)>;

/// Return type for predicate functions.
///
/// A predicate either succeeds ([`PredReturn::True`]), fails ([`PredReturn::False`]),
/// or succeeds with heap mutations and/or new sub-goals ([`PredReturn::Success`]).
///
/// # Variants
///
/// The three variants cover the full range of outcomes a predicate function can produce:
///
/// - [`PredReturn::True`] — pure success with no heap side-effects; equivalent to
///   `Success(vec![], vec![])` but avoids allocating empty vecs for the common case.
/// - [`PredReturn::False`] — deterministic failure; the engine backtracks.
/// - [`PredReturn::Success`] — success with the variables it bound and/or new
///   sub-goals to schedule. Either field may be empty:
///   - `Success(bound_vars, vec![])` — binds heap cells and succeeds (the former `VarBind` case).
///   - `Success(vec![], goals)` — schedules new sub-goals without touching the heap.
///   - `Success(bound_vars, goals)` — both; the engine resolves
///     the additional goals as if they had been in the clause body.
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
/// - `&Hypothesis` — the current learned hypothesis
/// - `usize` — heap address of the goal term being resolved
/// - `&PredicateTable` — the program's predicate table
/// - `ResolutionConfig` — engine configuration
pub type PredicateFunction = for<'a> fn(
    &mut QueryHeap<'a>,
    &ActiveHypothesis,
    usize,
    &PredicateTable,
    &SymbolDB,
    ResolutionConfig,
) -> PredReturn;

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
/// &[("always_true", 0, |_heap, _hyp, _goal, _pt, _symbols, _cfg| PredReturn::True)],
/// &["always_false:-not(always_true)."]
/// );
/// ```
pub type PredicateModule = (
    &'static [(&'static str, usize, PredicateFunction)],
    &'static [&'static str],
);

pub static STANDARD_MODULES: &[PredicateModule] =
    &[DEFAULTS, MATHS, META_PREDICATES, LISTS, STRINGS];

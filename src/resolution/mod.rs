//! A single resolution step.
//!
//! `step` is the step itself, built from the clauses a goal may resolve
//! against, unification of a goal with a clause head, and building the new
//! goals from the substitution. The search that strings steps together is
//! in `sld`.

mod build;
mod choices;
mod constraints;
mod step;
mod unification;

// Public: what a predicate function needs to unify two terms itself, as
// `defaults` does.
pub use unification::unify;

// Internal: the step, and term building for printing hypotheses.
pub(crate) use build::build;
pub(crate) use choices::Choices;
pub(crate) use constraints::check_constraints;
pub(crate) use step::{call, expand, expand_hypothesis, try_clause, try_hypothesis, Call, Learned};

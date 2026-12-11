//! A single resolution step.
//!
//! The clauses a goal may resolve against, unification of a goal with a
//! clause head, and building the new goals from the substitution. The search
//! that strings steps together is in `sld`.

mod build;
mod choices;
mod unification;

// Public: what a predicate function needs to unify two terms itself, as
// `defaults` does.
pub use unification::unify;

// Internal: the parts of a step the search is built from.
pub(crate) use build::{build, re_build_bound_arg_terms};
pub(crate) use choices::Choices;
pub(crate) use unification::unify_from;

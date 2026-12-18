//! SLD resolution.
//!
//! `Proof` drives a depth first search with backtracking over a stack of
//! goals, each resolved one `resolution` step at a time.

mod env;
mod proof;

// Public: what a predicate function needs to run a nested proof, as
// `meta_predicates` does.
pub(crate) use proof::Proof;

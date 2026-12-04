//! Program representation.
//!
//! A program is a [`PredicateTable`](crate::program::PredicateTable) mapping
//! symbol/arity pairs to either sets
//! of clauses or built-in predicate functions. During proof search, learned
//! clauses are collected in a [`Hypothesis`](crate::program::Hypothesis).
//!
//! Both types appear in the signature of a predicate function (see
//! [`PredicateFunction`](crate::predicate_modules::PredicateFunction)), so
//! both are public; the rest of the representation is internal.

mod clause;
mod hypothesis;
mod meta_sub;
mod predicate_table;

// Public: named by every predicate function's signature.
pub use hypothesis::Hypothesis;
pub(crate) use hypothesis::HypothesisTrait;
pub use predicate_table::PredicateTable;

// Internal: the shape of a clause, and the pieces that build and compare one.
#[cfg(test)]
pub(crate) use clause::MetaBox;
pub(crate) use clause::{BitFlag64, Clause, MAX_ARG};
pub(crate) use hypothesis::Constraints;
pub(crate) use meta_sub::{MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSubs};
pub use predicate_table::PredicateRef;
pub(crate) use predicate_table::SymbolArity;

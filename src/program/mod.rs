//! Program representation.
//!
//! A [`Program`](crate::program::Program) maps symbol/arity pairs to either
//! sets of clauses or built-in predicate functions.
//!
//! The table appears in the signature of a predicate function (see
//! [`PredicateFunction`](crate::predicate_modules::PredicateFunction)), so
//! it is public; the rest of the representation is internal.

mod clause;
mod database;

// Public: named by every predicate function's signature.
pub(crate) use database::Program;

// Internal: the shape of a clause, and the pieces that build and compare one.
#[cfg(test)]
pub(crate) use clause::MetaBox;
pub(crate) use clause::{BitFlag64, Clause, MetaData, MAX_ARG_COUNT};
pub(crate) use database::PredicateRef;
pub(crate) use database::SymbolArity;

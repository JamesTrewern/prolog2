//! Hypotheses: the clauses a proof learns.
//!
//! A learned clause is held as a `MetaSub`, the meta clause it
//! instantiates and the bindings of that clause's meta variables.
//! [`ActiveHypothesis`](crate::hypothesis::ActiveHypothesis) is the form a proof adds to; the `Hypothesis` trait
//! covers every form a proof can resolve against or that can be printed.
//!
//! `ActiveHypothesis` appears in the signature of a predicate function (see
//! [`PredicateFunction`](crate::predicate_modules::PredicateFunction)), so
//! it is public; the rest is internal.

mod active_hypothesis;
mod hypothesis_trait;
mod inline;
mod meta_sub;

pub use active_hypothesis::ActiveHypothesis;
pub(crate) use hypothesis_trait::Hypothesis;
pub(crate) use meta_sub::{
    constraints_hold, MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSub, PackedMetaSubGroups,
};

use crate::program::Clause;

/// A ground hypothesis: clauses borrowed from a [`PackedMetaSubGroups`],
/// from any of its groups. Read through `&PackedH`.
pub(crate) type PackedH<'a> = [&'a PackedMetaSub];

/// A [`PackedH`] that owns its list of clauses, so clauses can be
/// added and removed.
pub(crate) type OwnedPackedH<'a> = Vec<&'a PackedMetaSub>;

/// Hypothesis described by an array of [`Clause`] structs.
/// literals are compiled to the heap and stored in [`Clause`].
pub(crate) type ClauseH = Vec<Clause>;

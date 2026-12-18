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
pub(crate) use hypothesis_trait::{ClauseH, Hypothesis, OwnedPackedH, PackedH};
pub(crate) use meta_sub::{
    constraints_hold, MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSub, PackedMetaSubGroups,
};

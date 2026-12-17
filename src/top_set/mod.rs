//! The top set: every sub hypothesis that proves a positive example without
//! entailing more negatives than the noise bound allows. Its construction,
//! and its reduction to the hypotheses returned.
//!
//! It is to sub hypotheses what the top program is to clauses. A sub
//! hypothesis is the clauses one proof of an example learns.
//!
//! [`learn`] runs the whole of it, with the [`Generaliser`] it is given.
//!
//! **Construction**
//!
//! 1. **Generalise** (a [`Generaliser`]): the sub hypotheses that prove a
//!    positive example are searched for.
//! 2. **Merge** (`merge`, `predicate_unification`): they are collected into
//!    one store, and the predicates they invent unified.
//! 3. **Profile** (`coverage`): every example is proved against every sub
//!    hypothesis, once.
//! 4. **Specialise** (`coverage`): the sub hypotheses within the negative
//!    noise bound are kept. These are the top set.
//! 5. **Noise** (`noise`): the positives none of them proves are left out
//!    of the examples when the positive noise bound allows, and otherwise
//!    end the run with a report.
//!
//! **Reduction**
//!
//! 6. **Search** (`search`): groups of sub hypotheses covering the
//!    positives are built from the profiles alone.
//! 7. **Pool** (`pool`): each group's hypothesis is reduced, proved and
//!    ranked, and the best returned.

mod coverage;
mod merge;
mod noise;
mod pipeline;
mod pool;
mod predicate_unification;
mod search;

#[cfg(test)]
#[path = "../../unit_tests/top_set/test_helpers.rs"]
mod test_helpers;

pub(crate) use merge::{HypothesisMsg, SmallH};
pub(crate) use pipeline::{learn, Generaliser};
pub(crate) use predicate_unification::PredDef;

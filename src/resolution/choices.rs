//! The clauses a goal may resolve against, as cursors rather than a copy.
//!
//! [`Choices`] holds three slices and a count. Everything it offers is
//! already allocated, in the clause arena of
//! [`Program`](crate::program::Program) or in the hypothesis, so it is a
//! few fat pointers held inline in the goal's `Env` and copies no clause.
//! A goal gathers choices hundreds of millions of times in a learning run,
//! so cloning each `Clause` would dominate it.

use crate::program::Clause;

/// Index of each category in [`Choices::slices`]. Categories are tried from
/// the highest index down.
const VAR_PRED: usize = 0;
const KNOWN_PRED: usize = 1;
const BODY_PREDS: usize = 2;
const CATEGORIES: usize = 3;

/// The clauses a goal has left to try.
///
/// The slices point into storage that outlives the proof. The hypothesis is
/// reached by index, as it changes during the search.
///
/// # Order
///
/// Body predicates are tried first, then the goal's own predicate, then the
/// clauses with a variable predicate, then the hypothesis. Each is taken
/// from the back. Clause order decides which proof is found first and,
/// because `max_clause` bounds the hypothesis, which hypothesis is learned.
#[derive(Debug)]
pub(crate) struct Choices<'a> {
    /// The clause categories, indexed by the constants above. A spent
    /// category is an empty slice.
    slices: [&'a [Clause]; CATEGORIES],
    /// How many categories are still to try; the next is
    /// `slices[categories_left - 1]`.
    categories_left: usize,
    /// How many hypothesis clauses are still to try, lowest-indexed last.
    hypothesis_left: usize,
    /// Withhold hypothesis clauses headed by an invented predicate.
    protect_inv_preds: bool,
}

impl Default for Choices<'_> {
    fn default() -> Self {
        Self {
            slices: [&[]; CATEGORIES],
            categories_left: CATEGORIES,
            hypothesis_left: 0,
            protect_inv_preds: false,
        }
    }
}

impl<'a> Choices<'a> {
    /// Offer the whole hypothesis, unfiltered.
    ///
    /// For a goal that may *be* an invented predicate, which must see the
    /// clauses defining invented predicates -- they are the ones it needs.
    /// `len` is the hypothesis's current length.
    pub(super) fn with_hypothesis(len: usize) -> Self {
        Self {
            hypothesis_left: len,
            ..Self::default()
        }
    }

    /// Offer the hypothesis, minus clauses headed by an invented predicate.
    /// `len` is its current length.
    pub(super) fn with_protected_inv_preds(len: usize) -> Self {
        Self {
            protect_inv_preds: true,
            ..Self::with_hypothesis(len)
        }
    }

    pub(super) fn body_preds(mut self, clauses: &'a [Clause]) -> Self {
        self.slices[BODY_PREDS] = clauses;
        self
    }

    pub(super) fn known_pred(mut self, clauses: &'a [Clause]) -> Self {
        self.slices[KNOWN_PRED] = clauses;
        self
    }

    pub(super) fn var_pred(mut self, clauses: Option<&'a [Clause]>) -> Self {
        self.slices[VAR_PRED] = clauses.unwrap_or_default();
        self
    }

    /// How many clauses are still on offer.
    ///
    /// Counts the hypothesis at face value, so it ignores any
    /// invented-headed clauses that [`Self::next`] will skip. Debug output
    /// only.
    pub(crate) fn remaining(&self) -> usize {
        self.slices[..self.categories_left]
            .iter()
            .map(|clauses| clauses.len())
            .sum::<usize>()
            + self.hypothesis_left
    }

    /// Take the next program clause to try, or `None` once every category
    /// is spent. The hypothesis comes after, from [`Self::next_hypothesis`].
    pub(crate) fn next(&mut self) -> Option<&'a Clause> {
        // Pop from the top category, dropping it once its slice is empty.
        while self.categories_left > 0 {
            let top = self.categories_left - 1;
            if let Some((last, rest)) = self.slices[top].split_last() {
                self.slices[top] = rest;
                return Some(last);
            }
            self.categories_left = top;
        }
        None
    }

    /// Index of the next hypothesis clause to try, highest first, or `None`
    /// once they are spent. Only meaningful after [`Self::next`] has run out.
    ///
    /// An index rather than a clause: a hypothesis clause is resolved from
    /// its `MetaSub`, and whether a protected goal may see it can only be
    /// answered with that substitution in hand, so both are left to the
    /// caller.
    pub(crate) fn next_hypothesis(&mut self) -> Option<usize> {
        if self.hypothesis_left == 0 {
            return None;
        }
        self.hypothesis_left -= 1;
        Some(self.hypothesis_left)
    }

    /// Whether hypothesis clauses headed by an invented predicate are
    /// withheld from this goal.
    pub(crate) fn protects_inv_preds(&self) -> bool {
        self.protect_inv_preds
    }
}

#[cfg(test)]
#[path = "../../unit_tests/resolution/choices.rs"]
mod tests;

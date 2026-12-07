//! Picking the best of the groups the search found.
//!
//! The [search](super::search) works on bit sets and takes a group to prove
//! the union of what its members prove. That is an estimate. Here each
//! group becomes the hypothesis it stands for, and that hypothesis is
//! profiled by proof, as the sub hypotheses were. The pool is small, around
//! a hundred groups, so each can be treated exactly:
//!
//! 1. build the hypothesis: the group's clauses and the definitions they
//!    depend on;
//! 2. reduce it, when reduction is on;
//! 3. profile it;
//! 4. discard those proving more negatives than the bound, or not every
//!    positive;
//! 5. rank the rest and keep the best.

use rayon::prelude::*;

use super::{
    coverage::{build_profiles, HProfile},
    search::Group,
};
use crate::{
    heap::{ProgramHeap, QueryHeap},
    hypothesis::{OwnedPackedH, PackedMetaSubGroups},
    hypothesis_combination::{predicate_unification::PredDefTable, SearchCtx},
    program::PredicateTable,
    resolution::Proof,
    utils::BitFlag,
    ResolutionConfig,
};

/// The hypotheses chosen from a pool of groups.
pub(super) struct Pool<B> {
    /// Every distinct hypothesis the pool gave, a group of clauses each.
    pub(super) hypotheses: PackedMetaSubGroups,
    /// How many of them held up: proved every positive wanted and no more
    /// negatives than the bound.
    pub(super) held_up: usize,
    /// The profiles of the best of those, best first. [`HProfile::h`] is an
    /// index in `hypotheses`.
    pub(super) best: Vec<HProfile<B>>,
}

/// The hypotheses of `groups`, profiled by proof, and the best of those
/// that hold up.
///
/// A group is of indices in `profiles`, the profiles of sub hypotheses in
/// `ctx`. `dropped` are the positives being left uncovered as noise, which
/// a hypothesis need not prove.
///
/// The best are those proving fewest negatives, then of fewest clauses,
/// then, with [`ParallelConfig::sort_by_literals`](crate::ParallelConfig),
/// of fewest literals. At most
/// [`ParallelConfig::final_h_count`](crate::ParallelConfig) are kept.
pub(super) fn best_of_pool<B: BitFlag + Send + Sync>(
    groups: &[Group],
    profiles: &[HProfile<B>],
    pos_goals: &[usize],
    neg_goals: &[usize],
    dropped: B,
    ctx: SearchCtx,
) -> Pool<B> {
    // Reduction keeps the positives proved, so is given only those that
    // are to be.
    let wanted: Vec<usize> = (0..pos_goals.len())
        .filter(|&pos| !dropped.get(pos))
        .map(|pos| pos_goals[pos])
        .collect();

    // Build, and reduce, each group's hypothesis.
    let mut built: Vec<OwnedPackedH<'_>> = groups
        .par_iter()
        .map(|group| {
            let members = group
                .iter()
                .map(|&i| ctx.hypotheses.get(profiles[i].h as usize));
            let hypothesis = ctx.pdt.union_meta_subs(members, ctx.heap).into_vec();
            let mut hypothesis = match ctx.parallel.reduce {
                true => reduce(
                    &wanted,
                    hypothesis,
                    ctx.heap,
                    ctx.predicate_table,
                    ctx.config,
                ),
                false => hypothesis,
            };
            // Terms are interned, so equal clauses are equal word for word:
            // in one order, equal hypotheses are equal too.
            hypothesis.sort_unstable();
            hypothesis
        })
        .collect();

    // Different groups can come to the same hypothesis. Keep the first.
    let mut seen = std::collections::HashSet::new();
    built.retain(|hypothesis| seen.insert(hypothesis.clone()));

    let mut hypotheses = PackedMetaSubGroups::default();
    for hypothesis in &built {
        hypotheses.push(hypothesis.iter().copied());
    }

    // Profile them as sub hypotheses are profiled. The definition table is
    // empty: a hypothesis here holds the clauses of its definitions
    // already, and the real table would put back those reduction removed.
    let no_definitions = PredDefTable::default();
    let finals = SearchCtx::new(
        ctx.heap,
        ctx.predicate_table,
        &hypotheses,
        &no_definitions,
        ctx.config,
        ctx.parallel,
    );
    let mut best: Vec<HProfile<B>> = build_profiles(pos_goals, neg_goals, finals, "hypotheses");

    best.retain(|profile| {
        profile.neg_coverage.count() <= ctx.parallel.neg_noise
            && profile.coverage.union(&dropped).is_full(pos_goals.len())
    });
    best.sort_by_key(|profile| {
        let literals = match ctx.parallel.sort_by_literals {
            true => profile.n_literals,
            false => 0,
        };
        (
            profile.neg_coverage.count(),
            profile.n_clauses,
            literals,
            profile.h,
        )
    });
    let held_up = best.len();
    best.truncate(ctx.parallel.final_h_count);

    Pool {
        hypotheses,
        held_up,
        best,
    }
}

/// Plotkin's program reduction (Algorithm 3).
/// Sequentially tries removing each clause; if all positives are still provable
/// without it, the clause is redundant and permanently removed.
fn reduce<'m>(
    pos_goals: &[usize],
    mut hypothesis: OwnedPackedH<'m>,
    heap: &ProgramHeap,
    predicate_table: &PredicateTable,
    config: ResolutionConfig,
) -> OwnedPackedH<'m> {
    // Learning is off on the proofs below, not here.
    let config = ResolutionConfig {
        debug: false,
        ..config
    };

    let mut i = 0;
    while i < hypothesis.len() {
        let clause = hypothesis.remove(i);

        // Are all the positives still provable without it?
        let redundant = pos_goals.iter().all(|&goal| {
            let mut query_heap = QueryHeap::new(heap, None);
            let mut proof = Proof::with_hypothesis(&query_heap, &[goal], hypothesis.as_slice());
            proof.prove(&mut query_heap, predicate_table, config)
        });

        // A redundant clause stays out, and the next slides into its place.
        if !redundant {
            hypothesis.insert(i, clause);
            i += 1;
        }
    }
    hypothesis
}

#[cfg(test)]
#[path = "../../unit_tests/hypothesis_combination/pool.rs"]
mod tests;

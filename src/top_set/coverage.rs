//! What each sub hypothesis proves: which positive and which negative
//! examples.
//!
//! [`build_profiles`] proves every example against every sub hypothesis,
//! once, and records the result in an [`HProfile`]. No sub hypothesis is
//! dropped here for entailing a negative, and none is left half profiled.
//! What follows works on the profiles: [`specialise`] splits them by how
//! many negatives they entail.

use crate::app::AppState;
use std::{
    fmt::Debug,
    hash::Hash,
    io::{self, Write},
    sync::{
        atomic::{AtomicUsize, Ordering},
        Once,
    },
};

use rayon::prelude::*;

use super::pipeline::SearchCtx;
use crate::{
    heap::QueryHeap,
    hypothesis::{MetaSubTrait, PackedH},
    sld::Proof,
    utils::BitFlag,
    ResolutionConfig,
};

/// A set of examples, a bit each: those a hypothesis proves.
///
/// The default width. An [`HProfile`] can be of any [`ExampleSet`], and the
/// pipeline picks the narrowest that holds the examples.
pub(super) type Coverage = u128;

/// What the stages after profiling ask of the set an [`HProfile`] holds.
pub(super) trait ExampleSet: BitFlag + Hash + Ord + Send + Sync + Debug {}

impl<B: BitFlag + Hash + Ord + Send + Sync + Debug> ExampleSet for B {}

/// One sub hypothesis and what it proves.
///
/// There is one per sub hypothesis, so it is kept small: `B` is chosen as
/// the narrowest set that holds the examples, and the counts are a byte
/// each. With `u8` sets a profile is 8 bytes, with `u64` 24, with `u128` 48.
#[derive(Clone, Copy, Debug)]
pub(super) struct HProfile<B = Coverage> {
    /// Index of the sub hypothesis in [`SearchCtx::hypotheses`].
    pub(super) h: u32,
    /// Clauses in `h` plus those of every invented predicate it calls; 255
    /// for that many or more.
    pub(super) n_clauses: u8,
    /// Body literals across that same clause set; 255 for that many or more.
    pub(super) n_literals: u8,
    /// The positives it proves.
    pub(super) pos_coverage: B,
    /// The negatives it proves.
    pub(super) neg_coverage: B,
}

/// A count of clauses or of literals, as an [`HProfile`] holds it: 255
/// stands for that many or more.
///
/// The first count to pass 255 is warned of, once for the whole run.
fn small_count(count: usize, what: &str) -> u8 {
    static WARNED: Once = Once::new();
    u8::try_from(count).unwrap_or_else(|_| {
        WARNED.call_once(|| {
            eprintln!(
                "Warning: a sub hypothesis has {count} {what}. Counts above 255 are treated \
                 as 255 when sub hypotheses are compared by size."
            );
        });
        u8::MAX
    })
}

impl<B: BitFlag> HProfile<B> {
    /// Profile sub hypothesis `h`.
    ///
    /// The examples are proved one after another, from the hypothesis's
    /// `MetaSub`s and those of the definitions it depends on.
    fn new(h: u32, pos_goals: &[usize], neg_goals: &[usize], ctx: SearchCtx) -> Self {
        let meta_subs = ctx
            .pdt
            .check_meta_subs(ctx.hypotheses.get(h as usize), ctx.heap);

        let pos_coverage = proved(pos_goals, &meta_subs, ctx);
        let neg_coverage = proved(neg_goals, &meta_subs, ctx);

        let n_literals: usize = meta_subs
            .iter()
            .map(|meta_sub| meta_sub.template(ctx.state.program).body().len())
            .sum();
        Self {
            h,
            n_clauses: small_count(meta_subs.len(), "clauses"),
            n_literals: small_count(n_literals, "literals"),
            pos_coverage,
            neg_coverage,
        }
    }
}

/// ResolutionConfig for a test proof: only the debug trace is silenced. `max_depth`
/// is kept to bound recursive candidates.
fn coverage_config(config: ResolutionConfig) -> ResolutionConfig {
    ResolutionConfig {
        debug: false,
        ..config
    }
}

/// Which of `goals` the ground clauses `meta_subs` prove.
///
/// `goals` are addresses of goals compiled onto the program heap by
/// [`compile_examples`](super::pipeline::compile_examples).
fn proved<B: BitFlag>(goals: &[usize], meta_subs: &PackedH<'_>, ctx: SearchCtx) -> B {
    let state = AppState {
        resolution_config: coverage_config(ctx.state.resolution_config),
        ..ctx.state
    };
    let mut coverage = B::empty();
    for (i, &goal) in goals.iter().enumerate() {
        let mut query_heap = QueryHeap::new(ctx.heap);
        let mut proof = Proof::with_hypothesis(&query_heap, &[goal], meta_subs);
        if proof.prove(&mut query_heap, state) {
            coverage.set(i);
        }
    }
    coverage
}

/// Profile every sub hypothesis in [`SearchCtx::hypotheses`]: every example
/// is proved against each, in one pass.
///
/// Hypotheses are profiled in parallel, one rayon task each; the examples
/// *within* a hypothesis run serially, since with thousands of candidates
/// the pool is already saturated at the outer level.
///
/// Nothing is built and nothing is added to the predicate table. The
/// hypotheses and definitions must be ground, their terms on the program
/// heap, and their clause indices good for the predicate table.
///
/// Profiles are returned in hypothesis order. `what` names what is being
/// profiled, for the progress line.
///
/// # Panics
///
/// If `B` cannot hold as many examples as there are of either kind.
pub(super) fn build_profiles<B: BitFlag + Send>(
    pos_goals: &[usize],
    neg_goals: &[usize],
    ctx: SearchCtx,
    what: &str,
) -> Vec<HProfile<B>> {
    let most = pos_goals.len().max(neg_goals.len());
    assert!(
        most <= B::CAPACITY,
        "{most} examples are more than the {} a coverage of this width holds",
        B::CAPACITY
    );
    let total = u32::try_from(ctx.hypotheses.len()).expect("more than u32::MAX hypotheses");
    let profiled = AtomicUsize::new(0);

    let profiles = (0..total)
        .into_par_iter()
        .map(|h| {
            let profile = HProfile::new(h, pos_goals, neg_goals, ctx);

            // Throttled: one line per candidate would spend longer painting
            // the terminal than proving the examples.
            let done = profiled.fetch_add(1, Ordering::Relaxed) + 1;
            if done.is_multiple_of(256) || done == total as usize {
                eprint!("\rCoverage: {done}/{total} {what} profiled  ");
                let _ = io::stderr().flush();
            }

            profile
        })
        .collect();

    eprintln!();
    profiles
}

/// Split `profiles` into those entailing at most `neg_noise` negatives and
/// the over general rest, each still in hypothesis order.
pub(super) fn specialise<B: BitFlag>(
    profiles: Vec<HProfile<B>>,
    neg_noise: usize,
) -> (Vec<HProfile<B>>, Vec<HProfile<B>>) {
    profiles
        .into_iter()
        .partition(|profile| profile.neg_coverage.count() <= neg_noise)
}

#[cfg(test)]
#[path = "../../unit_tests/top_set/coverage.rs"]
mod tests;

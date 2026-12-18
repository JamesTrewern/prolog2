//! The positives that cannot be entailed within the negative noise bound.
//!
//! Once the sub hypotheses are split into those entailing at most
//! [`ParallelConfig::neg_noise`](crate::ParallelConfig) negatives and the
//! rest, a positive that none of the first entails cannot be part of any
//! hypothesis within the bound. [`uncovered`] finds those positives, and
//! [`uncovered_report`] is the report on them.
//!
//! Each such positive that the rest do entail is a [`NoisyPositive`]: the
//! positive and the negatives it comes with.

use super::report::{report_positive, within_bound, NoiseReport};
use crate::term_utils::*;
use crate::{
    heap::QueryHeap,
    top_set::{
        coverage::{Coverage, ExampleSet, HProfile},
        pipeline::SearchCtx,
    },
    utils::BitFlag,
};

/// The examples and the profile of every sub hypothesis, as noise handling
/// passes them around.
#[derive(Clone, Copy)]
pub(super) struct Profiled<'a, B = Coverage> {
    /// The profiles of the sub hypotheses within the negative noise bound.
    pub(super) top_set: &'a [HProfile<B>],
    /// The profiles of the others.
    pub(super) over_general: &'a [HProfile<B>],
    pub(super) pos_goals: &'a [usize],
    pub(super) neg_goals: &'a [usize],
    pub(super) ctx: SearchCtx<'a>,
}

/// The positives that `profiles` cover between them.
pub(super) fn covered_by<'a, B: BitFlag + 'a>(
    profiles: impl IntoIterator<Item = &'a HProfile<B>>,
) -> B {
    profiles
        .into_iter()
        .fold(B::empty(), |all, profile| all.union(&profile.pos_coverage))
}

/// A positive no sub hypothesis within the bound proves, though others do,
/// and the negatives it is proved with.
#[derive(Debug)]
pub(super) struct NoisyPositive<B = Coverage> {
    /// Index of the positive example.
    pub(super) pos: usize,
    /// How many sub hypotheses prove it.
    pub(super) covering: usize,
    /// The negatives every one of them proves. May be none, when they all
    /// prove some negative but not the same one.
    pub(super) shared: B,
    /// The fewest negatives any of them proves.
    pub(super) fewest: usize,
    /// Each distinct set of that many negatives, in order, with the number
    /// of sub hypotheses proving the positive with exactly that set.
    pub(super) smallest: Vec<(B, usize)>,
}

impl<B: ExampleSet> NoisyPositive<B> {
    /// Whether some sub hypothesis proves exactly the shared negatives and
    /// no others. When one does, that set is the least any can prove
    /// alongside this positive.
    pub(super) fn shared_is_minimal(&self) -> bool {
        self.smallest.len() == 1 && self.smallest[0].0 == self.shared
    }
}

/// Hold the positives no sub hypothesis of `top_set` proves to the positive
/// noise bound.
///
/// `top_set` are the profiles of the sub hypotheses within the negative noise
/// bound and `over_general` those of the others.
///
/// Within the bound, those positives are left as noise: they are taken out
/// of `pos_goals`, and out of the coverage of `top_set` with the positives
/// after each moved down, so both read as if they were never examples. The
/// goals taken out are returned. Over the bound, the error is the report on
/// them.
pub(in crate::top_set) fn within_tolerance<B: ExampleSet>(
    top_set: &mut [HProfile<B>],
    over_general: &[HProfile<B>],
    pos_goals: &mut Vec<usize>,
    neg_goals: &[usize],
    ctx: SearchCtx,
) -> Result<Vec<usize>, NoiseReport> {
    let profiled = Profiled {
        top_set,
        over_general,
        pos_goals,
        neg_goals,
        ctx,
    };
    let noisy = uncovered(profiled);
    if noisy.count() > ctx.parallel.pos_noise {
        return Err(uncovered_report(profiled));
    }
    if noisy.is_empty() {
        return Ok(Vec::new());
    }

    let removed = noisy.iter().map(|pos| pos_goals[pos]).collect();
    for profile in top_set.iter_mut() {
        profile.pos_coverage = profile.pos_coverage.compacted(&noisy);
    }
    let mut pos = 0;
    pos_goals.retain(|_| {
        pos += 1;
        !noisy.get(pos - 1)
    });
    Ok(removed)
}

/// The positives no sub hypothesis within the bound proves.
fn uncovered<B: ExampleSet>(profiled: Profiled<B>) -> B {
    B::full(profiled.pos_goals.len()).difference(&covered_by(profiled.top_set))
}

/// The [`uncovered`] positives that something over the bound proves, in
/// example order, and those that nothing proves at all.
pub(super) fn noisy_positives<B: ExampleSet>(profiled: Profiled<B>) -> (Vec<NoisyPositive<B>>, B) {
    let n_neg = profiled.neg_goals.len();
    let uncovered = uncovered(profiled);
    let mut unprovable = B::empty();

    let mut noisy = Vec::new();
    for pos in uncovered.iter() {
        let mut positive = NoisyPositive {
            pos,
            covering: 0,
            shared: B::full(n_neg),
            fewest: usize::MAX,
            smallest: Vec::new(),
        };
        for profile in profiled
            .over_general
            .iter()
            .filter(|profile| profile.pos_coverage.get(pos))
        {
            let negatives = profile.neg_coverage;
            positive.covering += 1;
            positive.shared.intersect_with(&negatives);
            if negatives.count() < positive.fewest {
                positive.fewest = negatives.count();
                positive.smallest.clear();
            }
            if negatives.count() == positive.fewest {
                match positive
                    .smallest
                    .iter_mut()
                    .find(|(set, _)| *set == negatives)
                {
                    Some((_, hypotheses)) => *hypotheses += 1,
                    None => positive.smallest.push((negatives, 1)),
                }
            }
        }
        if positive.covering == 0 {
            unprovable.set(pos);
        } else {
            positive.smallest.sort_unstable();
            noisy.push(positive);
        }
    }
    (noisy, unprovable)
}

/// The report on the positives no sub hypothesis within the bound proves:
/// each that the others prove in full, and those nothing proves named.
fn uncovered_report<B: ExampleSet>(profiled: Profiled<B>) -> NoiseReport {
    let Profiled { pos_goals, ctx, .. } = profiled;
    let (noisy, unprovable) = noisy_positives(profiled);

    let mut report = NoiseReport::new(format!(
        "{} positive example(s) are entailed by no hypothesis {}",
        noisy.len() + unprovable.count(),
        within_bound(ctx.parallel.neg_noise)
    ));
    if !unprovable.is_empty() {
        let heap = QueryHeap::new(ctx.heap);
        report.list(
            "No hypothesis entails",
            unprovable
                .iter()
                .map(|pos| heap.term_string(pos_goals[pos], ctx.state.symbols)),
        );
    }
    for positive in &noisy {
        report_positive(&mut report, positive, profiled);
    }
    report
}

#[cfg(test)]
#[path = "../../../unit_tests/top_set/noise/tolerance.rs"]
mod tests;

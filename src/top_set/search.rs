//! Building groups of sub hypotheses that cover every positive between
//! them, within the negative noise bound.
//!
//! The search works on the profiles' bit sets alone and runs no proofs. A
//! group is taken to prove the union of what its members prove, which is an
//! estimate: the groups found are checked afterwards.
//!
//! It is a greedy choice of the next sub hypothesis with backtracking over
//! the next best choices:
//!
//! - each step scores the candidates and keeps the best
//!   [`BRANCHING_FACTOR`] as its choices ([`Search::step`]);
//! - the first step keeps twice as many, each a starting point, and the
//!   search from each is separate ([`Search::groups_from`]);
//! - a choice excludes those taken before it at the same step from
//!   everything below it, so no group is built twice;
//! - once a starting point has given a group, nothing bigger is looked for
//!   from it.
//!
//! [`undominated`] is the filter applied to the sub hypotheses beforehand.

use std::{cmp::Reverse, collections::HashMap, hash::Hash};

use super::coverage::HProfile;
use crate::utils::BitFlag;

/// Choices kept at each step; twice as many at the first.
pub(super) const BRANCHING_FACTOR: usize = 10;

/// Most choices taken from one starting point.
// TODO: calibrate. Meant as about a minute for 100,000 sub hypotheses.
pub(super) const MAX_EFFORT: usize = 50_000;

/// A group of sub hypotheses, as their indices in [`Search::profiles`], in
/// the order they were chosen.
pub(super) type Group = Vec<usize>;

/// The size a sub hypothesis is compared by: clauses, then literals when
/// `tie_break_by_literals`.
fn size<B>(profile: &HProfile<B>, tie_break_by_literals: bool) -> (u8, u8) {
    let literals = if tie_break_by_literals {
        profile.n_literals
    } else {
        0
    };
    (profile.n_clauses, literals)
}

/// The sub hypotheses worth searching: `profiles` less every one that
/// another betters, in their original order.
///
/// `b` betters `a` when it proves every positive `a` does and no negative
/// `a` does not, and either the two do not prove exactly the same examples
/// or `b` is the smaller. Size only decides between sub hypotheses proving
/// exactly the same examples, and those of the same size as well all stay:
/// they are alternatives, not one worse than another.
///
/// With no sub hypothesis proving a negative this is the rule that a sub
/// hypothesis goes when another covers all it does and more, or the same
/// with fewer clauses.
///
/// The negatives are compared as sets, not counted. A sub hypothesis
/// proving one negative is not bettered by one proving two others: in a
/// group that already proves those two, the second adds none and the first
/// adds one.
pub(super) fn undominated<B: BitFlag + Hash + Eq>(
    profiles: &[HProfile<B>],
    tie_break_by_literals: bool,
) -> Vec<HProfile<B>> {
    let size = |i: usize| size(&profiles[i], tie_break_by_literals);

    // Those proving exactly the same examples, as the smallest among them:
    // the first of that size stands for them all.
    let mut smallest: HashMap<(B, B), usize> = HashMap::new();
    for (i, profile) in profiles.iter().enumerate() {
        let first = smallest
            .entry((profile.pos_coverage, profile.neg_coverage))
            .or_insert(i);
        if size(i) < size(*first) {
            *first = i;
        }
    }

    // Most positives first: only one proving as many can better another.
    let mut distinct: Vec<(usize, usize)> = smallest
        .values()
        .map(|&i| (profiles[i].pos_coverage.count(), i))
        .collect();
    distinct.sort_unstable_by_key(|&(positives, i)| (Reverse(positives), i));

    // Between two that differ in what they prove, size does not come into
    // it.
    let bettered = |positives: usize, a: usize| {
        let a_profile = &profiles[a];
        distinct
            .iter()
            .take_while(|&&(others, _)| others >= positives)
            .any(|&(_, b)| {
                let b_profile = &profiles[b];
                b != a
                    && a_profile.pos_coverage.is_subset(&b_profile.pos_coverage)
                    && b_profile.neg_coverage.is_subset(&a_profile.neg_coverage)
            })
    };
    for &(positives, i) in &distinct {
        if bettered(positives, i) {
            smallest.remove(&(profiles[i].pos_coverage, profiles[i].neg_coverage));
        }
    }

    // What is left of each: every one as small as its smallest.
    profiles
        .iter()
        .enumerate()
        .filter(|&(i, profile)| {
            smallest
                .get(&(profile.pos_coverage, profile.neg_coverage))
                .is_some_and(|&first| size(i) == size(first))
        })
        .map(|(_, profile)| *profile)
        .collect()
}

/// One search for groups.
pub(super) struct Search<'p, B> {
    /// The sub hypotheses to build groups from.
    pub(super) profiles: &'p [HProfile<B>],
    /// How many positives there are.
    pub(super) n_pos: usize,
    /// Most negatives a group may prove.
    pub(super) neg_noise: usize,
    /// Most groups taken from one starting point, each group a candidate
    /// hypothesis.
    pub(super) hypotheses_per_start: usize,
    /// Whether literals break a tie between sub hypotheses of as many
    /// clauses.
    pub(super) tie_break_by_literals: bool,
    /// Choices kept at each step, see [`BRANCHING_FACTOR`].
    pub(super) branching: usize,
    /// Most choices taken from one starting point, see [`MAX_EFFORT`].
    pub(super) max_effort: usize,
}

/// One step of building a group: the choices for its next member, and how
/// far through them the search is.
struct Step<B> {
    /// What the group proves before this step's choice.
    covered: B,
    negatives: B,
    /// The candidates to choose from, best first.
    choices: Vec<usize>,
    /// The next of `choices` to take.
    next: usize,
    /// The choice being explored.
    taken: Option<usize>,
    /// The choices explored before it, which are excluded from everything
    /// below this step.
    tried: Vec<usize>,
}

impl<B: BitFlag> Search<'_, B> {
    /// Every group found: from each starting point in turn, at most
    /// [`Self::hypotheses_per_start`] of them.
    ///
    /// Each group covers every positive and proves
    /// at most [`Self::neg_noise`] negatives, going by the bit sets. No
    /// group appears twice, in any order of its members.
    pub(super) fn run(&self) -> Vec<Group> {
        let mut excluded = vec![false; self.profiles.len()];
        let first = self.step(
            B::empty(),
            B::empty(),
            0,
            None,
            2 * self.branching,
            &excluded,
        );

        let mut pool = Vec::new();
        for &start in &first.choices {
            pool.extend(self.groups_from(start, &mut excluded));
            // Every group with it has had its chance.
            excluded[start] = true;
        }
        pool
    }

    /// The groups found with `start` as first member. `excluded` is left as
    /// it was given.
    fn groups_from(&self, start: usize, excluded: &mut [bool]) -> Vec<Group> {
        let first = &self.profiles[start];
        let covered = first.pos_coverage;
        if covered.is_full(self.n_pos) {
            // Complete on its own: anything added would be redundant.
            return vec![vec![start]];
        }

        let mut found: Vec<Group> = Vec::new();
        // The size of the smallest group found, which later ones may not
        // pass.
        let mut limit: Option<usize> = None;
        let mut effort = 0;
        let mut group: Group = vec![start];
        let mut steps = vec![self.step(
            covered,
            first.neg_coverage,
            group.len(),
            limit,
            self.branching,
            excluded,
        )];

        while found.len() < self.hypotheses_per_start && effort < self.max_effort {
            // Members chosen above this step.
            let members = steps.len();
            let Some(step) = steps.last_mut() else {
                break;
            };
            // Back at this step, its last choice has been explored.
            if let Some(explored) = step.taken.take() {
                excluded[explored] = true;
                step.tried.push(explored);
            }
            let Some(&choice) = step.choices.get(step.next) else {
                // Nothing left to choose: back to the step above.
                for &tried in &step.tried {
                    excluded[tried] = false;
                }
                steps.pop();
                continue;
            };
            step.next += 1;

            let profile = &self.profiles[choice];
            // The limit may have come down since the choices were gathered.
            // A choice passed over this way was not taken, so is not
            // excluded below.
            let left = self.n_pos - step.covered.count();
            let added = profile.pos_coverage.difference_count(&step.covered);
            if limit.is_some_and(|limit| !reaches(added, left, limit.saturating_sub(members))) {
                continue;
            }

            step.taken = Some(choice);
            effort += 1;
            group.truncate(members);
            group.push(choice);
            let covered = step.covered.union(&profile.pos_coverage);
            let negatives = step.negatives.union(&profile.neg_coverage);

            if covered.is_full(self.n_pos) {
                limit = Some(limit.map_or(group.len(), |limit| limit.min(group.len())));
                found.push(group.clone());
            } else {
                let next = self.step(
                    covered,
                    negatives,
                    group.len(),
                    limit,
                    self.branching,
                    excluded,
                );
                steps.push(next);
            }
        }

        for step in &steps {
            for &tried in &step.tried {
                excluded[tried] = false;
            }
        }
        found
    }

    /// The choices for the next member of a group of `members` that proves
    /// `covered` and `negatives`: the best `width` candidates, best first.
    ///
    /// A candidate has to add a positive, stay within what is left of the
    /// negative noise bound, not be `excluded`, and, when there is a size
    /// `limit`, add enough for the group to be finished within it.
    ///
    /// The score of a candidate adding `a` of the `left` positives to cover
    /// and `n` negatives of a remaining `budget` is `a / left - n / budget`,
    /// the second term nothing when it adds no negative. It is compared as
    /// `a * budget - n * left`, which orders the candidates the same way,
    /// `left` and `budget` being the same for all of them. Ties go to the
    /// smaller sub hypothesis, then the earlier.
    fn step(
        &self,
        covered: B,
        negatives: B,
        members: usize,
        limit: Option<usize>,
        width: usize,
        excluded: &[bool],
    ) -> Step<B> {
        let left = self.n_pos - covered.count();
        let budget = self.neg_noise.saturating_sub(negatives.count());
        let places = limit.map(|limit| limit.saturating_sub(members));

        /// Highest score first, then the smaller sub hypothesis, then the
        /// earlier.
        type Rank = (Reverse<i64>, (u8, u8), usize);

        // The best so far, in order, each with its index.
        let mut best: Vec<(Rank, usize)> = Vec::with_capacity(width + 1);
        for (i, profile) in self.profiles.iter().enumerate() {
            if excluded[i] {
                continue;
            }
            let added = profile.pos_coverage.difference_count(&covered);
            if added == 0 {
                continue;
            }
            let added_neg = profile.neg_coverage.difference_count(&negatives);
            if added_neg > budget {
                continue;
            }
            if places.is_some_and(|places| !reaches(added, left, places)) {
                continue;
            }

            // With no budget left `added_neg` is 0, and the score is the
            // share of the positives alone.
            let score = (added * budget.max(1)) as i64 - (added_neg * left) as i64;
            let rank = (Reverse(score), size(profile, self.tie_break_by_literals), i);
            if best.len() == width && rank > best[width - 1].0 {
                continue;
            }
            let at = best.partition_point(|(other, _)| *other < rank);
            best.insert(at, (rank, i));
            best.truncate(width);
        }

        Step {
            covered,
            negatives,
            choices: best.into_iter().map(|(_, i)| i).collect(),
            next: 0,
            taken: None,
            tried: Vec::new(),
        }
    }
}

/// Whether a member adding `added` of the `left` positives to cover leaves
/// the group able to be finished in `places` members, itself included.
///
/// It can when it adds at least its share, `left / places`. Passing over one
/// that does not loses no group: of any `places` members covering what is
/// left, one adds at least that share now, and the group is reached through
/// it, with the others still to choose from below.
fn reaches(added: usize, left: usize, places: usize) -> bool {
    added * places >= left
}

#[cfg(test)]
#[path = "../../unit_tests/top_set/search.rs"]
mod tests;

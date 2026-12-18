//! Why a positive example cannot be entailed within the negative noise
//! bound.
//!
//! For a run that [`within_tolerance`](super::within_tolerance) finds cannot go on: some positive
//! is entailed by no sub hypothesis within the bound, though sub hypotheses
//! over it do entail it.
//! [`report_positive`] gives, for such a positive, the negatives that come
//! with it, and example hypotheses from several angles:
//!
//! - what sets its covers apart: [`Lone`] covers, entailing it and as few
//!   other positives as possible, preferring ones with a literal nothing
//!   else has;
//! - what they have in common with the rest: a [`Pair`] of a cover and a
//!   hypothesis entailing no negative and, as nearly as any does, the same
//!   positives without it; preferring pairs that share literals;
//! - which invented predicates its covers have to themselves, lack, or
//!   share with the hypotheses entailing no negative: [`Definitions`];
//! - what entailing it costs a whole program: [`Greedy`] covers of the
//!   other positives, without it and with it;
//! - conclusions drawn from those, with the literals on either side of
//!   the [`Boundary`] between its covers and the clean hypotheses.
//!
//! Throughout, the hypotheses a positive's covers are set against are
//! those within the bound, called clean here: with a bound of none, the
//! hypotheses entailing no negative.
//!
//! The [`NoiseReport`] renders as plain text for the terminal and as
//! Markdown for a file.

use crate::term_utils::*;
use std::{
    cmp::Reverse,
    collections::{hash_map::Entry, HashMap, HashSet},
    sync::atomic::{AtomicU32, Ordering},
};

use rayon::prelude::*;
use smallvec::SmallVec;

use super::tolerance::{covered_by, NoisyPositive, Profiled};
use crate::bindings::Substitution;
use crate::{
    heap::{Heap, QueryHeap, Tag::Arg},
    hypothesis::{Hypothesis, OwnedPackedH},
    resolution::build,
    top_set::{
        coverage::{ExampleSet, HProfile},
        pipeline::SearchCtx,
    },
};

/// Sub sections, of one example each, in the unique properties section and
/// in the similarity comparisons section of a positive's report.
const EXAMPLE_LIMIT: usize = 2;
/// Width of the lines ruled between the report's sections.
const RULE_WIDTH: usize = 80;
/// Predicates given in each sub section of the predicate definitions
/// section of a positive's report.
const PRED_EXAMPLES: usize = 2;
/// Literals given on each side of the boundary in the conclusions.
const BOUNDARY_LITERALS: usize = 3;
/// Covers tried against the clean hypotheses, per set of other positives.
const COVERS_PER_SET: usize = 4;

/// A hypothesis proving a noisy positive, picked to show what sets its
/// covers apart.
#[derive(Debug)]
pub(super) struct Lone<B> {
    pub(super) h: u32,
    pub(super) pos_coverage: B,
    pub(super) neg_coverage: B,
    /// Its literals that no hypothesis not proving the positive has.
    pub(super) unique: Vec<String>,
}

/// A hypothesis proving a noisy positive, and the nearest there is to one
/// proving the same positives apart from it and no negative.
#[derive(Debug)]
pub(super) struct Pair<B> {
    pub(super) with: u32,
    /// The negatives `with` proves.
    pub(super) neg_coverage: B,
    /// The positives `with` proves besides the noisy one.
    pub(super) others: B,
    pub(super) without: u32,
    /// The positives `without` proves: `others` when there is such a
    /// hypothesis, else as near to it as any comes.
    pub(super) without_coverage: B,
    /// The literals both have.
    pub(super) shared: Vec<String>,
    /// The literals only `with` has.
    pub(super) only_with: Vec<String>,
    /// The literals only `without` has.
    pub(super) only_without: Vec<String>,
}

/// A literal and how many hypotheses have it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct LiteralUse {
    pub(super) literal: String,
    /// Hypotheses proving the noisy positive that have it.
    pub(super) in_covers: u32,
    /// Hypotheses proving no negative that have it.
    pub(super) in_clean: u32,
}

/// The literals that most tell the hypotheses proving a noisy positive
/// from those proving no negative: those with the largest difference
/// between the share of one group having them and the share of the other.
#[derive(Debug)]
pub(super) struct Boundary {
    pub(super) n_covers: usize,
    pub(super) n_clean: usize,
    /// More usual among the covers, the most lopsided first.
    pub(super) noisy: Vec<LiteralUse>,
    /// More usual among the clean hypotheses, the most lopsided first.
    pub(super) clean: Vec<LiteralUse>,
}

impl Boundary {
    /// Pick the literals from how many covers and how many clean
    /// hypotheses have each.
    pub(super) fn rank(
        in_covers: &HashMap<String, u32>,
        in_clean: &HashMap<String, u32>,
        n_covers: usize,
        n_clean: usize,
    ) -> Self {
        let share = |count: u32, of: usize| match of {
            0 => 0.0,
            of => count as f64 / of as f64,
        };
        // How much more of the covers have it than of the clean.
        let mut leans: Vec<(f64, LiteralUse)> = in_covers
            .keys()
            .chain(in_clean.keys().filter(|l| !in_covers.contains_key(*l)))
            .map(|literal| {
                let literal_use = LiteralUse {
                    literal: literal.clone(),
                    in_covers: in_covers.get(literal).copied().unwrap_or(0),
                    in_clean: in_clean.get(literal).copied().unwrap_or(0),
                };
                let lean =
                    share(literal_use.in_covers, n_covers) - share(literal_use.in_clean, n_clean);
                (lean, literal_use)
            })
            .collect();
        leans.sort_by(|(a, a_use), (b, b_use)| {
            b.total_cmp(a)
                .then_with(|| a_use.literal.cmp(&b_use.literal))
        });

        let noisy: Vec<&(f64, LiteralUse)> = leans.iter().filter(|(lean, _)| *lean > 0.0).collect();
        // The other side from the far end, equal leans still in name order.
        let mut clean: Vec<&(f64, LiteralUse)> =
            leans.iter().filter(|(lean, _)| *lean < 0.0).collect();
        clean.sort_by(|(a, _), (b, _)| a.total_cmp(b));
        let (noisy, clean) = (noisy.into_iter(), clean.into_iter());
        let take = |uses: &mut dyn Iterator<Item = &(f64, LiteralUse)>| -> Vec<LiteralUse> {
            uses.take(BOUNDARY_LITERALS)
                .map(|(_, literal_use)| literal_use.clone())
                .collect()
        };
        Self {
            n_covers,
            n_clean,
            noisy: take(&mut { noisy }),
            clean: take(&mut { clean }),
        }
    }
}

/// The example hypotheses for one noisy positive.
#[derive(Debug)]
pub(super) struct ExampleHypotheses<B = crate::top_set::coverage::Coverage> {
    pub(super) lone: Vec<Lone<B>>,
    pub(super) pairs: Vec<Pair<B>>,
    pub(super) definitions: Definitions,
    pub(super) greedy: Greedy<B>,
    pub(super) boundary: Boundary,
    /// The other positives every hypothesis proving the noisy one proves.
    pub(super) always_with: B,
}

/// An invented predicate's definition and how many hypotheses call it,
/// directly or through another definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct DefUse {
    /// Index of the definition in the `PredDefTable`.
    pub(super) def: u32,
    /// Hypotheses proving the noisy positive that call it.
    pub(super) in_covers: u32,
    /// Hypotheses proving no negative that call it.
    pub(super) in_clean: u32,
}

/// The invented predicates that tell the hypotheses proving a noisy
/// positive from those proving no negative, and those that do not.
#[derive(Debug)]
pub(super) struct Definitions {
    /// How many hypotheses prove the noisy positive.
    pub(super) n_covers: usize,
    /// How many hypotheses prove no negative.
    pub(super) n_clean: usize,
    /// Called by covers and by the fewest clean hypotheses; most covers
    /// first among equals.
    pub(super) noisy: Vec<DefUse>,
    /// Called by clean hypotheses and by the fewest covers; most clean
    /// hypotheses first among equals.
    pub(super) clean: Vec<DefUse>,
    /// Called by the largest share of both, going by the smaller share.
    pub(super) common: Vec<DefUse>,
}

impl Definitions {
    /// Pick the definitions from how many covers and how many clean
    /// hypotheses call each, by definition index.
    pub(super) fn rank(
        in_covers: &[u32],
        in_clean: &[u32],
        n_covers: usize,
        n_clean: usize,
    ) -> Self {
        let uses = || {
            (0..in_covers.len()).map(|def| DefUse {
                def: def as u32,
                in_covers: in_covers[def],
                in_clean: in_clean[def],
            })
        };
        // Shares compared without dividing: a/n_covers against b/n_clean.
        let smaller_share = |d: &DefUse| {
            (d.in_covers as u128 * n_clean as u128).min(d.in_clean as u128 * n_covers as u128)
        };
        Self {
            n_covers,
            n_clean,
            noisy: least(uses().filter(|d| d.in_covers > 0), |d| {
                (d.in_clean, Reverse(d.in_covers))
            }),
            clean: least(uses().filter(|d| d.in_clean > 0), |d| {
                (d.in_covers, Reverse(d.in_clean))
            }),
            common: least(uses().filter(|d| d.in_covers > 0 && d.in_clean > 0), |d| {
                Reverse(smaller_share(d))
            }),
        }
    }
}

/// The [`PRED_EXAMPLES`] definitions with the least `key`, least first; the
/// earlier definition of two with the same key.
fn least<K: Ord>(uses: impl Iterator<Item = DefUse>, key: impl Fn(&DefUse) -> K) -> Vec<DefUse> {
    let mut least: Vec<(K, DefUse)> = Vec::with_capacity(PRED_EXAMPLES + 1);
    for def_use in uses {
        let key = key(&def_use);
        if least.len() == PRED_EXAMPLES && key >= least[PRED_EXAMPLES - 1].0 {
            continue;
        }
        let at = least.partition_point(|(other, _)| *other <= key);
        least.insert(at, (key, def_use));
        least.truncate(PRED_EXAMPLES);
    }
    least.into_iter().map(|(_, def_use)| def_use).collect()
}

/// Two greedy covers of the positives proved within the noise bound:
/// one of just those, and one of those and a noisy positive, which may
/// also use the hypotheses over the bound that prove the fewest
/// negatives alongside it ([`NoisyPositive::smallest`]).
///
/// The negatives are those the sub hypotheses prove each on their own;
/// together they could prove more.
#[derive(Debug)]
pub(super) struct Greedy<B> {
    pub(super) without: Vec<u32>,
    pub(super) without_neg: B,
    pub(super) with: Vec<u32>,
    pub(super) with_neg: B,
}

impl<B: ExampleSet> ExampleHypotheses<B> {
    /// Pick the examples for `positive`, from the profiles within the
    /// noise bound (`top_set`) and over it (`over_general`).
    pub(super) fn find(
        positive: &NoisyPositive<B>,
        top_set: &[HProfile<B>],
        over_general: &[HProfile<B>],
        pos_goals: &[usize],
        ctx: SearchCtx,
    ) -> Self {
        let pos = positive.pos;
        // The examples' own predicates are in every hypothesis, so say
        // nothing about any one of them.
        let mut targets: Vec<usize> = pos_goals
            .iter()
            .map(|&goal| ctx.heap.symbol_arity(goal).0)
            .collect();
        targets.sort_unstable();
        targets.dedup();
        let targets = targets.as_slice();

        let covers: Vec<Cover<B>> = over_general
            .par_iter()
            .filter(|profile| profile.pos_coverage.get(pos))
            .map(|profile| Cover {
                profile,
                literals: literals(profile.h, targets, ctx),
                unique: Vec::new(),
            })
            .collect();
        let mut finder = Finder {
            pos,
            targets,
            covers,
            ctx,
        };
        let boundary = finder.mark_unique(top_set, over_general);
        let always_with = finder
            .covers
            .iter()
            .fold(B::full(pos_goals.len()), |all, cover| {
                all.intersection(&cover.profile.pos_coverage)
            })
            .difference(&B::from_indices([pos]));
        Self {
            boundary,
            always_with,
            lone: finder.lone(),
            pairs: finder.pairs(top_set),
            definitions: finder.definitions(top_set),
            greedy: finder.greedy(positive, top_set, over_general),
        }
    }
}

/// A hypothesis proving the noisy positive.
struct Cover<'p, B> {
    profile: &'p HProfile<B>,
    /// Its literals, sorted.
    literals: Vec<String>,
    /// Those of them nothing but a cover has.
    unique: Vec<String>,
}

/// The search for one positive's [`ExampleHypotheses`].
struct Finder<'p, 'c, B> {
    pos: usize,
    targets: &'p [usize],
    covers: Vec<Cover<'p, B>>,
    ctx: SearchCtx<'c>,
}

impl<B: ExampleSet> Finder<'_, '_, B> {
    /// Fill in each cover's `unique` literals: those no hypothesis outside
    /// the covers has. The same pass over the hypotheses counts the
    /// literals of the clean ones, for the [`Boundary`].
    fn mark_unique(&mut self, top_set: &[HProfile<B>], over_general: &[HProfile<B>]) -> Boundary {
        let candidates: HashSet<&str> = self
            .covers
            .iter()
            .flat_map(|cover| cover.literals.iter().map(String::as_str))
            .collect();
        let (pos, targets, ctx) = (self.pos, self.targets, self.ctx);
        let neg_noise = ctx.parallel.neg_noise;

        type Seen = (HashSet<String>, HashMap<String, u32>, usize);
        let (elsewhere, in_clean, n_clean): Seen = top_set
            .par_iter()
            .chain(over_general.par_iter())
            .filter(|profile| !profile.pos_coverage.get(pos))
            .fold(
                Seen::default,
                |(mut seen, mut in_clean, mut n_clean), profile| {
                    // Within the bound, as every one of `top_set` is.
                    let is_clean = profile.neg_coverage.count() <= neg_noise;
                    n_clean += is_clean as usize;
                    for literal in literals(profile.h, targets, ctx) {
                        if is_clean {
                            *in_clean.entry(literal.clone()).or_default() += 1;
                        }
                        if candidates.contains(literal.as_str()) {
                            seen.insert(literal);
                        }
                    }
                    (seen, in_clean, n_clean)
                },
            )
            .reduce(Seen::default, |mut all, (seen, in_clean, n_clean)| {
                all.0.extend(seen);
                for (literal, count) in in_clean {
                    *all.1.entry(literal).or_default() += count;
                }
                all.2 += n_clean;
                all
            });

        let mut in_covers: HashMap<String, u32> = HashMap::new();
        for cover in &mut self.covers {
            for literal in &cover.literals {
                *in_covers.entry(literal.clone()).or_default() += 1;
            }
            cover.unique = cover
                .literals
                .iter()
                .filter(|literal| !elsewhere.contains(*literal))
                .cloned()
                .collect();
        }
        Boundary::rank(&in_covers, &in_clean, self.covers.len(), n_clean)
    }

    /// The covers that best show what is particular to them: first those
    /// with a unique literal, then those proving the fewest positives, then
    /// the fewest negatives, then the smallest.
    fn lone(&self) -> Vec<Lone<B>> {
        let mut order: Vec<&Cover<B>> = self.covers.iter().collect();
        order.sort_by_key(|cover| {
            let profile = cover.profile;
            (
                cover.unique.is_empty(),
                profile.pos_coverage.count(),
                profile.neg_coverage.count(),
                profile.n_clauses,
                profile.n_literals,
                profile.h,
            )
        });

        // Each further example is the best one whose unique literals differ
        // from those already picked, while there is one.
        let mut picked: Vec<&Cover<B>> = Vec::new();
        while picked.len() < EXAMPLE_LIMIT.min(order.len()) {
            let fresh = |cover: &&&Cover<B>| picked.iter().all(|p| p.unique != cover.unique);
            let unpicked =
                |cover: &&&Cover<B>| picked.iter().all(|p| p.profile.h != cover.profile.h);
            let next = order.iter().find(|c| unpicked(c) && fresh(c));
            let next = next.or_else(|| order.iter().find(unpicked));
            picked.push(next.expect("fewer picked than there are covers"));
        }

        picked
            .into_iter()
            .map(|cover| Lone {
                h: cover.profile.h,
                pos_coverage: cover.profile.pos_coverage,
                neg_coverage: cover.profile.neg_coverage,
                unique: cover.unique.clone(),
            })
            .collect()
    }

    /// Pairs of a cover and the hypothesis nearest to proving the cover's
    /// other positives, of those proving no negative. Nearest is fewest of
    /// those positives missed, then fewest further ones proved, then most
    /// literals shared with the cover.
    ///
    /// A pair after the first is weighted towards differing from those
    /// already picked, in the positives its two hypotheses have in common
    /// and in the literals they share.
    fn pairs(&self, top_set: &[HProfile<B>]) -> Vec<Pair<B>> {
        // The covers by the positives they prove besides this one, the
        // least noisy and smallest few of each.
        let mut by_others: HashMap<B, Vec<&Cover<B>>> = HashMap::new();
        for cover in &self.covers {
            let others = cover
                .profile
                .pos_coverage
                .difference(&B::from_indices([self.pos]));
            if !others.is_empty() {
                by_others.entry(others).or_default().push(cover);
            }
        }
        for covers in by_others.values_mut() {
            covers.sort_by_key(|cover| {
                let profile = cover.profile;
                (
                    profile.neg_coverage.count(),
                    profile.n_clauses,
                    profile.n_literals,
                    profile.h,
                )
            });
            covers.truncate(COVERS_PER_SET);
        }

        // Per set of other positives, the nearest coverages any clean
        // hypothesis has; kept as clean coverage -> the sets it is nearest.
        let clean_sets: HashSet<B> = top_set.iter().map(|profile| profile.pos_coverage).collect();
        let distance =
            |others: B, set: B| (others.difference_count(&set), set.difference_count(&others));
        let mut nearest_to: HashMap<B, Vec<B>> = HashMap::new();
        for &others in by_others.keys() {
            // Missing every one of them is not near at all.
            let n_others = others.count();
            let near = |set: &&B| distance(others, **set).0 < n_others;
            let Some(nearest) = clean_sets
                .iter()
                .filter(near)
                .map(|&s| distance(others, s))
                .min()
            else {
                continue;
            };
            for &set in &clean_sets {
                if distance(others, set) == nearest {
                    nearest_to.entry(set).or_default().push(others);
                }
            }
        }

        // The candidates: per set and per list of shared literals, a cover
        // and the smallest clean hypothesis with a nearest coverage.
        let mut candidates: HashMap<(B, Vec<String>), _> = HashMap::new();
        for without in top_set {
            let Some(sets) = nearest_to.get(&without.pos_coverage) else {
                continue;
            };
            let has = literals(without.h, self.targets, self.ctx);
            let size = |profile: &HProfile<B>| (profile.n_clauses, profile.n_literals);
            for others in sets {
                for &cover in &by_others[others] {
                    let shared = intersection(&cover.literals, &has);
                    match candidates.entry((*others, shared)) {
                        Entry::Vacant(entry) => {
                            entry.insert((cover, without));
                        }
                        Entry::Occupied(mut entry) => {
                            if size(without) < size(entry.get().1) {
                                entry.insert((cover, without));
                            }
                        }
                    }
                }
            }
        }

        struct Candidate<'c, 'p, B> {
            others: B,
            shared: Vec<String>,
            cover: &'c Cover<'p, B>,
            without: &'p HProfile<B>,
        }
        impl<B: ExampleSet> Candidate<'_, '_, B> {
            /// The positives the two hypotheses have in common.
            fn common(&self) -> B {
                self.others.intersection(&self.without.pos_coverage)
            }
        }
        let mut candidates: Vec<Candidate<B>> = candidates
            .into_iter()
            .map(|((others, shared), (cover, without))| Candidate {
                others,
                shared,
                cover,
                without,
            })
            .collect();
        // Best first on their own merits; ties go to the earlier one.
        candidates.sort_by_key(|c| {
            (
                distance(c.others, c.without.pos_coverage),
                Reverse(c.shared.len()),
                Reverse(c.others.count()),
                c.cover.profile.neg_coverage.count(),
                c.cover.profile.h,
                c.without.h,
            )
        });

        let mut picked: Vec<Candidate<B>> = Vec::new();
        while picked.len() < EXAMPLE_LIMIT && !candidates.is_empty() {
            let shown: HashSet<&String> = picked.iter().flat_map(|p| &p.shared).collect();
            let next = candidates
                .iter()
                .enumerate()
                .min_by_key(|(_, c)| {
                    // How far it repeats the pairs already picked.
                    let repeats: usize = picked
                        .iter()
                        .map(|p| {
                            (p.common() == c.common()) as usize + (p.shared == c.shared) as usize
                        })
                        .sum();
                    let unseen = c.shared.iter().filter(|l| !shown.contains(l)).count();
                    (
                        repeats,
                        distance(c.others, c.without.pos_coverage),
                        Reverse(unseen),
                        Reverse(c.shared.len()),
                    )
                })
                .map(|(index, _)| index)
                .expect("candidates is not empty");
            picked.push(candidates.remove(next));
        }

        picked
            .into_iter()
            .map(|c| {
                let has = literals(c.without.h, self.targets, self.ctx);
                Pair {
                    with: c.cover.profile.h,
                    neg_coverage: c.cover.profile.neg_coverage,
                    others: c.others,
                    without: c.without.h,
                    without_coverage: c.without.pos_coverage,
                    only_with: difference(&c.cover.literals, &has),
                    only_without: difference(&has, &c.cover.literals),
                    shared: c.shared,
                }
            })
            .collect()
    }

    /// Count the covers and the clean hypotheses calling each definition,
    /// and pick the [`Definitions`] from the counts.
    fn definitions(&self, top_set: &[HProfile<B>]) -> Definitions {
        let ctx = self.ctx;
        let count = |profiles: Vec<&HProfile<B>>| -> (Vec<u32>, usize) {
            let uses: Vec<AtomicU32> = (0..ctx.pdt.len()).map(|_| AtomicU32::new(0)).collect();
            profiles.par_iter().for_each(|profile| {
                let mut defs = SmallVec::new();
                let hypothesis = ctx.hypotheses.get(profile.h as usize);
                ctx.pdt.dependencies(hypothesis.iter(), ctx.heap, &mut defs);
                for def in defs {
                    uses[def as usize].fetch_add(1, Ordering::Relaxed);
                }
            });
            let uses = uses.into_iter().map(AtomicU32::into_inner).collect();
            (uses, profiles.len())
        };

        let (in_covers, n_covers) = count(self.covers.iter().map(|c| c.profile).collect());
        let (in_clean, n_clean) = count(top_set.iter().collect());
        Definitions::rank(&in_covers, &in_clean, n_covers, n_clean)
    }

    /// The [`Greedy`] covers for `positive`. Other noisy positives are in
    /// neither: only positives proved within the bound are covered.
    fn greedy(
        &self,
        positive: &NoisyPositive<B>,
        top_set: &[HProfile<B>],
        over_general: &[HProfile<B>],
    ) -> Greedy<B> {
        let within = covered_by(top_set);
        let least_noisy = over_general.iter().filter(|profile| {
            positive
                .smallest
                .iter()
                .any(|(set, _)| *set == profile.neg_coverage)
        });

        let without = greedy_cover(top_set.iter(), within);
        let with = greedy_cover(
            top_set.iter().chain(least_noisy),
            within.union(&B::from_indices([self.pos])),
        );
        let negatives = |group: &[&HProfile<B>]| {
            let none = B::empty();
            group
                .iter()
                .fold(none, |all, profile| all.union(&profile.neg_coverage))
        };
        Greedy {
            without_neg: negatives(&without),
            without: without.iter().map(|profile| profile.h).collect(),
            with_neg: negatives(&with),
            with: with.iter().map(|profile| profile.h).collect(),
        }
    }
}

/// Cover the positives `target` greedily from `pool`: whichever profile
/// proves most of those still uncovered, then fewest negatives, then the
/// smallest, until none proves any more.
fn greedy_cover<'p, B: ExampleSet>(
    pool: impl Iterator<Item = &'p HProfile<B>> + Clone,
    target: B,
) -> Vec<&'p HProfile<B>> {
    let mut uncovered = target;
    let mut picked = Vec::new();
    while !uncovered.is_empty() {
        let gain = |profile: &HProfile<B>| profile.pos_coverage.intersection(&uncovered).count();
        let best = pool
            .clone()
            .filter(|profile| gain(profile) > 0)
            .min_by_key(|profile| {
                (
                    Reverse(gain(profile)),
                    profile.neg_coverage.count(),
                    profile.n_clauses,
                    profile.n_literals,
                    profile.h,
                )
            });
        let Some(best) = best else {
            break;
        };
        uncovered.difference_with(&best.pos_coverage);
        picked.push(best);
    }
    picked
}

/// The literals of sub hypothesis `h` and of the definitions it depends on,
/// as text, sorted. Each literal's variables are named afresh in the order
/// it has them, so a literal reads the same whatever clause it is in.
/// Leaves out literals of `targets` and of invented predicates, whose names
/// are particular to a definition.
fn literals(h: u32, targets: &[usize], ctx: SearchCtx) -> Vec<String> {
    let meta_subs = ctx
        .pdt
        .check_meta_subs(ctx.hypotheses.get(h as usize), ctx.heap);
    let hypothesis = meta_subs.as_slice();
    let mut heap = QueryHeap::new(ctx.heap);

    let mut literals = Vec::new();
    for index in 0..hypothesis.len() {
        let template = hypothesis.template(index, ctx.state.program);
        let threshold = template
            .meta_threshold()
            .expect("a hypothesis clause instantiates a meta clause");
        let mut substitution = Substitution::new(template.arg_count);
        hypothesis.load_sub(
            index,
            &mut substitution.arg_regs[threshold..template.arg_count],
        );
        for &literal in template.iter() {
            let addr = build(&mut heap, &mut substitution, Some(threshold), literal);
            let symbol = heap.symbol_arity(addr).0;
            if targets.contains(&symbol) || ctx.pdt.defines(symbol) {
                continue;
            }
            // The cells just built are this literal's alone.
            let mut seen: Vec<usize> = Vec::new();
            for cell in addr..heap.heap_len() {
                if let (Arg, arg_id) = heap[cell] {
                    let renamed = seen.iter().position(|&id| id == arg_id);
                    heap[cell].1 = renamed.unwrap_or_else(|| {
                        seen.push(arg_id);
                        seen.len() - 1
                    });
                }
            }
            literals.push(heap.term_string(addr, ctx.state.symbols));
        }
    }
    literals.sort_unstable();
    literals.dedup();
    literals
}

/// The elements two sorted lists share.
fn intersection(a: &[String], b: &[String]) -> Vec<String> {
    a.iter()
        .filter(|literal| b.binary_search(literal).is_ok())
        .cloned()
        .collect()
}

/// The elements of the first sorted list the second lacks.
fn difference(a: &[String], b: &[String]) -> Vec<String> {
    a.iter()
        .filter(|literal| b.binary_search(literal).is_err())
        .cloned()
        .collect()
}

/// One piece of a [`NoiseReport`].
#[derive(Debug)]
enum Block {
    /// What the report is of; once, first.
    Title(String),
    /// The start of one example's report, named for the example.
    Example(String),
    Section(&'static str),
    SubSection,
    /// A heading and the items under it.
    List(String, Vec<String>),
    Line(String),
}

/// The report, to be written out as text or as Markdown.
#[derive(Debug, Default)]
pub(in crate::top_set) struct NoiseReport {
    blocks: Vec<Block>,
}

impl NoiseReport {
    /// An empty report, headed by what it is a report of.
    pub(super) fn new(title: impl Into<String>) -> Self {
        Self {
            blocks: vec![Block::Title(title.into())],
        }
    }

    pub(super) fn section(&mut self, name: &'static str) {
        self.blocks.push(Block::Section(name));
    }

    fn sub_section(&mut self) {
        self.blocks.push(Block::SubSection);
    }

    pub(super) fn list(
        &mut self,
        heading: impl Into<String>,
        items: impl IntoIterator<Item = String>,
    ) {
        let items = items.into_iter().collect();
        self.blocks.push(Block::List(heading.into(), items));
    }

    pub(super) fn line(&mut self, text: impl Into<String>) {
        self.blocks.push(Block::Line(text.into()));
    }

    /// Print the report to the terminal, under its heading.
    pub(in crate::top_set) fn print(&self) {
        println!("=== Noise ===\n{}", self.text());
    }

    /// Write the report as Markdown to `noise_report_<time>.md` in the
    /// working directory, and print where it went or why it could not be
    /// written.
    pub(in crate::top_set) fn write_to_file(&self) {
        let time_stamp = chrono::Utc::now().format("%d-%m-%Y,%H:%M:%S");
        let path = format!("noise_report_{time_stamp}.md");
        match std::fs::write(&path, self.markdown()) {
            Ok(()) => println!("Noise report written to {path}"),
            Err(error) => eprintln!("Could not write {path}: {error}"),
        }
    }

    /// For the terminal: sections ruled off with `=`, sub sections with
    /// `-`, positives with a double `=`, and lists tab indented.
    pub(super) fn text(&self) -> String {
        let section = "=".repeat(RULE_WIDTH) + "\n";
        let sub_section = "-".repeat(RULE_WIDTH) + "\n";
        let mut text = String::new();
        for block in &self.blocks {
            match block {
                Block::Title(title) => text += &format!("{title}\n"),
                Block::Example(_) => text += &format!("{section}{section}"),
                Block::Section(name) => text += &format!("{section}{name}\n"),
                Block::SubSection => text += &sub_section,
                Block::List(heading, items) => {
                    text += &format!("{heading}\n");
                    for item in items {
                        text += &format!("\t{item}\n");
                    }
                }
                Block::Line(line) => text += &format!("{line}\n"),
            }
        }
        text
    }

    /// For a file: a heading per positive and per section, a rule per sub
    /// section, and lists as bullets of code.
    fn markdown(&self) -> String {
        let mut markdown = String::new();
        for block in &self.blocks {
            match block {
                Block::Title(title) => markdown += &format!("# Noise report\n\n{title}\n\n"),
                Block::Example(name) => markdown += &format!("## `{name}`\n\n"),
                Block::Section(name) => markdown += &format!("### {name}\n\n"),
                Block::SubSection => markdown += "---\n\n",
                Block::List(heading, items) => {
                    markdown += &format!("**{heading}**\n\n");
                    for item in items {
                        markdown += &format!("- `{item}`\n");
                    }
                    if !items.is_empty() {
                        markdown += "\n";
                    }
                }
                Block::Line(line) => markdown += &format!("{line}\n\n"),
            }
        }
        markdown
    }
}

/// "1 sub hypothesis", "3 sub hypotheses".
fn sub_hypotheses(count: usize) -> String {
    match count {
        1 => "1 sub hypothesis".to_string(),
        count => format!("{count} sub hypotheses"),
    }
}

/// How the hypotheses within the negative noise bound are spoken of.
pub(super) fn within_bound(neg_noise: usize) -> String {
    match neg_noise {
        0 => "entailing no negative".to_string(),
        1 => "entailing at most 1 negative".to_string(),
        neg_noise => format!("entailing at most {neg_noise} negatives"),
    }
}

/// Add the part of the report on a noisy positive, in six sections.
///
pub(super) fn report_positive<B: ExampleSet>(
    report: &mut NoiseReport,
    positive: &NoisyPositive<B>,
    profiled: Profiled<B>,
) {
    let Profiled {
        top_set,
        over_general,
        pos_goals,
        neg_goals,
        ctx,
    } = profiled;
    let examples = &ExampleHypotheses::find(positive, top_set, over_general, pos_goals, ctx);
    let mut heap = QueryHeap::new(ctx.heap);
    // The hypotheses the positive's own are set against.
    let bound = &within_bound(ctx.parallel.neg_noise);

    let names = |heap: &QueryHeap, set: B, goals: &[usize]| -> Vec<String> {
        set.indices()
            .into_iter()
            .map(|example| heap.term_string(goals[example], ctx.state.symbols))
            .collect()
    };
    let hypotheses = |count: usize| match count {
        1 => "1 hypothesis".to_string(),
        count => format!("{count} hypotheses"),
    };
    // The clauses of a hypothesis and its definitions.
    let clauses = |heap: &mut QueryHeap, h: u32| -> Vec<String> {
        let meta_subs = ctx
            .pdt
            .check_meta_subs(ctx.hypotheses.get(h as usize), ctx.heap);
        meta_subs
            .as_slice()
            .clause_strings(heap, ctx.state.program, ctx.state.symbols)
    };

    let name = heap.term_string(pos_goals[positive.pos], ctx.state.symbols);
    report.blocks.push(Block::Example(name));

    // The noisy positive and its minimal negative set.
    report.list(
        format!(
            "Noisy positive (entailed by {})",
            hypotheses(positive.covering)
        ),
        [heap.term_string(pos_goals[positive.pos], ctx.state.symbols)],
    );
    if positive.shared_is_minimal() {
        report.list(
            format!(
                "Minimal negatives (entailed alone by {})",
                hypotheses(positive.smallest[0].1)
            ),
            names(&heap, positive.shared, neg_goals),
        );
    } else {
        match positive.shared.is_empty() {
            true => report.line("No negative is entailed by all of them"),
            false => report.list(
                "Negatives entailed by all of them",
                names(&heap, positive.shared, neg_goals),
            ),
        }
        for &(set, count) in &positive.smallest {
            report.list(
                format!(
                    "Smallest negative set (entailed alone by {})",
                    hypotheses(count)
                ),
                names(&heap, set, neg_goals),
            );
        }
    }
    // The minimal set is long enough to name once.
    let negatives = |report: &mut NoiseReport, heap: &QueryHeap, set: B| {
        if positive.shared_is_minimal() && set == positive.shared {
            report.line("Entails the minimal negatives");
        } else if set.count() == 0 {
            report.line("Entails no negative");
        } else {
            report.list("Negatives entailed", names(heap, set, neg_goals));
        }
    };
    // A heading is left out when it has nothing under it.
    let optional = |report: &mut NoiseReport, heading: &str, items: Vec<String>| {
        if !items.is_empty() {
            report.list(heading, items);
        }
    };

    report.section("Predicate definitions");
    let definitions = &examples.definitions;
    let sub_sections = [
        (
            format!("Least used by hypotheses {bound}"),
            &definitions.noisy,
        ),
        (
            "Least used by hypotheses entailing the noisy positive".to_string(),
            &definitions.clean,
        ),
        ("Most used by both".to_string(), &definitions.common),
    ];
    for (heading, def_uses) in sub_sections {
        report.sub_section();
        report.line(heading);
        if def_uses.is_empty() {
            report.line("No such invented predicate");
        }
        for def_use in def_uses {
            // Its own clauses name it, so it is found among the
            // definitions they call, with those it depends on.
            let mut defs = SmallVec::new();
            let own = ctx.pdt.get(def_use.def as usize);
            ctx.pdt.dependencies(own.iter(), ctx.heap, &mut defs);
            let meta_subs: OwnedPackedH<'_> = defs
                .iter()
                .flat_map(|&def| {
                    let def = ctx.pdt.get(def as usize);
                    (0..def.len()).map(move |clause| def.get(clause))
                })
                .collect();
            let clauses = meta_subs.as_slice().clause_strings(
                &mut heap,
                ctx.state.program,
                ctx.state.symbols,
            );
            report.list("Definition", clauses);
            report.line(format!(
                "Used by {} of {} entailing the noisy positive, and {} of {} {bound}",
                def_use.in_covers,
                hypotheses(definitions.n_covers),
                def_use.in_clean,
                hypotheses(definitions.n_clean),
            ));
        }
    }

    report.section("Unique properties");
    for lone in &examples.lone {
        report.sub_section();
        report.list("Hypothesis", clauses(&mut heap, lone.h));
        optional(
            report,
            "Literals only hypotheses entailing the noisy positive have",
            lone.unique.clone(),
        );
        let others = lone
            .pos_coverage
            .difference(&B::from_indices([positive.pos]));
        optional(
            report,
            "Other positives entailed",
            names(&heap, others, pos_goals),
        );
        negatives(report, &heap, lone.neg_coverage);
    }

    report.section("Comparisons");
    if examples.pairs.is_empty() {
        report.line(format!(
            "No hypothesis entails any of the same positives and {}",
            bound.trim_start_matches("entailing ")
        ));
    }
    for pair in &examples.pairs {
        report.sub_section();
        report.list(
            "Hypothesis entailing the noisy positive",
            clauses(&mut heap, pair.with),
        );
        report.list(
            "Other positives entailed",
            names(&heap, pair.others, pos_goals),
        );
        negatives(report, &heap, pair.neg_coverage);

        let (others, without) = (pair.others, pair.without_coverage);
        report.list(
            format!("Nearest hypothesis without it, {bound}"),
            clauses(&mut heap, pair.without),
        );
        report.list(
            "Positives entailed by both",
            names(&heap, others.intersection(&without), pos_goals),
        );
        optional(
            report,
            "Positives it does not entail",
            names(&heap, others.difference(&without), pos_goals),
        );
        optional(
            report,
            "Further positives it entails",
            names(&heap, without.difference(&others), pos_goals),
        );
        optional(report, "Literals both have", pair.shared.clone());
        optional(
            report,
            "Literals only the hypothesis entailing it has",
            pair.only_with.clone(),
        );
        optional(
            report,
            "Literals only the hypothesis without it has",
            pair.only_without.clone(),
        );
    }

    report.section("Greedy hypothesis");
    let greedy = &examples.greedy;
    let pool = match positive.shared_is_minimal() {
        true => "the minimal negatives",
        false => "a smallest negative set",
    };
    let runs = [
        (
            "Without the noisy positive".to_string(),
            &greedy.without,
            greedy.without_neg,
        ),
        (
            format!("With the noisy positive, adding hypotheses entailing {pool}"),
            &greedy.with,
            greedy.with_neg,
        ),
    ];
    for (heading, group, neg_coverage) in runs {
        report.sub_section();
        let sub_hypotheses = group.iter().map(|&h| ctx.hypotheses.get(h as usize));
        let meta_subs = ctx.pdt.union_meta_subs(sub_hypotheses, ctx.heap);
        let clauses =
            meta_subs
                .as_slice()
                .clause_strings(&mut heap, ctx.state.program, ctx.state.symbols);
        report.list(
            format!(
                "{heading} ({} sub {})",
                group.len(),
                if group.len() == 1 {
                    "hypothesis"
                } else {
                    "hypotheses"
                }
            ),
            clauses,
        );
        negatives(report, &heap, neg_coverage);
    }

    report.section("Conclusions");
    let count = |count: usize, one: &str| match count {
        1 => format!("1 {one}"),
        count => format!("{count} {one}s"),
    };
    match positive.shared.count() {
        0 => report.line(format!(
            "No one negative comes with the noisy positive every time, but entailing it \
                 costs at least {}.",
            count(positive.fewest, "negative")
        )),
        shared => {
            report.line(format!(
                "No hypothesis tells the noisy positive from {}: every hypothesis \
                     entailing it entails {} too. Either an example is mislabelled, or the \
                     background knowledge and/or meta-rules lack what is needed to form a \
                     hypothesis separating them.",
                count(shared, "negative"),
                if shared == 1 {
                    "that negative"
                } else {
                    "those negatives"
                }
            ));
            if !positive.shared_is_minimal() {
                report.line(format!(
                    "Entailing it costs at least {}.",
                    count(positive.fewest, "negative")
                ));
            }
        }
    }
    optional(
        report,
        "Positives every hypothesis entailing it also entails",
        names(&heap, examples.always_with, pos_goals),
    );
    let boundary = &examples.boundary;
    let uses = |uses: &[LiteralUse]| -> Vec<String> {
        uses.iter()
            .map(|u| {
                format!(
                    "{} (in {} of {} entailing it, {} of {} {bound})",
                    u.literal, u.in_covers, boundary.n_covers, u.in_clean, boundary.n_clean
                )
            })
            .collect()
    };
    optional(
        report,
        "Literals most particular to hypotheses entailing the noisy positive",
        uses(&boundary.noisy),
    );
    optional(
        report,
        &format!("Literals most particular to hypotheses {bound}"),
        uses(&boundary.clean),
    );
    report.line(format!(
        "A greedy cover of the other positives takes {} and entails {}; with the noisy \
             positive it takes {} and entails {}.",
        sub_hypotheses(greedy.without.len()),
        count(greedy.without_neg.count(), "negative"),
        sub_hypotheses(greedy.with.len()),
        count(greedy.with_neg.count(), "negative"),
    ));
}

/// A toy learning problem.
///
/// Target `t/1`, positives `t(p1)`..`t(p5)`, negatives `t(n1)`..`t(n3)`,
/// and sub hypotheses of clauses `head(X):-body(X)` over background
/// predicates that each hold of the examples listed:
///
/// | body | positives | negatives  |
/// |------|-----------|------------|
/// | a    | p1, p2    |            |
/// | b    | p2, p3    | n1         |
/// | c    | p3        | n1, n2     |
/// | d    | p4        | n1         |
/// | e    | p4        | n2         |
/// | f    | p4        | n1, n2, n3 |
/// | g    | p4        | n1, n2     |
/// | h    | p4        | n1, n3     |
/// | i    | p2        |            |
/// | k    | p3        | n1         |
/// | m    | p1, p2, p3| n2         |
///
/// With one hypothesis `t(X):-body(X)` for each of `a`..`f` ([`BASE`]):
/// `p1` and `p2` are covered cleanly, `p3` only with `n1` (and `b` needs
/// nothing more), `p4` only with a negative but no one negative in
/// particular, and nothing covers `p5`.
#[cfg(test)]
#[path = "../../../unit_tests/top_set/noise/report.rs"]
mod tests;

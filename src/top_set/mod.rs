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

use crate::app::SymbolDB;
use coverage::{build_profiles, specialise, ExampleSet, HProfile};
use noise::within_tolerance;

pub(crate) use merge::{HypothesisMsg, SmallH};
pub(crate) use pipeline::{learn, Generaliser};
use pool::best_of_pool;
pub(crate) use predicate_unification::PredDef;
use search::{undominated, Search, BRANCHING_FACTOR, MAX_EFFORT};

use crate::{
    heap::{Heap, ProgramHeap, QueryHeap},
    hypothesis::{Hypothesis, OwnedPackedH, PackedH, PackedMetaSubGroups},
    program::{PredicateTable, SymbolArity},
    ParallelConfig, ResolutionConfig,
};
use predicate_unification::PredDefTable;

/// The read-only program context every stage after generalisation needs.
///
/// These travel together through profiling, the noise report and the pool,
/// so they are passed as one value rather than re-listed at each hop.
/// `Copy`, so handing it on costs nothing.
#[derive(Clone, Copy)]
struct SearchCtx<'a> {
    pub(super) heap: &'a ProgramHeap,
    pub(super) predicate_table: &'a PredicateTable,
    pub(super) symbols: &'a SymbolDB,
    /// The hypotheses, named by index.
    pub(super) hypotheses: &'a PackedMetaSubGroups,
    /// The definitions of the predicates they invent.
    pub(super) pdt: &'a PredDefTable,
    pub(super) config: ResolutionConfig,
    pub(super) parallel: ParallelConfig,
}

impl<'a> SearchCtx<'a> {
    fn new(
        heap: &'a ProgramHeap,
        predicate_table: &'a PredicateTable,
        symbols: &'a SymbolDB,
        hypotheses: &'a PackedMetaSubGroups,
        pdt: &'a PredDefTable,
        config: ResolutionConfig,
        parallel: ParallelConfig,
    ) -> Self {
        Self {
            heap,
            predicate_table,
            symbols,
            hypotheses,
            pdt,
            config,
            parallel,
        }
    }
}

/// The top set of the sub hypotheses in `ctx`, reduced to the hypotheses
/// learned: as Prolog source and best first, or `None` when there is none
/// to return.
///
/// `pos_goals` and `neg_goals` are the examples, compiled onto the program
/// heap. At most 1024 of either can be learned from.
fn specialise_and_reduce(
    pos_goals: &[usize],
    neg_goals: &[usize],
    ctx: SearchCtx,
) -> Option<Vec<String>> {
    // The narrowest sets that hold the examples: there is one profile to a
    // sub hypothesis, and the search reads them all at every step.
    let most = pos_goals.len().max(neg_goals.len());
    match most {
        0..=8 => specialise_and_reduce_as::<u8>(pos_goals, neg_goals, ctx),
        9..=16 => specialise_and_reduce_as::<u16>(pos_goals, neg_goals, ctx),
        17..=32 => specialise_and_reduce_as::<u32>(pos_goals, neg_goals, ctx),
        33..=64 => specialise_and_reduce_as::<u64>(pos_goals, neg_goals, ctx),
        65..=128 => specialise_and_reduce_as::<u128>(pos_goals, neg_goals, ctx),
        129..=256 => specialise_and_reduce_as::<[u128; 2]>(pos_goals, neg_goals, ctx),
        257..=512 => specialise_and_reduce_as::<[u128; 4]>(pos_goals, neg_goals, ctx),
        513..=1024 => specialise_and_reduce_as::<[u128; 8]>(pos_goals, neg_goals, ctx),
        _ => {
            println!(
                "{most} positive or negative examples are more than the 1024 of either that \
                 can be learned from"
            );
            println!("No Valid Hypothesis Found");
            None
        }
    }
}

/// [`specialise_and_reduce`] with profiles holding sets of `B`: profile the
/// sub hypotheses, keep those within the negative noise bound as the top
/// set, search it for groups, and take the best of the hypotheses those
/// groups stand for.
///
/// `B` must be wide enough for as many examples as there are of either
/// kind.
fn specialise_and_reduce_as<B: ExampleSet>(
    pos_goals: &[usize],
    neg_goals: &[usize],
    ctx: SearchCtx,
) -> Option<Vec<String>> {
    let parallel = ctx.parallel;
    eprintln!("Coverage held in {} bits", B::CAPACITY);

    // The predicates being learned, which are never unfolded.
    let mut targets: Vec<SymbolArity> = pos_goals
        .iter()
        .chain(neg_goals)
        .map(|&goal| ctx.heap.symbol_arity(goal))
        .collect();
    targets.sort_unstable();
    targets.dedup();

    // What each sub hypothesis proves, then those within the negative noise
    // bound, the top set, apart from the over general.
    let profiles: Vec<HProfile<B>> = build_profiles(pos_goals, neg_goals, ctx, "sub hypotheses");
    let (mut top_set, over_general) = specialise(profiles, parallel.neg_noise);
    println!(
        "=== Specialisation ===\n{} of {} hypotheses entail {} of the {} negatives",
        top_set.len(),
        ctx.hypotheses.len(),
        match parallel.neg_noise {
            0 => "none".to_string(),
            neg_noise => format!("at most {neg_noise}"),
        },
        neg_goals.len(),
    );

    // A positive none of those entails cannot be covered within the bound.
    // From here the examples are those that can.
    let mut pos_goals = pos_goals.to_vec();
    let n_pos = pos_goals.len();
    match within_tolerance(&mut top_set, &over_general, &mut pos_goals, neg_goals, ctx) {
        Ok(noisy) if noisy.is_empty() => (),
        Ok(noisy) => {
            // TODO: refine. Every uncovered positive is left as noise when
            // there are few enough of them, whatever it would take to cover one.
            println!(
                "=== Noise ===\nLeaving {} of the {n_pos} positives uncovered as noise (at most {})",
                noisy.len(),
                parallel.pos_noise
            );
            let heap = QueryHeap::new(ctx.heap, None);
            for goal in noisy {
                println!("\t{}", heap.term_string(goal, ctx.symbols));
            }
        }
        Err(report) => {
            report.print();
            report.write_to_file();
            println!("No Valid Hypothesis Found");
            return None;
        }
    }
    drop(over_general);
    let pos_goals = &pos_goals[..];

    // Groups of sub hypotheses covering the positives within the bound,
    // going by what each proves alone.
    println!("=== Top Set Reduction ===");
    let candidates = undominated(&top_set, parallel.sort_by_literals);
    eprintln!("{} of those are not bettered by another", candidates.len());
    let groups = Search {
        profiles: &candidates,
        n_pos: pos_goals.len(),
        neg_noise: parallel.neg_noise,
        per_start: parallel.final_h_count,
        by_literals: parallel.sort_by_literals,
        branching: BRANCHING_FACTOR,
        max_effort: MAX_EFFORT,
    }
    .run();
    eprintln!("{} groups found", groups.len());

    // The hypotheses those groups stand for, proved, and the best of them.
    let pool = best_of_pool(&groups, &candidates, pos_goals, neg_goals, ctx);
    eprintln!(
        "{} distinct hypotheses, {} hold up",
        pool.hypotheses.len(),
        pool.held_up
    );
    if pool.best.is_empty() {
        println!(
            "No hypothesis was found covering every positive while entailing at most {} \
             negative(s)",
            parallel.neg_noise
        );
        println!("No Valid Hypothesis Found");
        return None;
    }

    let mut buffer = Vec::new();
    for (i, profile) in pool.best.iter().enumerate() {
        let hypothesis: OwnedPackedH<'_> = pool.hypotheses.get(profile.h as usize).iter().collect();
        buffer.push(hypothesis_string(
            i,
            &hypothesis,
            &targets,
            ctx.heap,
            ctx.predicate_table,
            ctx.symbols,
        ));

        if !profile.neg_coverage.is_empty() {
            println!(
                "Entails {} of the {} negatives, taken as noise",
                profile.neg_coverage.count(),
                neg_goals.len()
            );
            let heap = QueryHeap::new(ctx.heap, None);
            for neg in profile.neg_coverage.iter() {
                println!("\t{}", heap.term_string(neg_goals[neg], ctx.symbols));
            }
        }
    }
    Some(buffer)
}

/// `hypothesis` as Prolog source, a clause to a line, with the predicates
/// it defines in one clause unfolded apart from `targets`. Printed as well,
/// as the `index`th hypothesis returned.
fn hypothesis_string(
    index: usize,
    hypothesis: &PackedH<'_>,
    targets: &[SymbolArity],
    heap: &ProgramHeap,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
) -> String {
    // Clauses are built to be printed, on a scratch heap.
    let mut scratch = QueryHeap::new(heap, None);
    let clauses = hypothesis.inlined(targets, &mut scratch, predicate_table, symbols);
    let mut buffer = String::new();
    for clause in &clauses {
        buffer += &clause.to_string(&scratch, symbols);
        buffer += "\n";
    }
    println!("\n=== Hypothesis {index} ({} clauses) ===", clauses.len());
    println!("{buffer}");
    buffer
}

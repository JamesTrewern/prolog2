//! Top set construction and reduction, end to end.
//!
//! The stages, in the order [`learn`] runs them:
//!
//! 1. **Compile**: the examples are built onto the program heap.
//! 2. **Generalise**: a [`Generaliser`] searches for the sub hypotheses
//!    that prove a positive example, and sends each as it is found.
//! 3. **Merge** (`merge`): they are collected into one store, and the
//!    predicates they invent unified (`predicate_unification`).
//! 4. **Specialise and reduce**: the sub hypotheses are profiled against
//!    the examples and specialised into the top set, which is searched for
//!    groups covering the positives. The best hypotheses of those groups
//!    are returned.

use std::{
    fmt::Display,
    thread::{self, Scope},
};

use super::{
    coverage::{build_profiles, specialise, ExampleSet, HProfile},
    merge::{merge_messages, HypothesisMsg},
    noise::within_tolerance,
    pool::best_of_pool,
    predicate_unification::{PredDefTable, MAX_PRED_DEFS},
    search::{undominated, Search, BRANCHING_FACTOR, MAX_EFFORT},
};
use crate::term_utils::*;
use crate::{
    app::{AppState, Examples, ParallelConfig, SymbolDB},
    heap::{ProgramHeap, QueryHeap},
    hypothesis::{Hypothesis, OwnedPackedH, PackedH, PackedMetaSubGroups},
    parser::{build_clause, tokenise, TokenStream},
    program::{Program, SymbolArity},
    Error, Result,
};

/// A search for the sub hypotheses that prove the positive examples.
///
/// It is what differs between ways of learning: [`learn`] is the same for
/// each but for the generaliser it is given.
pub(crate) trait Generaliser {
    /// The sub hypotheses, as they are found. It ends once the search is
    /// over.
    type Msgs: Iterator<Item = HypothesisMsg>;
    /// How far the search has got, for the status line: the merge shows it
    /// beside its own counts.
    type Progress: Display;

    /// Start the search for the sub hypotheses proving each of `pos_goals`,
    /// which are compiled onto `heap`.
    ///
    /// Any thread the search needs is spawned on `scope`, now or while it
    /// runs, so the search goes on while the messages are read. A search on
    /// the calling thread alone does its work as they are asked for.
    fn start<'scope, 'env>(
        scope: &'scope Scope<'scope, 'env>,
        pos_goals: &'env [usize],
        state: AppState<'env>,
        heap: &'env ProgramHeap,
    ) -> (Self::Msgs, Self::Progress);
}

/// Learn from `examples` by constructing the top set with the generaliser
/// `G` and reducing it, returning each hypothesis found as Prolog source.
///
/// The examples are compiled onto `prog_heap`, as are the terms of the sub
/// hypotheses found.
///
/// # Errors
///
/// [`Error::Setting`] if `max_clause` is more than [`MAX_PRED_DEFS`], and
/// [`Error::Example`] as [`compile_examples`] gives it.
pub(crate) fn learn<G: Generaliser>(
    examples: Examples,
    state: AppState,
    prog_heap: &mut ProgramHeap,
    parallel: ParallelConfig,
) -> Result<Option<Vec<String>>> {
    // A larger sub hypothesis could invent more predicates than the
    // dependency graph used to order their definitions can hold.
    if state.resolution_config.max_clause > MAX_PRED_DEFS {
        return Err(Error::Setting(format!(
            "max_clause is {}, but top set construction supports at most {MAX_PRED_DEFS}",
            state.resolution_config.max_clause,
        )));
    }
    // Before anything is printed, so a bad example is all that is reported.
    let pos_goals = compile_examples(&examples.pos, prog_heap, state.symbols)?;
    let neg_goals = compile_examples(&examples.neg, prog_heap, state.symbols)?;

    println!("=== Top Set Construction ===");
    println!(
        "Positive examples: {}, Negative examples: {}",
        examples.pos.len(),
        examples.neg.len()
    );

    // The generaliser's threads run in the background while the calling
    // thread merges each hypothesis as it arrives. They are done with the
    // program heap by the end of the scope, when it is next written to.
    let heap: &ProgramHeap = prog_heap;
    let (cells, hypotheses, pdt) = thread::scope(|scope| {
        let (messages, progress) = G::start(scope, &pos_goals, state, heap);
        merge_messages(messages, state.program, state.symbols, heap, &progress)
    });
    eprintln!();

    // In debug mode double check no var cells left
    #[cfg(debug_assertions)]
    for (i, cell) in cells.iter().enumerate() {
        if cell.0 == crate::heap::Tag::Var {
            let lo = i.saturating_sub(5);
            let hi = (i + 5).min(cells.len());
            panic!("{cell:?}@{i}\n{:?}", &cells[lo..hi]);
        }
    }

    prog_heap.extend_from_slice(&cells);
    println!(
        "\n=== Generalisation ===\n{} unique sub hypotheses",
        hypotheses.len(),
    );

    let ctx = SearchCtx::new(prog_heap, state, &hypotheses, &pdt, parallel);

    Ok(specialise_and_reduce(&pos_goals, &neg_goals, ctx))
}

/// The read-only program context every stage after generalisation needs.
///
/// These travel together through profiling, the noise report and the pool,
/// so they are passed as one value rather than re-listed at each hop.
/// `Copy`, so handing it on costs nothing.
#[derive(Clone, Copy)]
pub(super) struct SearchCtx<'a> {
    pub(super) heap: &'a ProgramHeap,
    pub(super) state: AppState<'a>,
    /// The hypotheses, named by index.
    pub(super) hypotheses: &'a PackedMetaSubGroups,
    /// The definitions of the predicates they invent.
    pub(super) pdt: &'a PredDefTable,
    pub(super) parallel: ParallelConfig,
}

impl<'a> SearchCtx<'a> {
    pub(super) fn new(
        heap: &'a ProgramHeap,
        state: AppState<'a>,
        hypotheses: &'a PackedMetaSubGroups,
        pdt: &'a PredDefTable,
        parallel: ParallelConfig,
    ) -> Self {
        Self {
            heap,
            state,
            hypotheses,
            pdt,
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
            let heap = QueryHeap::new(ctx.heap);
            for goal in noisy {
                println!("\t{}", heap.term_string(goal, ctx.state.symbols));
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
    let candidates = undominated(&top_set, parallel.tie_break_by_literals);
    eprintln!("{} of those are not bettered by another", candidates.len());
    let groups = Search {
        profiles: &candidates,
        n_pos: pos_goals.len(),
        neg_noise: parallel.neg_noise,
        // As many per start as hypotheses are wanted in all.
        hypotheses_per_start: parallel.hypothesis_count,
        tie_break_by_literals: parallel.tie_break_by_literals,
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
            ctx.state.program,
            ctx.state.symbols,
        ));

        if !profile.neg_coverage.is_empty() {
            println!(
                "Entails {} of the {} negatives, taken as noise",
                profile.neg_coverage.count(),
                neg_goals.len()
            );
            let heap = QueryHeap::new(ctx.heap);
            for neg in profile.neg_coverage.iter() {
                println!("\t{}", heap.term_string(neg_goals[neg], ctx.state.symbols));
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
    program: &Program,
    symbols: &SymbolDB,
) -> String {
    // Clauses are built to be printed, on a scratch heap.
    let mut scratch = QueryHeap::new(heap);
    let clauses = hypothesis.inlined(targets, &mut scratch, program, symbols);
    let mut buffer = String::new();
    for clause in &clauses {
        buffer += &clause.to_string(&scratch, symbols);
        buffer += "\n";
    }
    println!("\n=== Hypothesis {index} ({} clauses) ===", clauses.len());
    println!("{buffer}");
    buffer
}

/// Compile every example onto the program heap once, so every thread reads
/// the same cells, returning each one's goal address.
///
/// # Errors
///
/// [`Error::Example`] if an example is not a literal, or has a variable in
/// it: only a ground example can be shared, because a variable needs a
/// register per proof.
pub(super) fn compile_examples(
    examples: &[String],
    heap: &mut ProgramHeap,
    symbols: &SymbolDB,
) -> Result<Vec<usize>> {
    examples
        .iter()
        .map(|example| {
            let invalid = |reason: String| Error::Example(format!("{example:?} {reason}"));
            let not_a_literal = |e| invalid(format!("is not a literal: {e}"));

            // An example is the literal alone; the parser wants its `.`.
            let tokens = tokenise(format!("{example}.")).map_err(not_a_literal)?;
            let literals = TokenStream::new(tokens)
                .parse_goals()
                .map_err(not_a_literal)?;
            if literals.len() != 1 {
                return Err(invalid(format!("is {} literals, not one", literals.len())));
            }

            let mut vars = Vec::new();
            literals[0].extract_vars(&mut vars);
            if !vars.is_empty() {
                return Err(invalid(format!(
                    "has the variable(s) {}, but top set construction needs ground examples",
                    vars.join(", ")
                )));
            }

            Ok(build_clause(literals, None, heap, false, symbols)[0])
        })
        .collect()
}

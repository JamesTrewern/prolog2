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

use crate::app::SymbolDB;
use std::{
    fmt::Display,
    thread::{self, Scope},
};

use super::{
    merge::{merge_messages, HypothesisMsg},
    predicate_unification::MAX_PRED_DEFS,
    specialise_and_reduce, SearchCtx,
};
use crate::{
    app::{Examples, ParallelConfig},
    heap::ProgramHeap,
    parser::{build_clause, tokenise, TokenStream},
    program::PredicateTable,
    ResolutionConfig,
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
        predicate_table: &'env PredicateTable,
        symbols: &'env SymbolDB,
        heap: &'env ProgramHeap,
        config: ResolutionConfig,
    ) -> (Self::Msgs, Self::Progress);
}

/// Learn from `examples` by constructing the top set with the generaliser
/// `G` and reducing it, returning each hypothesis found as Prolog source.
///
/// The examples are compiled onto `prog_heap`, as are the terms of the sub
/// hypotheses found.
pub(crate) fn learn<G: Generaliser>(
    examples: Examples,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    prog_heap: &mut ProgramHeap,
    resolution: ResolutionConfig,
    parallel: ParallelConfig,
) -> Option<Vec<String>> {
    assert!(
        resolution.max_clause <= MAX_PRED_DEFS,
        "max_clause is {}, but top set construction supports at most {MAX_PRED_DEFS}: \
         a sub hypothesis of that size could invent more predicates than the dependency \
         graph used to order their definitions can hold",
        resolution.max_clause,
    );
    println!("=== Top Set Construction ===");
    println!(
        "Positive examples: {}, Negative examples: {}",
        examples.pos.len(),
        examples.neg.len()
    );

    // Compiled once onto program heap so all threads can use heap index to same data
    let pos_goals = compile_examples(&examples.pos, prog_heap, symbols);
    let neg_goals = compile_examples(&examples.neg, prog_heap, symbols);

    // The generaliser's threads run in the background while the calling
    // thread merges each hypothesis as it arrives. They are done with the
    // program heap by the end of the scope, when it is next written to.
    let heap: &ProgramHeap = prog_heap;
    let (cells, hypotheses, pdt) = thread::scope(|scope| {
        let (messages, progress) = G::start(
            scope,
            &pos_goals,
            predicate_table,
            symbols,
            heap,
            resolution,
        );
        merge_messages(messages, predicate_table, symbols, heap, &progress)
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

    let ctx = SearchCtx::new(
        prog_heap,
        predicate_table,
        symbols,
        &hypotheses,
        &pdt,
        resolution,
        parallel,
    );

    specialise_and_reduce(&pos_goals, &neg_goals, ctx)
}

/// Compile every example onto the program heap once, returning each one's
/// goal address.
pub(super) fn compile_examples(
    examples: &[String],
    heap: &mut ProgramHeap,
    symbols: &SymbolDB,
) -> Vec<usize> {
    examples
        .iter()
        .map(|example| {
            let literals = match TokenStream::new(
                // An example is the literal alone; the parser wants its `.`.
                tokenise(format!("{example}."))
                    .unwrap_or_else(|e| panic!("Example '{example}': {e}")),
            )
            .parse_goals()
            {
                Ok(literals) => literals,
                Err(e) => panic!("Example '{example}' incorrectly formatted: {e}"),
            };

            let mut vars = Vec::new();
            for literal in &literals {
                literal.extract_vars(&mut vars);
            }
            if !vars.is_empty() {
                todo!(
                    "example '{example}' contains the variable(s) {vars:?}; only ground \
                     examples can be compiled onto the shared program heap, because a \
                     variable needs a register per proof"
                );
            }

            build_clause(literals, None, heap, false, symbols)[0]
        })
        .collect()
}

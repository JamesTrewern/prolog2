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

use crate::app::{AppState, SymbolDB};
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
    if state.config.max_clause > MAX_PRED_DEFS {
        return Err(Error::Setting(format!(
            "max_clause is {}, but top set construction supports at most {MAX_PRED_DEFS}",
            state.config.max_clause,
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
        merge_messages(
            messages,
            state.predicate_table,
            state.symbols,
            heap,
            &progress,
        )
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

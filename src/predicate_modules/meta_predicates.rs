use crate::app::SymbolDB;
use crate::{
    heap::{Heap, QueryHeap},
    hypothesis::ActiveHypothesis,
    predicate_modules::utils::{goal_arg, resolve_to_cell_and_addr},
    program::PredicateTable,
    resolution::Proof,
    ResolutionConfig,
};

use super::{PredReturn, PredicateModule};

/// Negation as failure: succeeds if the inner goal cannot be proven
pub fn not(
    heap: &mut QueryHeap,
    hypothesis: &ActiveHypothesis,
    goal: usize,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    config: ResolutionConfig,
) -> PredReturn {
    //Extract inner negated goal
    let (_, inner_goal) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));

    // The inner proof runs on this *same* shared heap. Negation-as-failure must
    // not have any side effect on the outer proof's heap, so record the current
    // heap length and restore the heap afterwards. On success the inner proof
    // leaves its solution's bindings (including forward bindings to low parent
    // vars) and freshly-allocated cells in place; we undo every recorded binding
    // and truncate the inner allocations away so nothing dangles when the outer
    // proof later truncates the heap.
    let heap_point = heap.heap_point();
    // Borrowed, so the inner proof tests the hypothesis without extending it.
    let mut inner_proof = Proof::with_hypothesis(heap, &[inner_goal], hypothesis);

    if config.debug {
        eprintln!(
            "[NEGATE] {} with {} hypothesis clauses",
            heap.term_string(inner_goal, symbols),
            inner_proof.hypothesis.len()
        );
    }

    // Try to prove the inner goal with the current hypothesis
    // If it succeeds, not/1 fails (the hypothesis entails something it shouldn't)
    // If it fails, not/1 succeeds (the hypothesis correctly doesn't entail this)
    let proved = inner_proof.prove(heap, predicate_table, symbols, config);

    // Restore the shared heap to its pre-call state.
    inner_proof.undo_all(heap);
    heap.truncate(heap_point);

    if proved {
        if config.debug {
            eprintln!(
                "[FAILED_TO_NEGATE] {}",
                heap.term_string(inner_goal, symbols)
            );
        }
        PredReturn::False
    } else {
        if config.debug {
            eprintln!(
                "[NEGATED_THROUGH_FAILURE] {}",
                heap.term_string(inner_goal, symbols)
            );
        }
        PredReturn::True
    }
}

///find_all(+Template,:Goal,-Bag)
pub fn findall(
    _heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    _goal: usize,
    _predicate_table: &PredicateTable,
    _: &SymbolDB,
    _config: ResolutionConfig,
) -> PredReturn {
    todo!()
}

/// Built-in meta-predicates: `not/1` (negation as failure).
pub static META_PREDICATES: PredicateModule = (
    &[
        ("not", 1, not),
        // ("findall", 3, findall),
    ],
    &[include_str!("../../builtins/meta_predicates.pl")],
);

//! [`Proof`]: depth first SLD resolution with backtracking.
//!
//! It owns the stack of `Env`s and the hypothesis. [`Proof::prove`] runs until
//! every goal is resolved, and called again backtracks into the next solution.
//! `App` runs one per query, the parallel generaliser one per positive example,
//! and the top set one per example to profile a hypothesis.

use super::env::Env;
use crate::app::AppState;
use crate::term_utils::*;
use crate::{
    heap::{Heap, QueryHeap},
    hypothesis::{ActiveHypothesis, Hypothesis},
};

/// The proof search engine.
///
/// Maintains a goal stack and iteratively resolves goals against the predicate
/// table and its hypothesis. Call [`Proof::prove`] repeatedly to enumerate
/// solutions via backtracking.
///
/// `H` is the form the hypothesis is held in, which also decides whether
/// the proof learns: an owned [`ActiveHypothesis`] may be extended, while a
/// borrowed `&ActiveHypothesis` is only tested, as `not/1` does. Those are
/// the two forms a predicate function can pass; the trait bounding `H` is
/// internal.
pub(crate) struct Proof<'a, H: Hypothesis = ActiveHypothesis> {
    stack: Vec<Env<'a>>,
    pointer: usize,
    pub(crate) hypothesis: H,
}

impl<'a> Proof<'a> {
    /// A learning proof starting from an empty hypothesis.
    pub(crate) fn new(heap: &QueryHeap, goals: &[usize]) -> Self {
        Self::with_hypothesis(heap, goals, ActiveHypothesis::default())
    }
}

impl<'a, H: Hypothesis> Proof<'a, H> {
    /// A proof over `hypothesis`. Passing an [`ActiveHypothesis`] by value
    /// lets the proof extend it; `&ActiveHypothesis` is tested without
    /// learning, as is the crate's own `&PackedH` (packed `MetaSub`s).
    pub(crate) fn with_hypothesis(heap: &QueryHeap, goals: &[usize], hypothesis: H) -> Self {
        let stack = goals
            .iter()
            .map(|goal| Env::new(*goal, 0, heap.heap_point()))
            .collect();
        Proof {
            stack,
            pointer: 0,
            hypothesis,
        }
    }

    /// `state.program` is borrowed for the proof's whole life: each goal's
    /// `Choices` on the goal stack point into its clause arena.
    pub(crate) fn prove(&mut self, heap: &mut QueryHeap, state: AppState<'a>) -> bool {
        let AppState {
            program,
            symbols,
            resolution_config: config,
        } = state;
        loop {
            // Resume after a solution: backtrack from the top of the stack.
            if self.pointer == self.stack.len() {
                if config.debug {
                    eprintln!(
                        "[RESTART] pointer={} stack_len={} h_clauses={}",
                        self.pointer,
                        self.stack.len(),
                        self.hypothesis.len()
                    );
                    eprintln!("[RESTART_HYPOTHESIS]");
                    eprintln!("{}", self.hypothesis.to_string(heap, program, symbols));
                }

                self.pointer -= 1;
                self.stack[self.pointer].undo_try(
                    &mut self.hypothesis,
                    heap,
                    symbols,
                    config.debug,
                );
            }

            while self.pointer < self.stack.len() {
                if self.stack[self.pointer].got_choices {
                    if config.debug {
                        eprintln!(
                            "[RETRY] {} @{}",
                            heap.term_string(self.stack[self.pointer].goal, symbols),
                            self.stack[self.pointer].goal
                        );
                    }
                } else {
                    self.stack[self.pointer].choices(
                        heap,
                        &mut self.hypothesis,
                        program,
                        config.protect_inv_preds,
                    );
                    if config.debug {
                        eprintln!(
                            "[TRY] {} @{}",
                            heap.term_string(self.stack[self.pointer].goal, symbols),
                            self.stack[self.pointer].goal
                        );
                    }
                }
                match self.stack[self.pointer].try_choices(heap, &mut self.hypothesis, state) {
                    Some(new_goals) => {
                        self.pointer += 1;
                        self.stack.splice(self.pointer..self.pointer, new_goals);
                    }
                    None => {
                        if self.pointer == 0 {
                            if config.debug {
                                eprintln!("[FAILED] First goal exhausted");
                            }
                            return false;
                        }
                        // Reset this goal so it gets fresh choices on a future visit
                        self.stack[self.pointer].reset(heap);
                        self.pointer -= 1;
                        let children = self.stack[self.pointer].undo_try(
                            &mut self.hypothesis,
                            heap,
                            symbols,
                            config.debug,
                        );
                        self.stack
                            .drain((self.pointer + 1)..(self.pointer + 1 + children));
                    }
                }
            }
            // A meta variable standing for a constant must be given one. A
            // proof that leaves one unbound is not a solution: the search goes
            // on as if asked for the next.
            if !self.hypothesis.unbound_meta_constant(heap, program) {
                return true;
            }
            if config.debug {
                eprintln!("[REJECTED] a meta constant was left unbound");
            }
        }
    }

    /// Undo every binding still recorded across the proof's goal stack,
    /// restoring each bound source ref to a self-reference.
    ///
    /// Used by negation-as-failure (`not/1`): the inner proof runs on the
    /// *shared* parent heap, so on success it leaves the solution's bindings
    /// (including forward bindings to low parent vars) in place. The caller
    /// must call this and then truncate the heap back to its pre-call length
    /// so the inner proof leaves no trace on the parent heap.
    pub(crate) fn undo_all(&mut self, heap: &mut QueryHeap) {
        for env in self.stack.iter_mut() {
            heap.unbind(&env.bound_vars);
            env.bound_vars.clear();
        }
    }
}

#[cfg(test)]
#[path = "../../unit_tests/sld/proof.rs"]
mod tests;

//! Generalisation in parallel: every positive example searched on a pool of
//! threads for the sub hypotheses that prove it.
//!
//! [`ParallelGeneraliser`] is the [`Generaliser`] that `App::run_parallel`
//! gives to `top_set::learn`. Each example gets a rayon task running an
//! `sld::Proof` to exhaustion; each hypothesis found is extracted onto a heap
//! of its own and sent down a bounded channel to the merge.

use crate::app::AppState;
use crate::term_utils::*;
use std::{
    collections::HashMap,
    fmt::{self, Display},
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc, Arc,
    },
    thread::Scope,
};

use lazy_static::lazy_static;

use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::{
    heap::{Heap, ProgramHeap, QueryHeap},
    hypothesis::MetaSub,
    program::Program,
    sld::Proof,
    top_set::{Generaliser, HypothesisMsg, PredDef, SmallH},
};

lazy_static! {
    static ref CPU_COUNT: usize = num_cpus::get();
}

/// Most sub hypotheses that can wait for the collector at once.
/// A worker that finds the channel full blocks until the collector catches
/// up, so a search that outruns the merge slows down instead of queueing
/// messages without limit.
const CHANNEL_CAPACITY: usize = 4096;

/// The parallel generaliser: one search per positive
/// example (see [`generalise_thread`]), on a pool of all but one of the
/// CPUs.
pub(crate) struct ParallelGeneraliser;

/// How many of the positive examples have been searched.
pub(crate) struct Searched {
    done: Arc<AtomicUsize>,
    total: usize,
}

impl Display for Searched {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let done = self.done.load(Ordering::Relaxed);
        write!(f, "{done}/{} examples searched", self.total)
    }
}

impl Generaliser for ParallelGeneraliser {
    type Msgs = mpsc::IntoIter<HypothesisMsg>;
    type Progress = Searched;

    fn start<'scope, 'env>(
        scope: &'scope Scope<'scope, 'env>,
        pos_goals: &'env [usize],
        state: AppState<'env>,
        heap: &'env ProgramHeap,
    ) -> (Self::Msgs, Searched) {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(*CPU_COUNT - 1)
            .build()
            .unwrap();

        let (tx, rx) = mpsc::sync_channel(CHANNEL_CAPACITY);
        let searched = Searched {
            done: Arc::new(AtomicUsize::new(0)),
            total: pos_goals.len(),
        };
        let done = Arc::clone(&searched.done);

        // The pool runs from a thread of its own, so this returns with the
        // searches under way.
        scope.spawn(move || {
            pool.scope(|s| {
                for &goal in pos_goals {
                    let tx = tx.clone();
                    let done = Arc::clone(&done);
                    s.spawn(move |_| {
                        generalise_thread(goal, state, heap, &tx);
                        done.fetch_add(1, Ordering::Relaxed);
                    });
                }
            });
            // `tx` itself drops here, after every clone has already been
            // sent and dropped, closing the channel for the collector.
        });

        (rx.into_iter(), searched)
    }
}

/// Search for hypotheses explaining one positive example, streaming each one
/// found (across backtracking) through `tx` as it is extracted.
///
/// Each hypothesis is extracted onto its own detached heap, so a message is
/// self-contained.
///
/// Hypotheses are not deduplicated here; the collector does that once it
/// has grounded their invented predicates.
///
/// A send fails only once the collector has hung up, and then nothing is
/// left to search for.
fn generalise_thread(
    goal: usize,
    state: AppState,
    prog_heap: &ProgramHeap,
    tx: &mpsc::SyncSender<HypothesisMsg>,
) {
    let mut query_heap = QueryHeap::new(prog_heap);

    let mut proof = Proof::new(&query_heap, &[goal]);

    while proof.prove(&mut query_heap, state) {
        let mut dst = QueryHeap::detached();
        let (hypothesis, defs) = extract_hypothesis(&proof, &query_heap, &mut dst, state.program);
        if tx
            .send((hypothesis, defs, (dst.cells, dst.var_regs)))
            .is_err()
        {
            return;
        }
    }
}

/// Extract a succeeded proof's hypothesis into `dst` as `MetaSub`s, split
/// into the predicate definitions it invents and the hypothesis that depends
/// on them.
///
/// Only the substitutions are cloned; the clauses themselves are never read.
///
/// `var_map` is fresh per call, since backtracking reuses proof-heap var ids
/// across solutions, but shared across the hypothesis's clauses so a
/// predicate variable named by several lands on one `dst` variable.
fn extract_hypothesis(
    proof: &Proof,
    proof_heap: &QueryHeap,
    dst: &mut QueryHeap,
    program: &Program,
) -> (SmallH, Vec<PredDef>) {
    let mut var_map = HashMap::new();

    let mut meta_subs: Vec<MetaSub> = proof
        .hypothesis
        .meta_subs
        .iter()
        .map(|meta_sub| clone_meta_sub(dst, proof_heap, meta_sub, &mut var_map))
        .collect();

    let pred_defs = PredDef::extract_pred_defs_from_h(&mut meta_subs, program, dst);
    // Collected, not `into()`: converting a `Vec` keeps its heap buffer.
    (meta_subs.into_iter().collect(), pred_defs)
}

/// Translate one clause's compacted meta-variable substitution from
/// `proof_heap`'s address space into `dst`'s. `var_map` is shared across the
/// hypothesis's clauses, so a predicate variable named by several lands on
/// one destination variable.
fn clone_meta_sub(
    dst: &mut QueryHeap,
    proof_heap: &QueryHeap,
    meta_sub: &MetaSub,
    var_map: &mut HashMap<usize, usize>,
) -> MetaSub {
    let bindings = meta_sub
        .bindings
        .iter()
        .map(|&var_reg| clone_var_reg(dst, proof_heap, var_reg, var_map))
        .collect();
    MetaSub {
        clause_idx: meta_sub.clause_idx,
        bindings,
    }
}

/// Translate a single meta-sub binding from `proof_heap`'s address space into
/// `dst`'s.
///
/// A binding naming a heap address has its term cloned. One naming a
/// variable is dereferenced against `proof_heap` first: if it has been
/// bound since, the term is cloned, and otherwise the variable is mapped
/// through `var_map`.
fn clone_var_reg(
    dst: &mut QueryHeap,
    proof_heap: &QueryHeap,
    var_reg: VarReg,
    var_map: &mut HashMap<usize, usize>,
) -> VarReg {
    let binding = var_reg
        .binding()
        .expect("MetaSub bindings are always populated from bound arg registers");
    let resolved = match binding {
        VarId(var_id) => proof_heap.var_deref(var_id),
        bound @ Addr(_) => bound,
    };
    match resolved {
        Addr(addr) => {
            let new_addr = dst.heap_len();
            dst.clone_term_from_other(proof_heap, addr, var_map);
            VarReg::from_addr(new_addr)
        }
        VarId(var_id) => {
            let new_var_id = *var_map
                .entry(var_id)
                .or_insert_with(|| dst.new_var(VarReg::UNBOUND));
            VarReg::from_var(new_var_id)
        }
    }
}

#[cfg(test)]
#[path = "../unit_tests/parallel_generalise.rs"]
mod tests;

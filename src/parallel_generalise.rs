//! Generalisation in parallel: every positive example searched on a pool
//! of threads for the sub hypotheses that prove it.
//!
//! [`ParallelGeneraliser`] is the [`Generaliser`] it is done by.

use crate::app::SymbolDB;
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
    program::PredicateTable,
    resolution::Proof,
    top_set::{Generaliser, HypothesisMsg, PredDef, SmallH},
    ResolutionConfig,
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
        predicate_table: &'env PredicateTable,
        symbols: &'env SymbolDB,
        heap: &'env ProgramHeap,
        config: ResolutionConfig,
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
                        generalise_thread(goal, predicate_table, symbols, heap, config, &tx);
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
/// No deduplication happens here: invented predicates are still unbound
/// variables, so hypotheses differing only in how one is *defined* look
/// identical until the collector grounds them.
///
/// A send fails only if the collector has hung up, which it never does
/// while producers hold senders, so the result is ignored.
fn generalise_thread(
    goal: usize,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    prog_heap: &ProgramHeap,
    config: ResolutionConfig,
    tx: &mpsc::SyncSender<HypothesisMsg>,
) {
    let mut query_heap = QueryHeap::new(prog_heap, None);

    let mut proof = Proof::new(&query_heap, &[goal]);

    while proof.prove(&mut query_heap, predicate_table, symbols, config) {
        let mut dst = QueryHeap::detached();
        let (hypothesis, defs) = extract_hypothesis(&proof, &query_heap, &mut dst, predicate_table);
        let _ = tx.send((hypothesis, defs, (dst.cells, dst.var_regs)));
    }
}

/// Extract a succeeded proof's hypothesis into `dst` as `MetaSub`s, split
/// into the predicate definitions it invents and the hypothesis that depends
/// on them.
///
/// Only the substitutions are cloned; the clauses themselves are never read.
///
/// `ref_map` is fresh per call, since backtracking reuses proof-heap var ids
/// across solutions, but shared across the hypothesis's clauses so a
/// predicate variable named by several lands on one `dst` variable.
fn extract_hypothesis(
    proof: &Proof,
    proof_heap: &QueryHeap,
    dst: &mut QueryHeap,
    predicate_table: &PredicateTable,
) -> (SmallH, Vec<PredDef>) {
    let mut ref_map = HashMap::new();

    let mut meta_subs: Vec<MetaSub> = proof
        .hypothesis
        .meta_subs
        .iter()
        .map(|meta_sub| clone_meta_sub(dst, proof_heap, meta_sub, &mut ref_map))
        .collect();

    let pred_defs = PredDef::extract_pred_defs_from_h(&mut meta_subs, predicate_table, dst);
    // Collected, not `into()`: converting a `Vec` keeps its heap buffer.
    (meta_subs.into_iter().collect(), pred_defs)
}

/// Translate one clause's compacted meta-variable substitution from
/// `proof_heap`'s address space into `dst`'s, sharing `ref_map` with the
/// clause-literal cloning so a predicate variable named in both a clause head
/// and its `MetaSub` lands on the same destination variable.
fn clone_meta_sub(
    dst: &mut QueryHeap,
    proof_heap: &QueryHeap,
    meta_sub: &MetaSub,
    ref_map: &mut HashMap<usize, usize>,
) -> MetaSub {
    let bindings = meta_sub
        .bindings
        .iter()
        .map(|&var_reg| clone_var_reg(dst, proof_heap, var_reg, ref_map))
        .collect();
    MetaSub {
        clause_idx: meta_sub.clause_idx,
        bindings,
    }
}

/// Translate a single meta-sub binding from `proof_heap`'s address space into
/// `dst`'s.
///
/// A binding naming a heap address has its term cloned directly. One naming a
/// variable is dereferenced against `proof_heap` first -- a variable bound
/// since the `MetaSub` was recorded now resolves to an address, which must be
/// cloned rather than left as a stale variable reference -- and only mapped
/// through `ref_map` if it is still unbound.
fn clone_var_reg(
    dst: &mut QueryHeap,
    proof_heap: &QueryHeap,
    var_reg: VarReg,
    ref_map: &mut HashMap<usize, usize>,
) -> VarReg {
    let binding = var_reg
        .get_bind()
        .expect("MetaSub bindings are always populated from bound arg registers");
    let resolved = match binding {
        VarId(var_id) => proof_heap.var_deref(var_id),
        bound @ Addr(_) => bound,
    };
    match resolved {
        Addr(addr) => {
            let new_addr = dst.heap_len();
            dst.clone_term_from_other(proof_heap, addr, ref_map);
            VarReg::from_addr(new_addr)
        }
        VarId(var_id) => {
            let new_var_id = *ref_map
                .entry(var_id)
                .or_insert_with(|| dst.new_var(VarReg::UNBOUND));
            VarReg::from_var(new_var_id)
        }
    }
}

#[cfg(test)]
#[path = "../unit_tests/parallel_generalise.rs"]
mod tests;

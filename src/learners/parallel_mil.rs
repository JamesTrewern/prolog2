use std::{
    collections::HashMap,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Write},
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc, Arc,
    },
    thread,
};

use crate::{
    app::{Examples, ParallelConfig},
    heap::{
        Cell, Heap, ProgramHeap, QueryHeap,
        Tag::{Con, ELis, Flt, Int, Stri, Var},
        TermWalk,
        VarBind::{Addr, VarId},
        VarReg, Walk,
    },
    hypothesis::{MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSubGroups},
    hypothesis_combination::{
        combine,
        predicate_unification::{least_reordering, PredDef, PredDefTable, MAX_PRED_DEFS},
        SearchCtx,
    },
    program::PredicateTable,
    resolution::Proof,
    ResolutionConfig,
};

use super::compile_examples;

use hashbrown::HashTable;
use lazy_static::lazy_static;
use smallvec::SmallVec;

lazy_static! {
    static ref CPU_COUNT: usize = num_cpus::get();
}

type SmallH = SmallVec<[MetaSub; 1]>;

/// Learn from `examples` by parallel Top Program Construction, returning
/// each program found as Prolog source.
///
/// The examples are compiled onto `prog_heap`, as are the terms of the sub
/// hypotheses found.
pub(crate) fn parallel(
    examples: Examples,
    predicate_table: &PredicateTable,
    prog_heap: &mut ProgramHeap,
    resolution: ResolutionConfig,
    parallel: ParallelConfig,
) -> Option<Vec<String>> {
    assert!(
        resolution.max_clause <= MAX_PRED_DEFS,
        "max_clause is {}, but top program construction supports at most {MAX_PRED_DEFS}: \
         a sub hypothesis of that size could invent more predicates than the dependency \
         graph used to order their definitions can hold",
        resolution.max_clause,
    );
    println!("=== Top Program Construction ===");
    println!(
        "Positive examples: {}, Negative examples: {}",
        examples.pos.len(),
        examples.neg.len()
    );

    // Compiled once onto program heap so all threads can use heap index to same data
    let pos_goals = compile_examples(&examples.pos, prog_heap);
    let neg_goals = compile_examples(&examples.neg, prog_heap);

    let (cells, hypotheses, pdt) = generalise(&pos_goals, predicate_table, prog_heap, resolution);

    // In debug mode double check no var cells left
    #[cfg(debug_assertions)]
    for (i, cell) in cells.iter().enumerate() {
        if cell.0 == Var {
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
        &hypotheses,
        &pdt,
        resolution,
        parallel,
    );

    combine(&pos_goals, &neg_goals, ctx)
}

/// One sub hypothesis as sent from a worker: the hypothesis as `MetaSub`s,
/// the predicate definitions it depends on, and the `(cells, var_regs)` of
/// the detached heap their terms live on.
type HypothesisMsg = (SmallH, Vec<PredDef>, (Vec<Cell>, Vec<VarReg>));

/// Most sub hypotheses that can wait for the collector at once.
/// A worker that finds the channel full blocks until the collector catches
/// up, so a search that outruns the merge slows down instead of queueing
/// messages without limit.
const CHANNEL_CAPACITY: usize = 4096;

/// Generalise from every positive example in parallel,
/// returning each hypothesis found by a proof to a collector
/// in the main thread.
///
/// One worker per positive example (see [`generalise_thread`]). Each
/// hypothesis is folded into the shared predicate definition table by
/// [`merge_thread_results`] as it arrives.
fn generalise(
    pos_goals: &[usize],
    predicate_table: &PredicateTable,
    heap: &ProgramHeap,
    config: ResolutionConfig,
) -> (Vec<Cell>, PackedMetaSubGroups, PredDefTable) {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(*CPU_COUNT - 1)
        .build()
        .unwrap();

    let (tx, rx) = mpsc::sync_channel(CHANNEL_CAPACITY);
    let total = pos_goals.len();
    let completed = Arc::new(AtomicUsize::new(0));
    // The merge loop reports on the producers as well as itself, so it needs
    // its own handle on the counter: one writer to the status line, since
    // both sides would otherwise be overwriting the same `\r`-terminated row.
    let searched = Arc::clone(&completed);

    // Producer threads run in the background on a scoped thread while the
    // calling thread merges each hypothesis as it arrives over `rx`.
    let result = thread::scope(|scope| {
        scope.spawn(move || {
            pool.scope(|s| {
                for &goal in pos_goals {
                    let tx = tx.clone();
                    let completed = Arc::clone(&completed);
                    s.spawn(move |_| {
                        generalise_thread(goal, predicate_table, heap, config, &tx);
                        completed.fetch_add(1, Ordering::Relaxed);
                    });
                }
            });
            // `tx` itself drops here, after every clone has already been
            // sent and dropped, closing the channel for `merge_thread_results`.
        });

        merge_thread_results(rx, predicate_table, heap, total, &searched)
    });
    eprintln!();

    result
}

/// Fold every streamed [`HypothesisMsg`] into the collector heap, predicate
/// definition table, and deduplicated list of hypotheses.
///
/// `heap` is the program heap the returned `cells` will be appended to, so
/// every returned address is already valid in `heap ++ cells`.
///
/// For each message:
///   - the terms its substitutions name are interned into the collector heap
///     (see [`TermIndex`]), so the message's own cells are never appended;
///   - its `pred_defs` go through `PredDefTable::insert`, grounding their
///     predicate variables;
///   - a `Ref` cell still unbound after that is a bug -- panic;
///   - the hypothesis's references to those predicates are rewritten from
///     variables to the grounded addresses, since `acc_heap.var_regs` is a
///     scratch window reset after every message;
///   - the hypothesis is dropped if an equal one was already collected.
///
/// Hypotheses are compared order-independently, by hash confirmed with an
/// exact check, and with each clause's body in one fixed order of those its
/// meta clause's symmetries allow.
fn merge_thread_results(
    thread_results: impl IntoIterator<Item = HypothesisMsg>,
    predicate_table: &PredicateTable,
    heap: &ProgramHeap,
    total: usize,
    searched: &AtomicUsize,
) -> (Vec<Cell>, PackedMetaSubGroups, PredDefTable) {
    let mut acc_heap = QueryHeap::new(heap, None);
    let mut terms = TermIndex::default();
    // Rebuilt from each message's `(cells, var_regs)` so its terms can be read.
    let mut msg_heap = QueryHeap::detached(heap);
    let mut pdt = PredDefTable::default();
    let mut hypotheses = PackedMetaSubGroups::default();
    // Hypothesis content hash -> indices into `hypotheses`.
    let mut seen: HashTable<u32> = HashTable::new();

    for (merged, (mut hypothesis, pred_defs, (cells, var_regs))) in
        thread_results.into_iter().enumerate()
    {
        let offset = acc_heap.heap_len();
        if var_regs.len() > acc_heap.var_regs.len() {
            acc_heap.var_regs.resize(var_regs.len(), VarReg::UNBOUND);
        }

        let var_count = var_regs.len();
        msg_heap.cells = cells;
        msg_heap.var_regs = var_regs;
        terms.start_message();

        // Before the scan below, which grounds any variables these terms hold.
        for meta_sub in &mut hypothesis {
            terms.intern_subs(meta_sub, &msg_heap, &mut acc_heap);
        }
        // Insert Predicate Defintions to the table.
        // Either uinfies with existing or creates new grounded defintion
        for mut pred_def in pred_defs {
            for meta_sub in &mut pred_def.meta_subs {
                terms.intern_subs(meta_sub, &msg_heap, &mut acc_heap);
            }
            pdt.insert(pred_def, predicate_table, &mut acc_heap);
        }

        //Inline variable bindings from pred def unification
        for addr in offset..acc_heap.heap_len() {
            if acc_heap[addr].0 == Var {
                let resolved = acc_heap.get_deref_cell(addr);
                if resolved.0 == Var {
                    panic!("Not all variable predicates given constant terms");
                }
                acc_heap[addr] = resolved;
            }
        }

        // A sub still bound to a variable names a predicate grounded above.
        for meta_sub in &mut hypothesis {
            for sub in &mut meta_sub.subs {
                if let Some(VarId(var_id)) = sub.get_bind() {
                    match acc_heap.var_deref(var_id) {
                        bound @ Addr(_) => *sub = bound.into(),
                        VarId(_) => panic!("Not all variable predicates given constant terms"),
                    }
                }
            }
        }

        for var_reg in &mut acc_heap.var_regs[..var_count] {
            *var_reg = VarReg::UNBOUND;
        }

        // A clause and its body reordered by a symmetry of its meta clause
        // are one clause: keep the least reordering of each.
        for meta_sub in &mut hypothesis {
            least_reordering(
                &mut meta_sub.subs,
                |sub| sub.0,
                predicate_table,
                meta_sub.clause_idx,
            );
        }

        // Sort so that clause order does not affect equality. Interned
        // terms have one address each, so addresses stand in for content.
        hypothesis.sort_unstable_by(|a, b| {
            a.clause_idx.cmp(&b.clause_idx).then_with(|| {
                a.subs
                    .iter()
                    .map(|sub| sub.0)
                    .cmp(b.subs.iter().map(|sub| sub.0))
            })
        });
        let hash = hypothesis_hash(hypothesis.iter());
        let duplicate = seen
            .find(hash, |&i| {
                same_hypothesis(hypotheses.get(i as usize), &hypothesis)
            })
            .is_some();
        if !duplicate {
            let index = u32::try_from(hypotheses.len()).expect("more than u32::MAX hypotheses");
            hypotheses.push(&hypothesis);
            // Only indices are kept, so a growing table rehashes each
            // hypothesis from the store.
            seen.insert_unique(hash, index, |&i| {
                hypothesis_hash(hypotheses.get(i as usize).iter())
            });
        }

        // One message per hypothesis is too many for the status line, so
        // repaint it only every so often; the caller prints the final state.
        if merged % 128 == 0 {
            eprint!(
                "\rGeneralise: {}/{total} examples searched, {} hypotheses merged \
                 ({} unique), {} predicate definitions  ",
                searched.load(Ordering::Relaxed),
                merged + 1,
                hypotheses.len(),
                pdt.len()
            );
            let _ = io::stderr().flush();
        }
    }

    (acc_heap.cells, hypotheses, pdt)
}

/// Index of the ground terms on the collector heap, so each distinct term a
/// worker sends is stored there once.
///
/// Keyed by content hash and confirmed with `term_equal`. Constants coined
/// for invented predicates are not indexed: workers only ever name those
/// through variables, so no incoming term can equal one.
#[derive(Default)]
struct TermIndex {
    /// `term_hash` -> collector addresses of the terms with that hash.
    buckets: HashMap<u64, SmallVec<[usize; 1]>>,
    /// Message address -> collector address, for the current message.
    memo: SmallVec<[(usize, usize); 8]>,
    /// Message variable ids mapped to themselves; see [`Self::intern`].
    var_map: HashMap<usize, usize>,
}

impl TermIndex {
    fn start_message(&mut self) {
        self.memo.clear();
        self.var_map.clear();
    }

    /// Rewrite each address in `meta_sub` from `msg_heap` to the collector
    /// address of an equal term. Variables are left alone.
    fn intern_subs(
        &mut self,
        meta_sub: &mut MetaSub,
        msg_heap: &QueryHeap,
        acc_heap: &mut QueryHeap,
    ) {
        for sub in &mut meta_sub.subs {
            if let Some(Addr(addr)) = sub.get_bind() {
                *sub = VarReg::from_addr(self.intern(addr, msg_heap, acc_heap));
            }
        }
    }

    /// Collector address of a term equal to the one at `addr` on `msg_heap`,
    /// copying it across only if there is none yet.
    fn intern(&mut self, addr: usize, msg_heap: &QueryHeap, acc_heap: &mut QueryHeap) -> usize {
        if let Some(&(_, interned)) = self.memo.iter().find(|(from, _)| *from == addr) {
            return interned;
        }

        let start = acc_heap.heap_len();
        let interned = if term_has_var(addr, msg_heap) {
            // Not ground until its predicate variables are, so it cannot be
            // shared: copy it, keeping the message's variable ids, which the
            // collector's scratch window uses as they are.
            if self.var_map.is_empty() {
                self.var_map
                    .extend((0..msg_heap.var_regs.len()).map(|id| (id, id)));
            }
            acc_heap.clone_term_from_other(msg_heap, addr, &mut self.var_map);
            start
        } else {
            let mut hasher = DefaultHasher::new();
            msg_heap.term_hash(addr, &mut hasher);
            let bucket = self.buckets.entry(hasher.finish()).or_default();

            // Copied first so the comparison is within one heap; a ground
            // term has no variables for the map to translate.
            acc_heap.clone_term_from_other(msg_heap, addr, &mut self.var_map);
            match bucket
                .iter()
                .find(|&&existing| acc_heap.term_equal(existing, start))
            {
                Some(&existing) => {
                    let copied = acc_heap.heap_len() - start;
                    acc_heap.cells.truncate(acc_heap.cells.len() - copied);
                    existing
                }
                None => {
                    bucket.push(start);
                    self.index_sub_terms(start, acc_heap);
                    start
                }
            }
        };

        self.memo.push((addr, interned));
        interned
    }

    /// Index the single-cell terms inside the term just copied to `start`, so
    /// a later message naming one of them alone can reuse its cell.
    fn index_sub_terms(&mut self, start: usize, acc_heap: &QueryHeap) {
        for addr in start + 1..acc_heap.heap_len() {
            if !matches!(acc_heap[addr].0, Con | Int | Flt | Stri | ELis) {
                continue;
            }
            let mut hasher = DefaultHasher::new();
            acc_heap.term_hash(addr, &mut hasher);
            let bucket = self.buckets.entry(hasher.finish()).or_default();
            if !bucket
                .iter()
                .any(|&existing| acc_heap.term_equal(existing, addr))
            {
                bucket.push(addr);
            }
        }
    }
}

/// Whether the term at `addr` contains an unbound variable.
fn term_has_var(addr: usize, heap: &QueryHeap) -> bool {
    let mut walk = TermWalk::new(addr);
    while let Some((tag, _)) = walk.next_cell(heap) {
        if tag == Var {
            return true;
        }
    }
    false
}

/// Content hash of a sorted, grounded hypothesis; the same for the stored
/// form and the incoming one.
fn hypothesis_hash<'a, T: MetaSubTrait + ?Sized + 'a>(clauses: impl Iterator<Item = &'a T>) -> u64 {
    let mut hasher = DefaultHasher::new();
    for meta_sub in clauses {
        meta_sub.clause_idx().hash(&mut hasher);
        for sub in meta_sub.subs() {
            sub.0.hash(&mut hasher);
        }
        // Separator between clauses.
        usize::MAX.hash(&mut hasher);
    }
    hasher.finish()
}

/// Whether two sorted, grounded hypotheses hold the same clauses, comparing
/// interned terms by address.
fn same_hypothesis(stored: MetaSubGroup, new: &[MetaSub]) -> bool {
    stored.len() == new.len()
        && stored
            .iter()
            .zip(new)
            .all(|(x, y)| x.clause_idx() == y.clause_idx && x.subs().eq(y.subs.iter().copied()))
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
    prog_heap: &ProgramHeap,
    config: ResolutionConfig,
    tx: &mpsc::SyncSender<HypothesisMsg>,
) {
    let mut query_heap = QueryHeap::new(prog_heap, None);

    let mut proof = Proof::new(&query_heap, &[goal]);

    while proof.prove(&mut query_heap, predicate_table, config) {
        let mut dst = QueryHeap::detached(prog_heap);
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
    let subs = meta_sub
        .subs
        .iter()
        .map(|&var_reg| clone_var_reg(dst, proof_heap, var_reg, ref_map))
        .collect();
    MetaSub {
        clause_idx: meta_sub.clause_idx,
        subs,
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
        .expect("MetaSub subs are always populated from bound arg registers");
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
#[path = "../../unit_tests/learners/parallel_mil.rs"]
mod tests;

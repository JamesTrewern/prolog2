//! Merging the sub hypotheses a generaliser sends into one store.
//!
//! Each arrives as a [`HypothesisMsg`] on a heap of its own.
//! [`merge_messages`] interns their terms onto one collector heap, unifies
//! the predicates they invent into a [`PredDefTable`], and keeps one of
//! each distinct sub hypothesis.

use crate::app::SymbolDB;
use crate::term_utils::*;
use std::{
    collections::HashMap,
    fmt::Display,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Write},
};

use hashbrown::HashTable;
use smallvec::SmallVec;

use super::predicate_unification::{least_reordering, PredDef, PredDefTable};
use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::{
    heap::{
        Cell, Heap, ProgramHeap, QueryHeap,
        Tag::{Con, ELis, Flt, Int, Stri, Var},
    },
    hypothesis::{MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSubGroups},
    program::PredicateTable,
};

/// The clauses of one sub hypothesis, less those of the predicates it
/// invents.
pub(crate) type SmallH = SmallVec<[MetaSub; 1]>;

/// One sub hypothesis as a generaliser sends it: the hypothesis as
/// `MetaSub`s, the predicate definitions it depends on, and the
/// `(cells, var_regs)` of the detached heap their terms live on.
pub(crate) type HypothesisMsg = (SmallH, Vec<PredDef>, (Vec<Cell>, Vec<VarReg>));

/// Fold every [`HypothesisMsg`] into the collector heap, predicate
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
pub(super) fn merge_messages(
    messages: impl IntoIterator<Item = HypothesisMsg>,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
    heap: &ProgramHeap,
    progress: &impl Display,
) -> (Vec<Cell>, PackedMetaSubGroups, PredDefTable) {
    let mut acc_heap = QueryHeap::new(heap, None);
    let mut terms = TermIndex::default();
    // Rebuilt from each message's `(cells, var_regs)` so its terms can be read.
    let mut msg_heap = QueryHeap::detached();
    let mut pdt = PredDefTable::default();
    let mut hypotheses = PackedMetaSubGroups::default();
    // Hypothesis content hash -> indices into `hypotheses`.
    let mut seen: HashTable<u32> = HashTable::new();

    for (merged, (mut hypothesis, pred_defs, (cells, var_regs))) in messages.into_iter().enumerate()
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
            terms.intern_sub(meta_sub, &msg_heap, &mut acc_heap);
        }
        // Insert Predicate Defintions to the table.
        // Either uinfies with existing or creates new grounded defintion
        for mut pred_def in pred_defs {
            for meta_sub in &mut pred_def.meta_subs {
                terms.intern_sub(meta_sub, &msg_heap, &mut acc_heap);
            }
            pdt.insert(pred_def, predicate_table, symbols, &mut acc_heap);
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

        // A binding to a variable names a predicate grounded above.
        for meta_sub in &mut hypothesis {
            for binding in &mut meta_sub.bindings {
                if let Some(VarId(var_id)) = binding.get_bind() {
                    match acc_heap.var_deref(var_id) {
                        bound @ Addr(_) => *binding = bound.into(),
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
                &mut meta_sub.bindings,
                |binding| binding.0,
                predicate_table,
                meta_sub.clause_idx,
            );
        }

        // Sort so that clause order does not affect equality. Interned
        // terms have one address each, so addresses stand in for content.
        hypothesis.sort_unstable_by(|a, b| {
            a.clause_idx.cmp(&b.clause_idx).then_with(|| {
                a.bindings
                    .iter()
                    .map(|binding| binding.0)
                    .cmp(b.bindings.iter().map(|binding| binding.0))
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
                "\rGeneralise: {progress}, {} hypotheses merged \
                 ({} unique), {} predicate definitions  ",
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
    fn intern_sub(
        &mut self,
        meta_sub: &mut MetaSub,
        msg_heap: &QueryHeap,
        acc_heap: &mut QueryHeap,
    ) {
        for binding in &mut meta_sub.bindings {
            if let Some(Addr(addr)) = binding.get_bind() {
                *binding = VarReg::from_addr(self.intern(addr, msg_heap, acc_heap));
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
        for binding in meta_sub.bindings() {
            binding.0.hash(&mut hasher);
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
        && stored.iter().zip(new).all(|(x, y)| {
            x.clause_idx() == y.clause_idx && x.bindings().eq(y.bindings.iter().copied())
        })
}

#[cfg(test)]
#[path = "../../unit_tests/top_set/merge.rs"]
mod tests;

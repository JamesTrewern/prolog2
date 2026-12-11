//! [`ActiveHypothesis`]: the hypothesis a proof owns and adds clauses to.

use crate::app::SymbolDB;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use super::{Hypothesis, MetaSub, MetaSubTrait};
use crate::bindings::{ArgRegs, VarBind::*, VarReg};
use crate::{
    heap::{Heap, QueryHeap},
    program::{BitFlag64, Clause, PredicateTable},
    utils::BitFlag,
    HYPOTHESIS_DEFAULT_SIZE,
};
use smallvec::SmallVec;

static PRED_N: AtomicUsize = AtomicUsize::new(0);

/// A collection of learned clauses produced during proof search.
///
/// During MIL resolution, when a second-order clause matches a goal,
/// a new first-order clause is invented and added to the hypothesis.
///
/// A clause is held as a `MetaSub` -- the meta clause it instantiates and
/// the bindings of that clause's meta variables -- and never built.
#[derive(Clone, Default)]
pub struct ActiveHypothesis {
    pub meta_subs: SmallVec<[MetaSub; HYPOTHESIS_DEFAULT_SIZE]>,
    /// Parallel to `meta_subs`: which of each one's bindings may not take
    /// the same value, a bit per binding.
    pub constraints: SmallVec<[BitFlag64; HYPOTHESIS_DEFAULT_SIZE]>,
    /// Var ids of predicate variables that name an invented predicate.
    ///
    /// A predicate variable enters this set the first time it becomes the head
    /// of a hypothesis clause. Membership changes how goals on that variable
    /// are resolved: `Env::get_choices` offers such a goal only meta clauses
    /// and existing hypothesis clauses, never background facts, which is what
    /// forces the search to *define* the predicate rather than alias it to a
    /// background relation.
    ///
    /// Held as a list rather than a set because entries are removed on
    /// backtracking; the [`Env`] that added an id records it so that undoing
    /// removes the right one.
    invented_preds: SmallVec<[usize; HYPOTHESIS_DEFAULT_SIZE - 1]>,
}

impl ActiveHypothesis {
    /// Is this predicate variable the head of an invented predicate?
    ///
    /// Compared modulo dereference: unification of two predicate variables
    /// aliases one to the other, so the id recorded at invention time and the
    /// id a later goal presents may differ while naming the same predicate.
    /// Comparing raw ids would let an aliased goal escape the gate in
    /// `Env::get_choices` and pick up the background facts.
    pub fn is_invented_pred(&self, heap: &impl Heap, var_id: usize) -> bool {
        self.invented_preds
            .iter()
            .any(|&v| matches!(heap.var_deref(v), VarId(rep) if rep == var_id))
    }

    /// Record `var_id` as an invented predicate.
    ///
    /// Returns `false` if it already names one, in which case the caller has
    /// resolved against an existing invented predicate rather than creating a
    /// new one and must not record anything to undo.
    pub fn add_invented_pred(&mut self, heap: &impl Heap, var_id: usize) -> bool {
        if self.is_invented_pred(heap, var_id) {
            return false;
        }
        self.invented_preds.push(var_id);
        true
    }

    /// Undo a previous [`Self::add_invented_pred`].
    pub fn remove_invented_pred(&mut self, var_id: usize) {
        debug_assert_eq!(
            self.invented_preds.last(),
            Some(&var_id),
            "invented predicates must be removed in reverse order of addition"
        );
        if let Some(i) = self.invented_preds.iter().rposition(|&v| v == var_id) {
            self.invented_preds.remove(i);
        }
    }

    pub fn len(&self) -> usize {
        self.meta_subs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.meta_subs.len() == 0
    }

    /// Record the clause the registers `arg_regs` make of the meta clause
    /// `template`, which sits at `clause_idx` in the predicate table.
    pub fn push_clause(&mut self, template: &Clause, clause_idx: usize, arg_regs: &ArgRegs) {
        let meta_data = template
            .meta_data
            .as_ref()
            .expect("a hypothesis clause instantiates a meta clause");
        let threshold = meta_data.meta_var_threshold;
        self.constraints.push(meta_data.constrained_meta_vars);
        self.meta_subs.push(MetaSub::from_arg_regs(
            arg_regs,
            clause_idx,
            threshold,
            template.max_arg,
        ));
    }

    /// Whether the constrained bindings of every clause still hold
    /// different values.
    pub fn constraints_hold(&self, heap: &QueryHeap) -> bool {
        self.meta_subs
            .iter()
            .zip(&self.constraints)
            .all(|(meta_sub, &constrained)| heap.check_constraints(&meta_sub.bindings, constrained))
    }

    pub fn pop_clause(&mut self) {
        self.constraints.pop();
        self.meta_subs.pop();
    }

    /// The clauses as text, one per line. Each is built onto `heap` to be
    /// printed, and the heap is then put back as it was.
    pub fn to_string(
        &self,
        heap: &mut impl Heap,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
    ) -> String {
        Hypothesis::to_string(self, heap, predicate_table, symbols)
    }

    /// As [`Self::to_string`], one string per clause.
    pub fn clause_strings(
        &self,
        heap: &mut impl Heap,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
    ) -> Vec<String> {
        Hypothesis::clause_strings(self, heap, predicate_table, symbols)
    }

    pub fn next_pred_id() -> usize {
        PRED_N.fetch_add(1, Relaxed)
    }

    pub fn invented_pred_count(&self) -> usize {
        self.invented_preds.len()
    }
}

/// What predicate functions are handed by a proof whose hypothesis is not a
/// [`ActiveHypothesis`].
pub(super) static EMPTY: ActiveHypothesis = ActiveHypothesis {
    meta_subs: SmallVec::new_const(),
    constraints: SmallVec::new_const(),
    invented_preds: SmallVec::new_const(),
};

impl Hypothesis for ActiveHypothesis {
    const LEARNS: bool = true;

    fn len(&self) -> usize {
        self.meta_subs.len()
    }

    fn template<'t>(&'t self, index: usize, predicate_table: &'t PredicateTable) -> &'t Clause {
        self.meta_subs[index].template(predicate_table)
    }

    fn unbound_meta_constant(&self, heap: &impl Heap, predicate_table: &PredicateTable) -> bool {
        self.meta_subs.iter().any(|meta_sub| {
            let clause = meta_sub.template(predicate_table);
            let Some(meta_data) = &clause.meta_data else {
                return false;
            };
            meta_sub.bindings.iter().enumerate().any(|(slot, binding)| {
                let unbound = match binding.get_bind() {
                    Some(VarId(var_id)) => matches!(heap.var_deref(var_id), VarId(_)),
                    Some(Addr(_)) => false,
                    None => true,
                };
                unbound && !meta_data.pred_vars.get(meta_data.meta_var_threshold + slot)
            })
        })
    }

    fn load_sub(&self, index: usize, meta_regs: &mut [VarReg]) {
        meta_regs.copy_from_slice(&self.meta_subs[index].bindings);
    }

    fn constraints_hold(&self, heap: &QueryHeap) -> bool {
        ActiveHypothesis::constraints_hold(self, heap)
    }

    fn is_invented_pred(&self, heap: &impl Heap, var_id: usize) -> bool {
        ActiveHypothesis::is_invented_pred(self, heap, var_id)
    }

    fn learned(&self) -> &ActiveHypothesis {
        self
    }

    fn add_invented_pred(&mut self, heap: &impl Heap, var_id: usize) -> bool {
        ActiveHypothesis::add_invented_pred(self, heap, var_id)
    }

    fn remove_invented_pred(&mut self, var_id: usize) {
        ActiveHypothesis::remove_invented_pred(self, var_id)
    }

    fn push_clause(&mut self, template: &Clause, clause_idx: usize, arg_regs: &ArgRegs) {
        ActiveHypothesis::push_clause(self, template, clause_idx, arg_regs)
    }

    fn pop_clause(&mut self) {
        ActiveHypothesis::pop_clause(self);
    }
}

impl Hypothesis for &ActiveHypothesis {
    fn len(&self) -> usize {
        self.meta_subs.len()
    }

    fn template<'t>(&'t self, index: usize, predicate_table: &'t PredicateTable) -> &'t Clause {
        self.meta_subs[index].template(predicate_table)
    }

    fn load_sub(&self, index: usize, meta_regs: &mut [VarReg]) {
        meta_regs.copy_from_slice(&self.meta_subs[index].bindings);
    }

    fn constraints_hold(&self, heap: &QueryHeap) -> bool {
        ActiveHypothesis::constraints_hold(self, heap)
    }

    fn is_invented_pred(&self, heap: &impl Heap, var_id: usize) -> bool {
        ActiveHypothesis::is_invented_pred(self, heap, var_id)
    }

    fn learned(&self) -> &ActiveHypothesis {
        self
    }
}

#[cfg(test)]
#[path = "../../unit_tests/hypothesis/active_hypothesis.rs"]
mod tests;

//! [`ActiveHypothesis`]: the hypothesis a proof owns and adds clauses to.
//!
//! It holds a `MetaSub` per learned clause, the constraints each must keep, and
//! the variables naming invented predicates. `sld::Env` pushes a clause when a
//! goal resolves against a meta clause and pops it on backtracking. A predicate
//! function receives it by reference.

use crate::app::SymbolDB;

use super::{constraints_hold, Hypothesis, MetaSub, MetaSubTrait};
use crate::bindings::{VarBind::*, VarReg};
use crate::{
    heap::{Heap, QueryHeap},
    program::{BitFlag64, Clause, Program},
    utils::BitFlag,
    HYPOTHESIS_DEFAULT_SIZE,
};
use smallvec::SmallVec;

/// A collection of learned clauses produced during proof search.
///
/// During MIL resolution, when a second-order clause matches a goal,
/// a new first-order clause is invented and added to the hypothesis.
///
/// A clause is held as a `MetaSub` -- the meta clause it instantiates and
/// the bindings of that clause's meta variables -- and never built.
#[derive(Clone, Default)]
pub struct ActiveHypothesis {
    pub(crate) meta_subs: SmallVec<[MetaSub; HYPOTHESIS_DEFAULT_SIZE]>,
    /// Parallel to `meta_subs`: which of each one's bindings may not take
    /// the same value, a bit per binding.
    constraints: SmallVec<[BitFlag64; HYPOTHESIS_DEFAULT_SIZE]>,
    /// Var ids that are the head predicate of a hypothesis clause: the
    /// invented predicates.
    invented_preds: SmallVec<[usize; HYPOTHESIS_DEFAULT_SIZE - 1]>,
}

impl ActiveHypothesis {
    /// Is this predicate variable the head of an invented predicate?
    ///
    /// Compared after dereferencing: unifying two predicate variables
    /// aliases one to the other, so the id recorded at invention and the id a
    /// later goal presents may differ while naming the same predicate.
    pub fn is_invented_pred(&self, heap: &impl Heap, var_id: usize) -> bool {
        self.invented_preds
            .iter()
            .any(|&v| matches!(heap.var_deref(v), VarId(rep) if rep == var_id))
    }

    pub fn len(&self) -> usize {
        self.meta_subs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.meta_subs.len() == 0
    }

    /// The clauses as text, one string each. Each is built onto `heap` to be
    /// printed, and the heap is then put back as it was.
    pub(crate) fn clause_strings(
        &self,
        heap: &mut impl Heap,
        program: &Program,
        symbols: &SymbolDB,
    ) -> Vec<String> {
        Hypothesis::clause_strings(self, heap, program, symbols)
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

    fn template<'t>(&'t self, idx: usize, program: &'t Program) -> &'t Clause {
        self.meta_subs[idx].template(program)
    }

    fn unbound_meta_constant(&self, heap: &impl Heap, program: &Program) -> bool {
        self.meta_subs.iter().any(|meta_sub| {
            let clause = meta_sub.template(program);
            let Some(meta_data) = &clause.meta_data else {
                return false;
            };
            meta_sub.bindings.iter().enumerate().any(|(slot, binding)| {
                let unbound = !matches!(heap.reg_deref(*binding), Some(Addr(_)));
                unbound && !meta_data.pred_vars.get(meta_data.meta_var_threshold + slot)
            })
        })
    }

    fn load_sub(&self, idx: usize, meta_regs: &mut [VarReg]) {
        meta_regs.copy_from_slice(&self.meta_subs[idx].bindings);
    }

    fn constraints_hold(&self, heap: &QueryHeap) -> bool {
        self.meta_subs
            .iter()
            .zip(&self.constraints)
            .all(|(meta_sub, &constrained)| constraints_hold(heap, &meta_sub.bindings, constrained))
    }

    fn is_invented_pred(&self, heap: &impl Heap, var_id: usize) -> bool {
        ActiveHypothesis::is_invented_pred(self, heap, var_id)
    }

    fn learned(&self) -> &ActiveHypothesis {
        self
    }

    fn add_invented_pred(&mut self, heap: &impl Heap, var_id: usize) -> bool {
        if self.is_invented_pred(heap, var_id) {
            return false;
        }
        self.invented_preds.push(var_id);
        true
    }

    fn remove_invented_pred(&mut self, var_id: usize) {
        debug_assert_eq!(
            self.invented_preds.last(),
            Some(&var_id),
            "invented predicates must be removed in reverse order of addition"
        );
        if let Some(i) = self.invented_preds.iter().rposition(|&v| v == var_id) {
            self.invented_preds.remove(i);
        }
    }

    fn push_clause(&mut self, meta_sub: MetaSub, constrained: BitFlag64) {
        self.constraints.push(constrained);
        self.meta_subs.push(meta_sub);
    }

    fn pop_clause(&mut self) {
        self.constraints.pop();
        self.meta_subs.pop();
    }
}

/// Read through to the owned form, but not learning and without its check
/// for unbound meta constants: a borrowed hypothesis is only tested.
impl Hypothesis for &ActiveHypothesis {
    fn len(&self) -> usize {
        Hypothesis::len(*self)
    }

    fn template<'t>(&'t self, idx: usize, program: &'t Program) -> &'t Clause {
        Hypothesis::template(*self, idx, program)
    }

    fn load_sub(&self, idx: usize, meta_regs: &mut [VarReg]) {
        Hypothesis::load_sub(*self, idx, meta_regs)
    }

    fn constraints_hold(&self, heap: &QueryHeap) -> bool {
        Hypothesis::constraints_hold(*self, heap)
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

//! [`Hypothesis`]: what a proof needs of a hypothesis, whichever form
//! its clauses are held in.

use crate::app::SymbolDB;
use smallvec::SmallVec;

use super::{active_hypothesis::EMPTY, inline, ActiveHypothesis, ClauseH, MetaSubTrait, PackedH};
use crate::bindings::{ArgRegs, Substitution, VarReg};
use crate::{
    heap::Heap,
    program::{Clause, PredicateTable, SymbolArity},
    resolution::build,
    CONSTRAINTS_DEFAULT_SIZE,
};

/// Constraint set for existentially quantified variables in a learned clause.
pub(crate) type Constraints = SmallVec<[usize; CONSTRAINTS_DEFAULT_SIZE]>;

/// The clauses a [`Proof`](crate::resolution::Proof) resolves goals against
/// besides the program's own, in whichever form they are held:
///
/// * [`ActiveHypothesis`] -- the proof learns: it may add clauses.
/// * `&Hypothesis` -- read only, for testing a hypothesis that is not
///   ground and so still needs its constraints and invented predicates.
/// * `&PackedH` -- ground clauses as packed `MetaSub`s
///   (`[clause_idx, bindings...]`); read only.
/// * [`ClauseH`] -- clauses already built onto a heap, as
///   [`Self::inlined`] returns; for printing only.
///
/// Every form but the last holds its clauses as `MetaSub`s. A clause is
/// resolved through its *template*: the meta clause it instantiates, with
/// the meta variables' registers loaded from its substitution.
pub(crate) trait Hypothesis {
    /// Whether a proof over this may add clauses to it. The methods below
    /// the line are only called when it may.
    const LEARNS: bool = false;

    fn len(&self) -> usize;

    /// The meta clause that clause `index` instantiates. Its index must be
    /// good for `predicate_table`.
    fn template<'t>(&'t self, index: usize, predicate_table: &'t PredicateTable) -> &'t Clause;

    /// Load clause `index`'s substitution into `meta_regs`, the registers
    /// of its template's meta variables.
    fn load_sub(&self, index: usize, meta_regs: &mut [VarReg]);

    /// Whether a learned clause has a meta variable that stands for a
    /// constant and is still unbound. A meta variable standing for a
    /// predicate may be: it names an invented predicate.
    fn unbound_meta_constant(&self, _heap: &impl Heap, _predicate_table: &PredicateTable) -> bool {
        false
    }

    fn constraints(&self) -> &[Constraints] {
        &[]
    }

    fn is_invented_pred(&self, _heap: &impl Heap, _var_id: usize) -> bool {
        false
    }

    /// The hypothesis predicate functions see.
    fn learned(&self) -> &ActiveHypothesis {
        &EMPTY
    }

    /// Each clause as text. A clause is built onto `heap` to be printed,
    /// and the heap is then put back as it was; for reporting and debug
    /// output.
    fn clause_strings(
        &self,
        heap: &mut impl Heap,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
    ) -> Vec<String> {
        let heap_point = heap.heap_point();
        let strings = self
            .clauses(heap, predicate_table)
            .iter()
            .map(|clause| clause.to_string(heap, symbols))
            .collect();
        heap.truncate(heap_point);
        strings
    }

    /// Each clause built onto `heap` and left there. Its first-order
    /// variables stay `Arg` cells.
    fn clauses(&self, heap: &mut impl Heap, predicate_table: &PredicateTable) -> ClauseH {
        (0..self.len())
            .map(|index| {
                let template = self.template(index, predicate_table);
                let threshold = template
                    .meta_threshold()
                    .expect("a hypothesis clause instantiates a meta clause");
                let mut substitution = Substitution::new(template.max_arg);
                let meta_regs = &mut substitution.arg_regs[threshold..template.max_arg];
                self.load_sub(index, meta_regs);
                let literals = template
                    .iter()
                    .map(|&literal| build(heap, &mut substitution, Some(threshold), literal))
                    .collect();
                Clause::new(literals, None, template.max_arg)
            })
            .collect()
    }

    /// [`Self::clauses`] with every call to a predicate that one clause
    /// defines replaced by that clause's body, and the definition removed.
    /// The predicates in `keep`, those being learned, are left.
    ///
    /// The result cannot be held as `MetaSub`s: an unfolded clause is no
    /// longer an instance of a meta clause. See [`inline::inline`] for
    /// exactly which predicates are unfolded.
    fn inlined(
        &self,
        keep: &[SymbolArity],
        heap: &mut impl Heap,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
    ) -> ClauseH {
        let clauses = self.clauses(heap, predicate_table);
        inline::inline(clauses, keep, heap, predicate_table, symbols)
    }

    /// [`Self::clause_strings`], one per line.
    fn to_string(
        &self,
        heap: &mut impl Heap,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
    ) -> String {
        self.clause_strings(heap, predicate_table, symbols)
            .join("\n")
    }

    // ── learning only ───────────────────────────────────────────────────

    fn add_invented_pred(&mut self, _heap: &impl Heap, _var_id: usize) -> bool {
        unreachable!("only a learning hypothesis invents predicates")
    }

    fn remove_invented_pred(&mut self, _var_id: usize) {
        unreachable!("only a learning hypothesis invents predicates")
    }

    fn push_clause(
        &mut self,
        _template: &Clause,
        _clause_idx: usize,
        _constraints: Constraints,
        _arg_regs: &ArgRegs,
    ) {
        unreachable!("only a learning hypothesis is added to")
    }

    fn pop_clause(&mut self) {
        unreachable!("only a learning hypothesis is added to")
    }
}

impl Hypothesis for &PackedH<'_> {
    fn len(&self) -> usize {
        <[_]>::len(self)
    }

    fn template<'t>(&'t self, index: usize, predicate_table: &'t PredicateTable) -> &'t Clause {
        self[index].template(predicate_table)
    }

    fn load_sub(&self, index: usize, meta_regs: &mut [VarReg]) {
        let bindings = &self[index][1..];
        debug_assert_eq!(bindings.len(), meta_regs.len());
        for (reg, &binding) in meta_regs.iter_mut().zip(bindings) {
            *reg = VarReg(binding);
        }
    }
}

/// Clauses built onto a heap. The template of a clause is the clause, with
/// no meta variables to load.
///
/// A proof cannot resolve against this form: it expects every hypothesis
/// clause to instantiate a meta clause.
impl Hypothesis for ClauseH {
    fn len(&self) -> usize {
        <[_]>::len(self)
    }

    fn template<'t>(&'t self, index: usize, _predicate_table: &'t PredicateTable) -> &'t Clause {
        &self[index]
    }

    fn load_sub(&self, _index: usize, meta_regs: &mut [VarReg]) {
        debug_assert!(meta_regs.is_empty());
    }

    fn clauses(&self, _heap: &mut impl Heap, _predicate_table: &PredicateTable) -> ClauseH {
        self.clone()
    }
}

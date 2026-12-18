//! [`Hypothesis`]: what a proof needs of a hypothesis, whichever form its
//! clauses are held in.
//!
//! `sld::Proof` is generic over it. `resolution::step` resolves a goal against
//! clause `idx` through [`Hypothesis::template`] and [`Hypothesis::load_sub`],
//! and the learning methods are called only on a form that learns.
//! [`Hypothesis::clauses`] and [`Hypothesis::inlined`] build the clauses for
//! printing.

use crate::app::SymbolDB;

use super::{
    active_hypothesis::EMPTY, inline, ActiveHypothesis, MetaSub, MetaSubTrait, PackedMetaSub,
};
use crate::bindings::{Substitution, VarReg};
use crate::{
    heap::{Heap, QueryHeap},
    program::{BitFlag64, Clause, Program, SymbolArity},
    resolution::build,
};

/// A ground hypothesis: clauses borrowed from a [`PackedMetaSubGroups`],
/// from any of its groups. Read through `&PackedH`.
pub(crate) type PackedH<'a> = [&'a PackedMetaSub];

/// A [`PackedH`] that owns its list of clauses, so clauses can be
/// added and removed.
pub(crate) type OwnedPackedH<'a> = Vec<&'a PackedMetaSub>;

/// Hypothesis described by an array of [`Clause`] structs.
/// literals are compiled to the heap and stored in [`Clause`].
pub(crate) type ClauseH = Vec<Clause>;

/// The clauses a [`Proof`](crate::sld::Proof) resolves goals against
/// besides the program's own, in whichever form they are held:
///
/// * [`ActiveHypothesis`] -- the proof learns: it may add clauses.
/// * `&ActiveHypothesis` -- read only, for testing a hypothesis that is not
///   ground and so still needs its constraints and invented predicates.
/// * `&PackedH` -- ground clauses as packed `MetaSub`s
///   (`[clause_idx, bindings...]`); read only.
/// * [`ClauseH`] -- clauses already built onto a heap, as
///   [`Self::inlined`] returns; for printing only.
///
/// Every form but the last holds its clauses as `MetaSub`s. A clause is
/// resolved through its *template*: the meta clause it instantiates, with
/// the meta variables' registers loaded from its substitution.
///
/// Declared `pub` so it can bound the public `Proof`, but not exported: it
/// cannot be named or implemented outside the crate.
pub(crate) trait Hypothesis {
    /// Whether a proof over this may add clauses to it. The methods below
    /// the line are only called when it may.
    const LEARNS: bool = false;

    fn len(&self) -> usize;

    /// The meta clause that clause `idx` instantiates. Its index must be
    /// good for `program`.
    fn template<'t>(&'t self, idx: usize, program: &'t Program) -> &'t Clause;

    /// Load clause `idx`'s substitution into `meta_regs`, the registers
    /// of its template's meta variables.
    fn load_sub(&self, idx: usize, meta_regs: &mut [VarReg]);

    /// Clause `idx` ready to build: its template, the template's meta
    /// variable threshold, and a substitution with the clause's bindings
    /// loaded into the registers of the meta variables.
    fn instantiate<'t>(
        &'t self,
        idx: usize,
        program: &'t Program,
    ) -> (&'t Clause, usize, Substitution) {
        let template = self.template(idx, program);
        let threshold = template
            .meta_threshold()
            .expect("a hypothesis clause instantiates a meta clause");
        let mut substitution = Substitution::new(template.arg_count);
        self.load_sub(
            idx,
            &mut substitution.arg_regs[threshold..template.arg_count],
        );
        (template, threshold, substitution)
    }

    /// Whether a learned clause has a meta variable that stands for a
    /// constant and is still unbound. A meta variable standing for a
    /// predicate may be: it names an invented predicate.
    fn unbound_meta_constant(&self, _heap: &impl Heap, _program: &Program) -> bool {
        false
    }

    /// Whether the constrained meta variables of every clause still hold
    /// different values.
    fn constraints_hold(&self, _heap: &QueryHeap) -> bool {
        true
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
        program: &Program,
        symbols: &SymbolDB,
    ) -> Vec<String> {
        let heap_point = heap.heap_point();
        let strings = self
            .clauses(heap, program)
            .iter()
            .map(|clause| clause.to_string(heap, symbols))
            .collect();
        heap.truncate(heap_point);
        strings
    }

    /// Each clause built onto `heap` and left there. Its first-order
    /// variables stay `Arg` cells.
    fn clauses(&self, heap: &mut impl Heap, program: &Program) -> ClauseH {
        (0..self.len())
            .map(|i| {
                let (template, threshold, mut substitution) = self.instantiate(i, program);
                let literals = template
                    .iter()
                    .map(|&literal| build(heap, &mut substitution, Some(threshold), literal))
                    .collect();
                Clause::new(literals, None, template.arg_count)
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
        program: &Program,
        symbols: &SymbolDB,
    ) -> ClauseH {
        let clauses = self.clauses(heap, program);
        inline::inline(clauses, keep, heap, program, symbols)
    }

    /// [`Self::clause_strings`], one per line.
    fn to_string(&self, heap: &mut impl Heap, program: &Program, symbols: &SymbolDB) -> String {
        self.clause_strings(heap, program, symbols).join("\n")
    }

    // ── learning only ───────────────────────────────────────────────────

    /// Record `var_id` as an invented predicate. `false` if it already
    /// names one; the caller then has nothing to undo.
    fn add_invented_pred(&mut self, _heap: &impl Heap, _var_id: usize) -> bool {
        unreachable!("only a learning hypothesis invents predicates")
    }

    /// Undo the last [`Self::add_invented_pred`].
    fn remove_invented_pred(&mut self, _var_id: usize) {
        unreachable!("only a learning hypothesis invents predicates")
    }

    /// Add a clause, with the flags of its bindings that may not take the
    /// same value.
    fn push_clause(&mut self, _meta_sub: MetaSub, _constrained: BitFlag64) {
        unreachable!("only a learning hypothesis is added to")
    }

    /// Remove the last clause added.
    fn pop_clause(&mut self) {
        unreachable!("only a learning hypothesis is added to")
    }
}

impl Hypothesis for &PackedH<'_> {
    fn len(&self) -> usize {
        <[_]>::len(self)
    }

    fn template<'t>(&'t self, idx: usize, program: &'t Program) -> &'t Clause {
        self[idx].template(program)
    }

    fn load_sub(&self, idx: usize, meta_regs: &mut [VarReg]) {
        let bindings = &self[idx][1..];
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

    fn template<'t>(&'t self, idx: usize, _program: &'t Program) -> &'t Clause {
        &self[idx]
    }

    fn load_sub(&self, _idx: usize, meta_regs: &mut [VarReg]) {
        debug_assert!(meta_regs.is_empty());
    }

    fn clauses(&self, _heap: &mut impl Heap, _program: &Program) -> ClauseH {
        self.clone()
    }
}

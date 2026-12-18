//! [`MetaSub`]: a learned clause as a meta clause and the bindings of its meta
//! variables.
//!
//! [`MetaSub::from_arg_regs`] reads one out of a substitution when a goal
//! resolves against a meta clause. `PackedMetaSubGroups` stores many as
//! `[clause_idx, bindings...]` words, which is how the top set holds sub
//! hypotheses and predicate definitions. `MetaSubTrait` reads either form, and
//! [`constraints_hold`] checks a clause's constrained bindings.

use smallvec::SmallVec;

use crate::bindings::{
    ArgRegs,
    VarBind::{self, *},
    VarReg,
};
use crate::{
    heap::Heap,
    program::{BitFlag64, Clause, Program},
    term_utils::*,
    utils::BitFlag,
    META_SUB_DEFAULT_SIZE,
};

/// One ground clause as stored in a [`PackedMetaSubGroups`]:
/// `[clause_idx, bindings...]`, the index of its meta clause and the register
/// value of each of that clause's meta variables.
pub(crate) type PackedMetaSub = [usize];

/// A learned clause: a meta clause and the bindings of its meta variables.
/// Resolved through [`MetaSubTrait::template`], never built onto the heap.
#[derive(Debug, Clone)]
pub(crate) struct MetaSub {
    /// Index of the meta clause in the program's clause arena.
    pub(crate) clause_idx: usize,
    /// The binding of each meta variable, in arg id order.
    pub(crate) bindings: SmallVec<[VarReg; META_SUB_DEFAULT_SIZE]>,
}

impl MetaSub {
    /// Read a meta clause's meta-variable bindings back out of the argument
    /// registers, after unifying its head against a goal.
    ///
    /// The meta variables are the registers `threshold..arg_count`.
    pub(crate) fn from_arg_regs(
        arg_regs: &ArgRegs,
        clause_idx: usize,
        threshold: usize,
        arg_count: usize,
    ) -> Self {
        debug_assert!(
            arg_count <= arg_regs.len(),
            "a clause with {arg_count} variables cannot be read out of {} argument registers",
            arg_regs.len(),
        );
        Self {
            clause_idx,
            bindings: SmallVec::from_slice(&arg_regs[threshold..arg_count]),
        }
    }
}

/// Whether the registers of `regs` flagged in `constrained` all hold
/// different values. Each must be bound.
pub(crate) fn constraints_hold(heap: &impl Heap, regs: &[VarReg], constrained: BitFlag64) -> bool {
    let derefs: SmallVec<[VarBind; 8]> = regs
        .iter()
        .enumerate()
        .filter_map(|(i, reg)| {
            if constrained.get(i) {
                match reg.binding() {
                    Some(VarId(var_id)) => Some(heap.var_deref(var_id)),
                    Some(addr) => Some(addr),
                    None => unreachable!("a constrained register is bound"),
                }
            } else {
                None
            }
        })
        .collect();

    for i in 0..derefs.len() {
        for j in (i + 1)..derefs.len() {
            match (derefs[i], derefs[j]) {
                (Addr(addr1), Addr(addr2)) if heap.term_equal(addr1, addr2) => return false,
                (v1, v2) if v1 == v2 => return false,
                _ => (),
            }
        }
    }
    true
}

/// A clause as the arena index of a meta clause and the bindings of its
/// meta variables.
///
/// Implemented by the owned [`MetaSub`] and by a [`PackedMetaSub`] holding
/// `[clause_idx, bindings...]`, so a stored clause is read in place.
pub(crate) trait MetaSubTrait {
    fn clause_idx(&self) -> usize;

    fn bindings(&self) -> impl ExactSizeIterator<Item = VarReg> + '_;

    /// The meta clause this substitution was taken against, read from its
    /// position in `program`'s clause arena.
    ///
    /// Only right while the program is as it was when the index was
    /// recorded: adding or removing clauses moves the arena. A debug build
    /// checks that the clause is a meta clause with as many meta variables
    /// as there are bindings.
    fn template<'t>(&self, program: &'t Program) -> &'t Clause {
        let clause = program
            .clause_at(self.clause_idx())
            .expect("a MetaSub's clause index is inside the clause arena");
        debug_assert!(
            clause
                .meta_threshold()
                .is_some_and(|threshold| clause.arg_count - threshold == self.bindings().len()),
            "the clause at arena index {} is not a meta clause with {} meta variables: \
             the predicate table was changed while this MetaSub was held",
            self.clause_idx(),
            self.bindings().len(),
        );
        clause
    }
}

impl MetaSubTrait for MetaSub {
    fn clause_idx(&self) -> usize {
        self.clause_idx
    }

    fn bindings(&self) -> impl ExactSizeIterator<Item = VarReg> + '_ {
        self.bindings.iter().copied()
    }
}

impl MetaSubTrait for PackedMetaSub {
    fn clause_idx(&self) -> usize {
        self[0]
    }

    fn bindings(&self) -> impl ExactSizeIterator<Item = VarReg> + '_ {
        self[1..].iter().map(|&word| VarReg(word))
    }
}

/// Groups of clauses packed back to back, each clause stored as
/// `[clause_idx, bindings...]`.
///
/// A group is whatever the owner makes it: a predicate definition, a
/// hypothesis. Append-only.
#[derive(Debug, Default)]
pub(crate) struct PackedMetaSubGroups {
    words: Vec<usize>,
    /// End of each clause in `words`.
    clause_ends: Vec<u32>,
    /// End of each group in `clause_ends`.
    group_ends: Vec<u32>,
}

impl PackedMetaSubGroups {
    /// Append `group` as one group.
    pub(crate) fn push<'a, T: MetaSubTrait + ?Sized + 'a>(
        &mut self,
        group: impl IntoIterator<Item = &'a T>,
    ) {
        for meta_sub in group {
            let bindings = meta_sub.bindings();
            reserve_slowly(&mut self.words, 1 + bindings.len());
            self.words.push(meta_sub.clause_idx());
            self.words.extend(bindings.map(|binding| binding.0));
            reserve_slowly(&mut self.clause_ends, 1);
            self.clause_ends
                .push(u32::try_from(self.words.len()).expect("more than u32::MAX packed words"));
        }
        reserve_slowly(&mut self.group_ends, 1);
        self.group_ends.push(
            u32::try_from(self.clause_ends.len()).expect("more than u32::MAX packed clauses"),
        );
    }

    /// Number of groups.
    pub(crate) fn len(&self) -> usize {
        self.group_ends.len()
    }

    pub(crate) fn get(&self, idx: usize) -> MetaSubGroup<'_> {
        let first = match idx {
            0 => 0,
            _ => self.group_ends[idx - 1] as usize,
        };
        let start = match first {
            0 => 0,
            _ => self.clause_ends[first - 1] as usize,
        };
        MetaSubGroup {
            words: &self.words,
            ends: &self.clause_ends[first..self.group_ends[idx] as usize],
            start,
        }
    }
}

/// Make room for `additional` more elements. A `Vec` doubles when full,
/// leaving up to half of a large one unused; past [`DOUBLE_BELOW`] elements
/// this grows it by an eighth.
fn reserve_slowly<T>(vec: &mut Vec<T>, additional: usize) {
    /// Capacity up to which a `Vec` is left to double.
    const DOUBLE_BELOW: usize = 1 << 20;

    if vec.capacity() - vec.len() >= additional {
        return;
    }
    if vec.capacity() < DOUBLE_BELOW {
        vec.reserve(additional);
    } else {
        vec.reserve_exact(additional.max(vec.capacity() / 8));
    }
}

/// One group of a [`PackedMetaSubs`], read in place.
#[derive(Debug, Clone, Copy)]
pub(crate) struct MetaSubGroup<'a> {
    words: &'a [usize],
    /// End of each of this group's clauses in `words`.
    ends: &'a [u32],
    /// Start of the first clause in `words`.
    start: usize,
}

impl<'a> MetaSubGroup<'a> {
    /// Number of clauses.
    pub(crate) fn len(&self) -> usize {
        self.ends.len()
    }

    pub(crate) fn get(&self, idx: usize) -> &'a PackedMetaSub {
        let start = match idx {
            0 => self.start,
            _ => self.ends[idx - 1] as usize,
        };
        &self.words[start..self.ends[idx] as usize]
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = &'a PackedMetaSub> + '_ {
        (0..self.len()).map(|i| self.get(i))
    }
}

#[cfg(test)]
#[path = "../../unit_tests/hypothesis/meta_sub.rs"]
mod tests;

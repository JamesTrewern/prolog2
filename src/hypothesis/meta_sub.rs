use smallvec::SmallVec;

use crate::bindings::{
    ArgRegs,
    VarBind::{self, *},
    VarReg,
};
use crate::{
    heap::Heap,
    program::{BitFlag64, Clause, PredicateTable},
    term_utils::*,
    utils::BitFlag,
    META_SUB_DEFAULT_SIZE,
};

/// One ground clause as stored in a [`PackedMetaSubGroups`]:
/// `[clause_idx, bindings...]`, the index of its meta clause and the register
/// value of each of that clause's meta variables.
pub(crate) type PackedMetaSub = [usize];

#[derive(Debug, Clone)]
pub struct MetaSub {
    /// Where the meta clause sits in the predicate table's clause arena.
    /// Only good while that table is unchanged; see
    /// [`MetaSubTrait::template`].
    pub clause_idx: usize,
    /// Inline: one `MetaSub` is recorded for every clause the search adds to
    /// a hypothesis, so a `Vec` here cost an allocation per candidate clause
    /// to hold a handful of registers.
    pub bindings: SmallVec<[VarReg; META_SUB_DEFAULT_SIZE]>,
}

impl MetaSub {
    /// Read a meta clause's meta-variable bindings back out of the argument
    /// registers, after unifying its head against a goal.
    ///
    /// The meta variables are the contiguous run `threshold..max_arg`, so
    /// this is a slice copy rather than a filter over a bit set.
    pub fn from_arg_regs(
        arg_regs: &ArgRegs,
        clause_idx: usize,
        threshold: usize,
        max_arg: usize,
    ) -> Self {
        debug_assert!(
            max_arg <= arg_regs.len(),
            "a clause with {max_arg} variables cannot be read out of {} argument registers",
            arg_regs.len(),
        );
        Self {
            clause_idx,
            bindings: SmallVec::from_slice(&arg_regs[threshold..max_arg]),
        }
    }

    /// Shift any bindings that are addresses by step
    pub fn shift_addrs(&mut self, step: isize) {
        for binding in &mut self.bindings {
            if binding.addr() {
                binding.0 = ((binding.0 as isize) + step).try_into().unwrap();
            }
        }
    }
}

/// Whether the registers of `regs` flagged in `constrained` all hold
/// different values. Each must be bound.
pub(crate) fn check_constraints(heap: &impl Heap, regs: &[VarReg], constrained: BitFlag64) -> bool {
    let derefs: SmallVec<[VarBind; 8]> = regs
        .iter()
        .enumerate()
        .filter_map(|(index, reg)| {
            if constrained.get(index) {
                match reg.get_bind() {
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
    /// position in `predicate_table`'s clause arena.
    ///
    /// Only right while the table is as it was when the index was recorded:
    /// adding or removing clauses moves the arena. Nothing here can prove
    /// that, so a debug build checks what it can -- that the clause is a
    /// meta clause with as many meta variables as there are bindings --
    /// which catches most stale indices without storing anything extra.
    fn template<'t>(&self, predicate_table: &'t PredicateTable) -> &'t Clause {
        let clause = predicate_table
            .clause_at(self.clause_idx())
            .expect("a MetaSub's clause index is inside the clause arena");
        debug_assert!(
            clause
                .meta_threshold()
                .is_some_and(|threshold| clause.max_arg - threshold == self.bindings().len()),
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

    pub(crate) fn get(&self, index: usize) -> MetaSubGroup<'_> {
        let first = match index {
            0 => 0,
            _ => self.group_ends[index - 1] as usize,
        };
        let start = match first {
            0 => 0,
            _ => self.clause_ends[first - 1] as usize,
        };
        MetaSubGroup {
            words: &self.words,
            ends: &self.clause_ends[first..self.group_ends[index] as usize],
            start,
        }
    }

    #[cfg(test)]
    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = MetaSubGroup<'_>> {
        (0..self.len()).map(|index| self.get(index))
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

    pub(crate) fn get(&self, index: usize) -> &'a PackedMetaSub {
        let start = match index {
            0 => self.start,
            _ => self.ends[index - 1] as usize,
        };
        &self.words[start..self.ends[index] as usize]
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = &'a PackedMetaSub> + '_ {
        (0..self.len()).map(|index| self.get(index))
    }
}

#[cfg(test)]
#[path = "../../unit_tests/hypothesis/meta_sub.rs"]
mod tests;

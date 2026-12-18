//! Comparing and hashing terms by structure.

use super::{TermInspect, TermWalk, Walk};
use crate::heap::{Heap, Tag::*};

/// Structural equality and a hash that agrees with it.
pub trait TermCompare: Heap {
    /// Are the terms at these two addresses structurally equal?
    ///
    /// Both terms are walked in step with [`TermWalk`], which normalises
    /// variables as it goes: one bound to a term is followed into it, and one
    /// aliased to another unbound variable is reported under its
    /// representative. That matters because variable bindings live in the
    /// registers rather than in the cells, so two cells naming the same
    /// variable -- `(Var, i)` where `i` is aliased to `j`, against
    /// `(Var, j)` -- are only equal once the walk has resolved them.
    ///
    /// Sets are the exception to walking in step: their elements are
    /// unordered, so they cannot be compared position by position. Each
    /// element is matched against any element of the other set, and both
    /// subterms are then consumed so the surrounding walk resumes after them.
    fn term_equal(&self, addr1: usize, addr2: usize) -> bool {
        if addr1 == addr2 {
            return true;
        }

        let (mut walk1, mut walk2) = (TermWalk::new(addr1), TermWalk::new(addr2));
        loop {
            match (
                walk1.next_cell_with_addr(self),
                walk2.next_cell_with_addr(self),
            ) {
                (None, None) => return true,

                // Equal sizes only; a size mismatch falls to the cell
                // comparison below and fails there.
                (Some((set1, (Set, len1))), Some((set2, (Set, len2)))) if len1 == len2 => {
                    if !sets_equal(self, set1, set2) {
                        return false;
                    }
                    consume_subterm(&mut walk1, self);
                    consume_subterm(&mut walk2, self);
                }

                (Some((_, cell1)), Some((_, cell2))) => {
                    if cell1 != cell2 {
                        return false;
                    }
                }

                // One term ran out before the other.
                _ => return false,
            }
        }
    }

    /// Feed a content hash of the term at `addr` into `hasher`.
    ///
    /// The invariant this provides is one-directional:
    /// `term_equal(a, b)` implies equal hashes. The converse does not hold
    /// (hash collisions, and the `Set` case below), so a hash match must
    /// always be confirmed by [`Self::term_equal`] or unification.
    ///
    /// Mirrors [`Self::term_equal`] case by case:
    ///   - the walk dereferences variables through the registers, so a bound
    ///     variable hashes as the term it is bound to and an aliased one
    ///     under its representative;
    ///   - heap *addresses* are never hashed -- only tags, values, and
    ///     symbol ids -- so the hash is stable across heap relocation
    ///     (`shift_addrs`) and agrees between terms cloned onto different
    ///     heaps, exactly as `term_equal` does;
    ///   - strings hash by content, since equal text may be interned twice;
    ///   - sets hash as their tag and length only. `sets_equal` is
    ///     one-directional ("every element of the first matches some element
    ///     of the second"), which no element-wise hash can reproduce without
    ///     breaking the invariant above, so set contents are deliberately
    ///     left out and a content mismatch is caught by the confirming
    ///     `term_equal` instead.
    fn term_hash(&self, addr: usize, hasher: &mut impl std::hash::Hasher) {
        use std::hash::Hash;
        let mut walk = TermWalk::new(addr);
        while let Some(cell) = walk.next_cell(self) {
            match cell {
                (Set, len) => {
                    (Set, len).hash(hasher);
                    consume_subterm(&mut walk, self);
                }
                cell => cell.hash(hasher),
            }
        }
    }
}

impl<H: Heap> TermCompare for H {}

/// Do two sets hold the same elements, in any order?
///
/// Equal sizes plus a match for every element of the first is enough, since
/// a set holds no duplicates.
fn sets_equal(heap: &impl Heap, addr1: usize, addr2: usize) -> bool {
    let (elements1, elements2) = (heap.sequence_args(addr1), heap.sequence_args(addr2));
    elements1
        .iter()
        .all(|&a| elements2.iter().any(|&b| heap.term_equal(a, b)))
}

/// Step `walk` past the subterm whose header it just returned.
///
/// [`TermWalk::sub_walk`] takes the subterm's cells off the parent frame and
/// hands back a walk over them; draining that walk leaves the parent pointing
/// at whatever follows. Needed because the subterm's cell count is not the
/// element count recorded in its header once its elements are themselves
/// multi-cell.
fn consume_subterm(walk: &mut TermWalk, heap: &impl Heap) {
    let mut sub_walk = walk.sub_walk(heap);
    while sub_walk.next_cell(heap).is_some() {}
}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/compare.rs"]
mod tests;

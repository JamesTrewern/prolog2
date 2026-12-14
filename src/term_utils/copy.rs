//! Writing a second copy of a term to the top of a heap.
//!
//! * `copy` takes the cells as they lie: nothing is dereferenced, and `Arg`
//!   and `Var` cells are copied as they are.
//! * `clone` walks the term with [`TermWalk`], so a bound variable is
//!   replaced by the term it is bound to, and each unbound variable by a
//!   fresh one.
//! * `_from_other` reads the term from another heap.

use super::{TermWalk, Walk};
use crate::heap::{Heap, Tag::*, LIS};
use std::collections::HashMap;

/// Copies of the term at an address, written to the top of `self`.
pub trait TermCopy: Heap {
    /// Naively copy cells from a term, with no dereferencing
    fn copy_term(&mut self, mut addr: usize) {
        // Can ignore variable dereferencing as refs can't bind to arg terms without rebuilding
        let mut cells_left = 1;
        while cells_left > 0 {
            cells_left -= 1;
            self.heap_push(self[addr]);
            match self[addr] {
                LIS => cells_left += 2,
                (Comp | Set | Tup, len) => cells_left += len,
                _ => (),
            }
            addr += 1;
        }
    }

    /// Clone a term, inlining bound variables and giving each unbound
    /// variable a fresh one. `ref_map` maps a variable to its fresh one, and
    /// may be shared between calls to keep variables shared between terms.
    fn clone_term(&mut self, addr: usize, ref_map: &mut HashMap<usize, usize>) {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, value)) = walk.next_cell(self) {
            if tag == Var {
                if let Some(var_id) = ref_map.get(&value) {
                    self.heap_push((tag, *var_id));
                } else {
                    let var_id = self.set_var(None);
                    ref_map.insert(value, var_id);
                }
            } else {
                self.heap_push((tag, value));
            }
        }
    }

    /// As [`Self::clone_term`], reading the term from `other`.
    fn clone_term_from_other(
        &mut self,
        other: &impl Heap,
        addr: usize,
        ref_map: &mut HashMap<usize, usize>,
    ) {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, value)) = walk.next_cell(other) {
            if tag == Var {
                if let Some(var_id) = ref_map.get(&value) {
                    self.heap_push((tag, *var_id));
                } else {
                    let var_id = self.set_var(None);
                    ref_map.insert(value, var_id);
                }
            } else {
                self.heap_push((tag, value));
            }
        }
    }
}

impl<H: Heap> TermCopy for H {}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/copy.rs"]
mod tests;

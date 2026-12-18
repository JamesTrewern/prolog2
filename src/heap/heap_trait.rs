//! [`Heap`]: cell storage and variable bindings.
//!
//! Implemented by the program heap and by `QueryHeap`, so the code that reads
//! and builds terms (`term_utils`, the parser's encoder, `resolution::build`)
//! works on either. It covers pushing cells, creating, binding and
//! dereferencing variables, and truncating back to a `HeapPoint`.

use super::{Cell, HeapPoint, Tag::*};
use crate::bindings::{
    VarBind::{self, *},
    VarReg,
};
use std::ops::{Index, IndexMut, Range, RangeFrom};

/// Core trait for heap storage.
///
/// Implemented by both the static program heap (`Vec<Cell>`) and the
/// query-time [`super::query_heap::QueryHeap`]. Provides cell access and
/// variable bindings; reading and building whole terms is in
/// [`term_utils`](crate::term_utils).
pub trait Heap:
    Sized
    + IndexMut<usize, Output = Cell>
    + Index<Range<usize>, Output = [Cell]>
    + Index<RangeFrom<usize>>
{
    /// How much of the heap is in use, for [`Self::truncate`] to return to.
    fn heap_point(&self) -> HeapPoint;

    /// Drop everything added since `heap_point` was taken.
    fn truncate(&mut self, heap_point: HeapPoint);

    /// Which heap this is, for naming its variables: a variable id means
    /// nothing outside the heap that created it. `usize::MAX` for a heap
    /// whose variables are never named.
    fn id(&self) -> usize {
        usize::MAX
    }

    /// Unbind each variable in `bound_vars`.
    fn unbind(&mut self, bound_vars: &[usize]);

    /// Bind variable `var_id` to `binding`.
    fn bind(&mut self, var_id: usize, binding: VarBind);

    fn heap_push(&mut self, cell: Cell) -> usize;

    fn heap_len(&self) -> usize;

    fn set_var(&mut self, var_id: Option<usize>) -> usize;

    /// Return VarBind for a given var_id
    /// If var_id unbound return Unbound
    /// If var_id bound follow binding chains
    /// Return either last unbound var as Var(var_id)
    /// Or return Addr(addr)
    fn var_deref(&self, var_id: usize) -> VarBind;

    /// What register `reg` stands for: its address, or whatever its
    /// variable dereferences to. `None` if the register is unbound.
    fn reg_deref(&self, reg: VarReg) -> Option<VarBind> {
        match reg.binding()? {
            VarId(var_id) => Some(self.var_deref(var_id)),
            bound @ Addr(_) => Some(bound),
        }
    }

    fn deref_cell(&self, addr: usize) -> Cell {
        if let (Var, var_id) = self[addr] {
            match self.var_deref(var_id) {
                VarId(var_id) => (Var, var_id),
                Addr(addr) => self[addr],
            }
        } else {
            self[addr]
        }
    }

    /// Is `addr` a program cell? Only those have parsed `Arg` names.
    fn is_prog_addr(&self, _addr: usize) -> bool {
        true
    }

    fn set_const(&mut self, id: usize) -> usize {
        let h = self.heap_len();
        self.heap_push((Con, id));
        h
    }
}

#[cfg(test)]
#[path = "../../unit_tests/heap/heap_trait.rs"]
mod test;

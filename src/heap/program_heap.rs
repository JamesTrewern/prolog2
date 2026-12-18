//! The program heap: the cells of the loaded clauses.
//!
//! A plain `Vec<Cell>`, written by the parser while a program loads and
//! read-only during a query. It has no variables: a clause's variables are `Arg`
//! cells, so the binding methods of `Heap` are unreachable here. Every
//! `QueryHeap` reads it as the low part of its address space.

use super::{Cell, Heap, HeapPoint};
use crate::bindings::VarBind;

/// Cells for the loaded program.
///
/// A [`QueryHeap`](super::QueryHeap) borrows these for its whole life and
/// addresses its own cells after them.
pub type ProgramHeap = Vec<Cell>;

impl Heap for ProgramHeap {
    /// A program heap has no variable registers, so the second value is 0.
    fn heap_point(&self) -> HeapPoint {
        (self.len(), 0)
    }

    fn truncate(&mut self, (cells_len, _): HeapPoint) {
        Vec::truncate(self, cells_len);
    }

    fn heap_push(&mut self, cell: Cell) -> usize {
        self.push(cell);
        self.len() - 1
    }

    fn heap_len(&self) -> usize {
        self.len()
    }

    fn set_var(&mut self, _: Option<usize>) -> usize {
        unreachable!("Shouldn't set var in program heap");
    }

    fn var_deref(&self, _: usize) -> VarBind {
        unreachable!("no vars to deref in program heap")
    }

    fn bind(&mut self, _: usize, _: VarBind) {
        unreachable!("Should not attempt to bind in program heap")
    }

    fn unbind(&mut self, _: &[usize]) {
        unreachable!("Should not attempt to unbind in program heap")
    }
}

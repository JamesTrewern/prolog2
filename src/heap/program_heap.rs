//! The static program heap: clause cells plus the program's symbol table.

use std::{
    ops::{Deref, Index, IndexMut, Range, RangeFrom},
    sync::Arc,
};

use super::{Cell, Heap, HeapPoint, SymbolDB};
use crate::substitution::VarBind;

/// Cells for the loaded program, and the [`SymbolDB`] they are interpreted
/// against.
///
/// The two belong together: a `Con` cell's value means nothing without the
/// table that maps it back to a name, so a program heap and its symbols have
/// the same lifetime and the same owner. Keeping the table here rather than in
/// a global static is what lets two engines coexist in one process -- symbol
/// IDs, string literal indices and query heap IDs are all private to one
/// program.
///
/// A [`QueryHeap`](super::QueryHeap) borrows this immutably for its whole
/// life and reaches the table through [`Heap::symbols`]. That the symbol
/// methods take `&self` is therefore load-bearing: a goal being parsed into a
/// query heap must be able to intern constants with only a shared reference
/// to the program.
///
/// Variable names are split between the two. Clause `Arg`s are named in the
/// symbol table, by cell address at parse time. Query variables are named by their owning
/// query heap, because a register id means nothing outside the heap that
/// issued it -- which is why neither needs a heap identifier to disambiguate
/// it.
pub struct ProgramHeap {
    cells: Vec<Cell>,
    symbols: SymbolDB,
}

impl Default for ProgramHeap {
    fn default() -> Self {
        Self::new()
    }
}

impl ProgramHeap {
    /// An empty program heap with a freshly preloaded symbol table.
    pub fn new() -> Self {
        ProgramHeap {
            cells: Vec::new(),
            symbols: SymbolDB::new(),
        }
    }

    /// Build a program heap over existing cells. Mostly useful in tests.
    pub fn from_cells(cells: Vec<Cell>) -> Self {
        ProgramHeap {
            cells,
            ..Self::new()
        }
    }

    pub(crate) fn cells(&self) -> &[Cell] {
        &self.cells
    }

    /// Append cells wholesale. Callers relocating addresses must account for
    /// the length before the call.
    pub(crate) fn extend_from_slice(&mut self, cells: &[Cell]) {
        self.cells.extend_from_slice(cells);
    }
}

/// Read-only slice access, so `len`, `iter` and friends work as they did when
/// the program heap was a bare `Vec<Cell>`.
impl Deref for ProgramHeap {
    type Target = [Cell];

    fn deref(&self) -> &[Cell] {
        &self.cells
    }
}

impl Heap for ProgramHeap {
    /// A program heap has no variable registers, so the second value is 0.
    fn heap_point(&self) -> HeapPoint {
        (self.cells.len(), 0)
    }

    fn truncate(&mut self, (cells_len, _): HeapPoint) {
        self.cells.truncate(cells_len);
    }

    fn symbols(&self) -> &SymbolDB {
        &self.symbols
    }

    fn arg_symbol(&self, addr: usize) -> Option<Arc<str>> {
        self.symbols.arg_symbol(addr)
    }

    fn set_arg_symbol(&mut self, addr: usize, symbol: Arc<str>) {
        self.symbols.set_arg_symbol(addr, symbol);
    }

    fn heap_push(&mut self, cell: Cell) -> usize {
        self.cells.push(cell);
        self.cells.len() - 1
    }

    fn heap_len(&self) -> usize {
        self.cells.len()
    }

    fn heap_last(&mut self) -> &mut Cell {
        self.cells.last_mut().unwrap()
    }

    fn set_var(&mut self, _: Option<usize>) -> usize {
        unreachable!("Shouldn't set var in program heap");
    }

    fn bound(&self, _var_id: usize) -> Option<VarBind> {
        unreachable!("Should not consult program heap for variable binding")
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

impl Index<usize> for ProgramHeap {
    type Output = Cell;

    fn index(&self, index: usize) -> &Cell {
        &self.cells[index]
    }
}

impl IndexMut<usize> for ProgramHeap {
    fn index_mut(&mut self, index: usize) -> &mut Cell {
        &mut self.cells[index]
    }
}

impl Index<Range<usize>> for ProgramHeap {
    type Output = [Cell];

    fn index(&self, index: Range<usize>) -> &[Cell] {
        &self.cells[index]
    }
}

impl Index<RangeFrom<usize>> for ProgramHeap {
    type Output = [Cell];

    fn index(&self, index: RangeFrom<usize>) -> &[Cell] {
        &self.cells[index]
    }
}

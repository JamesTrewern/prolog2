use super::{Cell, Heap, Tag::*};
use crate::bindings::{
    VarBind::{self, *},
    VarReg,
};
use std::{
    ops::{Index, IndexMut, Range, RangeFrom},
    sync::atomic::{AtomicUsize, Ordering},
};

/// The id the next heap takes, see [`Heap::get_id`].
static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

/// (Heap cells length, Variable registers length)
pub type HeapPoint = (usize, usize);

/// Working heap for proof search.
///
/// Wraps a shared read-only program heap (`&[Cell]`) and an
/// owned mutable cell buffer for query-time allocations. Supports
/// branching via an optional parent pointer for backtracking.
pub struct QueryHeap<'a> {
    pub(crate) cells: Vec<Cell>,
    prog_cells: &'a [Cell],
    /// The cells of the heap this one was branched from, read-only.
    root: Option<&'a [Cell]>,
    pub(crate) var_regs: Vec<VarReg>, //Reference binding registers
    /// Keys this heap's variable names in the `SymbolDB`.
    id: usize,
}

impl<'a> QueryHeap<'a> {
    pub fn new(prog_cells: &'a [Cell], root: Option<&'a [Cell]>) -> QueryHeap<'a> {
        QueryHeap {
            cells: Vec::new(),
            prog_cells,
            root,
            var_regs: Vec::new(),
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        }
    }

    /// A heap over no program cells, so its own addresses start at zero.
    ///
    /// For scratch heaps whose cells are later relocated into another heap:
    /// addresses that begin at zero need no program-length offset unwound at
    /// the point of the move.
    pub(crate) fn detached() -> QueryHeap<'a> {
        QueryHeap {
            cells: Vec::new(),
            prog_cells: &[],
            root: None,
            var_regs: Vec::new(),
            id: usize::MAX,
        }
    }

    /// `count` heaps that read this one's cells but write their own, with no
    /// variable registers of their own.
    ///
    /// **Every term a branch reads from this heap must be ground.** A `Var`
    /// cell would dereference against an empty register table, which panics
    /// rather than reading a stale binding. Callers ground what they want
    /// read first, which is cheaper than copying the registers into every
    /// branch -- so this is the right branch when the work is read-only
    /// against finished terms, as testing a grounded hypothesis against the
    /// negative examples is.
    ///
    /// Because the registers start empty, the branch's variable ids do not
    /// correspond to this heap's: its id 0 is a different variable. It
    /// therefore does not inherit variable names either -- see
    /// [`Self::branch_inherit`] for the case that does.
    ///
    /// Nothing has to be undone afterwards. A branch cannot write this
    /// heap's cells (`IndexMut` refuses them) and binds only registers it
    /// created, so dropping it leaves this heap exactly as it was.
    ///
    /// Borrows `self` for as long as the branches live, so this heap cannot
    /// allocate while they exist -- which is exactly the invariant their
    /// addresses depend on.
    pub fn branch_ground<'b>(&'b self, count: usize) -> Vec<QueryHeap<'b>> {
        self.branches(count, false)
    }

    /// `count` heaps that inherit this one's bindings and variable names.
    ///
    /// Each clones the variable registers, so a branch can read any term
    /// this heap holds, bound or not, and bind those variables for itself
    /// without the others or this heap seeing it. That is what a nested
    /// sub-proof needs: one goal explored several ways, or explored once and
    /// then discarded.
    ///
    /// Cloning the registers keeps the branch's variable ids equal to this
    /// heap's, so the inherited names stay correct and a variable parsed as
    /// `X` still prints as `X` inside the branch. New variables the branch
    /// creates sit above the inherited range and are named, or not, locally.
    ///
    /// Costs a register vector per branch, where [`Self::branch_ground`]
    /// costs nothing; prefer that one when the terms are already ground.
    ///
    /// # Panics
    ///
    /// If this heap is itself a branch; neither branch kind nests.
    pub fn branch_inherit<'b>(&'b self, count: usize) -> Vec<QueryHeap<'b>> {
        self.branches(count, true)
    }

    /// Shared construction for the two branch kinds.
    ///
    /// # Panics
    ///
    /// If this heap is itself a branch. A branch holds exactly one ancestor's
    /// cells, so a branch of a branch would have two ranges to stitch
    /// together between the program heap and its own. Lifting this needs the
    /// `root` field to become a list of ancestors, and until it does, a
    /// sub-proof that itself wants a sub-proof -- `not(not(G))` -- cannot be
    /// built on these.
    fn branches<'b>(&'b self, count: usize, inherit: bool) -> Vec<QueryHeap<'b>> {
        assert!(
            self.root.is_none(),
            "branches do not nest: this heap is already a branch"
        );
        (0..count)
            .map(|_| QueryHeap {
                cells: Vec::new(),
                prog_cells: self.prog_cells,
                root: Some(&self.cells),
                var_regs: if inherit {
                    self.var_regs.clone()
                } else {
                    Vec::new()
                },
                // Inherited registers keep their ids, so the parent's names
                // apply; empty ones start again from 0 and must not.
                id: if inherit {
                    self.id
                } else {
                    NEXT_ID.fetch_add(1, Ordering::Relaxed)
                },
            })
            .collect()
    }

    /// Get heap point to truncate back to later upon backtracking
    pub fn heap_point(&self) -> HeapPoint {
        (self.cells.len(), self.var_regs.len())
    }

    /// Free memory no longer needed upon back tracking
    pub fn truncate(&mut self, (cells_len, var_regs_len): HeapPoint) {
        self.cells.truncate(cells_len);
        self.var_regs.truncate(var_regs_len);
    }

    /// Create new variable register and return ID without creating cell
    pub fn new_var(&mut self, value: VarReg) -> usize {
        let var_id = self.var_regs.len();
        self.var_regs.push(value);
        var_id
    }

    pub fn _print_var_regs(&self) {
        println!("Var Regs");
        println!("------------");
        for (i, var_reg) in self.var_regs.iter().enumerate() {
            match var_reg.get_bind() {
                Some(bind) => println!("{i:3}: {bind:?}"),
                None => println!("{i:3}: UNBOUND"),
            }
        }
        println!("------------");
    }
}

impl Heap for QueryHeap<'_> {
    fn heap_point(&self) -> HeapPoint {
        QueryHeap::heap_point(self)
    }

    fn truncate(&mut self, heap_point: HeapPoint) {
        QueryHeap::truncate(self, heap_point)
    }

    fn get_id(&self) -> usize {
        self.id
    }

    fn heap_push(&mut self, cell: Cell) -> usize {
        let i = self.heap_len();
        self.cells.push(cell);
        i
    }

    fn heap_len(&self) -> usize {
        self.prog_cells.len() + self.root.map_or(0, <[Cell]>::len) + self.cells.len()
    }

    fn prog_addr(&self, addr: usize) -> bool {
        addr < self.prog_cells.len()
    }

    fn heap_last(&mut self) -> &mut Cell {
        self.cells.last_mut().unwrap()
    }

    #[inline(always)]
    fn var_deref(&self, mut var_id: usize) -> VarBind {
        loop {
            if self.var_regs[var_id].var() {
                var_id = self.var_regs[var_id].value()
            } else {
                if self.var_regs[var_id].bound() {
                    return Addr(self.var_regs[var_id].0);
                } else {
                    return VarId(var_id);
                }
            }
        }
    }

    /// Bind variable of var_id
    /// @var_id: variable id/bindinging index
    /// @value: value to set in binding
    /// @var: is binding to another variable id or an address
    fn bind(&mut self, var_id: usize, binding: VarBind) {
        self.var_regs[var_id].bind(binding);
    }

    fn unbind(&mut self, bound_vars: &[usize]) {
        for var_id in bound_vars {
            self.var_regs[*var_id].unbind();
        }
    }

    /// Add variable cell to heap
    /// If using existing var_id simple push new cell return var_id
    /// If creating new var push unbound to var bindings array and return new index (var_id)
    fn set_var(&mut self, var_id: Option<usize>) -> usize {
        //If no address provided set addr to current heap len
        let var_id = var_id.unwrap_or({
            //Create new var id
            let var_id = self.var_regs.len();
            self.var_regs.push(VarReg::UNBOUND);
            var_id
        });

        self.heap_push((Var, var_id));
        var_id
    }

    fn bound(&self, var_id: usize) -> Option<VarBind> {
        self.var_regs[var_id].get_bind()
    }
}

impl Index<usize> for QueryHeap<'_> {
    type Output = Cell;

    fn index(&self, index: usize) -> &Self::Output {
        if index < self.prog_cells.len() {
            return &self.prog_cells[index];
        }
        let offset = index - self.prog_cells.len();
        match self.root {
            // Parent's cells, then our own after them
            Some(root) if offset < root.len() => &root[offset],
            Some(root) => &self.cells[offset - root.len()],
            None => &self.cells[offset],
        }
    }
}

impl IndexMut<usize> for QueryHeap<'_> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        if index < self.prog_cells.len() {
            unreachable!(
                "IndexMut: attempted mutable access to program heap cell at index {index}"
            );
        }
        let offset = index - self.prog_cells.len();
        let root_len = self.root.map_or(0, <[Cell]>::len);
        if offset < root_len {
            unreachable!("IndexMut: attempted mutable access to parent heap cell at index {index}");
        }
        &mut self.cells[offset - root_len]
    }
}

impl Index<Range<usize>> for QueryHeap<'_> {
    type Output = [Cell];

    fn index(&self, index: Range<usize>) -> &Self::Output {
        let len = self.prog_cells.len();

        if index.start < len && index.end <= len {
            &self.prog_cells[index]
        } else if index.start >= len && self.root.is_none() {
            &self.cells[index.start - len..index.end - len]
        } else {
            unreachable!("Index<Range>: range {index:?} spans the static program heap and mutable query cells")
        }
    }
}

impl Index<RangeFrom<usize>> for QueryHeap<'_> {
    type Output = [Cell];

    fn index(&self, mut index: RangeFrom<usize>) -> &Self::Output {
        assert!(
            index.start >= self.prog_cells.len(),
            "Can't Index with RangeFrom in program heap space"
        );
        assert!(
            self.root.is_none(),
            "Can't Index with RangeFrom on branched heap"
        );
        index.start -= self.prog_cells.len();
        &self.cells[index]
    }
}

#[cfg(test)]
#[path = "../../unit_tests/heap/query_heap.rs"]
mod tests;

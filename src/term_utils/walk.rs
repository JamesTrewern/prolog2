//! Cell-by-cell walks over a term, following bound variables.
//!
//! [`TermWalk`] yields each cell of a term in order, stepping into the term a
//! bound variable points to and back out. `SubWalk` walks one sub term of it,
//! and `DualWalk` walks two terms in step for unification. The rest of
//! `term_utils` and `resolution::build` are written on [`Walk::next_cell`].

use crate::bindings::{
    Substitution,
    VarBind::{self, *},
};

use super::TermInspect;
use crate::heap::{child_cells, Cell, Heap, Tag::*};
use smallvec::SmallVec;
use std::ops::{Deref, DerefMut};

type JumpStack = SmallVec<[(usize, usize); 3]>;
/// Stack for walking terms and saving indirection points
/// Each frame is `(current address, cells left to walk)`.
#[derive(Debug)]
pub struct TermWalk {
    stack: JumpStack,
}

/// A walk over one sub term of a [`TermWalk`], which leaves the parent
/// walk past that sub term when it ends.
pub struct SubWalk<'a> {
    parent_frame: &'a mut (usize, usize),
    sub_stack: JumpStack,
}

impl Deref for TermWalk {
    type Target = JumpStack;

    fn deref(&self) -> &Self::Target {
        &self.stack
    }
}

impl DerefMut for TermWalk {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.stack
    }
}

impl<'a> Deref for SubWalk<'a> {
    type Target = JumpStack;

    fn deref(&self) -> &Self::Target {
        &self.sub_stack
    }
}

impl<'a> DerefMut for SubWalk<'a> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.sub_stack
    }
}

/// The frame handling under [`Walk`]: a stack of `(address, cells left)`
/// frames, with a frame pushed for each bound variable followed.
pub trait WalkSteps: Sized + DerefMut<Target = JumpStack> {
    fn increment_cells_left(&mut self, inc: usize) {
        unsafe { self.last_mut().unwrap_unchecked().1 += inc }
    }

    /// Add a frame to walk term from de reference
    /// Expects the jump_addr will be consumed
    fn add_jump_frame(&mut self, jump_addr: usize) {
        self.push((jump_addr + 1, 0));
    }

    /// Step past the elements of the compound term at `addr`, whose header
    /// was the last cell returned. An element may be longer than one cell.
    fn skip_elements(&mut self, heap: &impl Heap, addr: usize) {
        let (cells, elements) = (heap.term_len(addr) - 1, heap[addr].1);
        let top_frame = self
            .last_mut()
            .expect("a walk that returned a cell has a frame");
        top_frame.0 += cells;
        top_frame.1 -= elements;
    }

    /// The address of the next cell, popping every finished frame first.
    /// `None` once the stack is empty.
    fn next_addr(&mut self) -> Option<usize> {
        let mut frame = self.last_mut()?;
        loop {
            if frame.1 == 0 {
                self.pop();
                frame = self.last_mut()?;
            } else {
                break;
            }
        }
        let addr = frame.0;
        frame.1 -= 1;
        frame.0 += 1;
        Some(addr)
    }

    fn handle_var_bind(
        &mut self,
        var_bind: VarBind,
        heap: &impl Heap,
        addr: &mut usize,
        cell: &mut Cell,
    ) {
        match var_bind {
            VarId(var_id) => *cell = (Var, var_id),
            Addr(jump_addr) => {
                self.add_jump_frame(jump_addr);
                (*addr, *cell) = (jump_addr, heap[jump_addr])
            }
        }
    }

    fn handle_var(&mut self, heap: &impl Heap, addr: &mut usize, cell: &mut Cell) {
        if let (Var, var_id) = cell {
            match heap.var_deref(*var_id) {
                VarId(var_id) => cell.1 = var_id,
                Addr(jump_addr) => {
                    self.add_jump_frame(jump_addr);
                    (*addr, *cell) = (jump_addr, heap[jump_addr])
                }
            }
        }
    }

    fn handle_cell_increment(&mut self, cell: Cell) {
        self.increment_cells_left(child_cells(cell));
    }
}

/// As [`Walk::next_cell_with_addr`], reading an argument cell through
/// its binding in `sub`.
#[inline(always)]
fn next_cell_with_addr_arg_deref(
    walk: &mut impl WalkSteps,
    heap: &impl Heap,
    sub: &Substitution,
) -> Option<(usize, Cell)> {
    let mut addr = walk.next_addr()?;
    let mut cell = heap[addr];
    match cell {
        (Arg, arg_id) if let Some(var_bind) = sub.arg(arg_id) => {
            if let VarId(var_id) = var_bind {
                walk.handle_var_bind(heap.var_deref(var_id), heap, &mut addr, &mut cell);
            } else {
                walk.handle_var_bind(var_bind, heap, &mut addr, &mut cell);
            }
        }
        (Var, var_id) => {
            walk.handle_var_bind(heap.var_deref(var_id), heap, &mut addr, &mut cell);
        }
        _ => (),
    }

    walk.handle_cell_increment(cell);
    Some((addr, cell))
}

/// The stepping shared by [`TermWalk`] and `SubWalk`: each call gives the
/// next cell of the term, following bound variables.
pub trait Walk: WalkSteps {
    fn next_cell(&mut self, heap: &impl Heap) -> Option<Cell> {
        let mut addr = self.next_addr()?;
        let mut cell = heap[addr];
        self.handle_var(heap, &mut addr, &mut cell);
        self.handle_cell_increment(cell);
        Some(cell)
    }

    fn next_cell_with_addr(&mut self, heap: &impl Heap) -> Option<(usize, Cell)> {
        let mut addr = self.next_addr()?;
        let mut cell = heap[addr];
        self.handle_var(heap, &mut addr, &mut cell);
        self.handle_cell_increment(cell);
        Some((addr, cell))
    }
}

impl TermWalk {
    pub fn new(addr: usize) -> TermWalk {
        TermWalk {
            stack: SmallVec::from_buf_and_len([(addr, 1), (0, 0), (0, 0)], 1),
        }
    }

    //Create Sub walk from last provided address
    pub fn sub_walk<'a>(&'a mut self, heap: &impl Heap) -> SubWalk<'a> {
        // take top frame, undo last handle cell increment
        let parent_frame = self.last_mut().unwrap();
        let last_addr = parent_frame.0 - 1;
        parent_frame.1 -= child_cells(heap[last_addr]);

        let sub_stack = SmallVec::from_buf_and_len([(last_addr, 1), (0, 0), (0, 0)], 1);
        SubWalk {
            parent_frame,
            sub_stack,
        }
    }
}

impl WalkSteps for TermWalk {}
impl Walk for TermWalk {}

impl<'a> Walk for SubWalk<'a> {}

impl<'a> WalkSteps for SubWalk<'a> {
    fn next_addr(&mut self) -> Option<usize> {
        let mut frame = self.last_mut()?;
        loop {
            if frame.1 == 0 {
                let addr = frame.0;
                self.pop();
                match self.last_mut() {
                    Some(next_frame) => frame = next_frame,
                    None => {
                        self.parent_frame.0 = addr;
                        return None;
                    }
                }
            } else {
                break;
            }
        }
        let addr = frame.0;
        frame.1 -= 1;
        frame.0 += 1;
        Some(addr)
    }
}

/// Two walks stepped together, a cell from each: what unification reads
/// its two terms through.
pub(crate) struct DualWalk {
    pub(crate) walk1: TermWalk,
    pub(crate) walk2: TermWalk,
}

impl DualWalk {
    pub(crate) fn new(addr1: usize, addr2: usize) -> Self {
        Self {
            walk1: TermWalk::new(addr1),
            walk2: TermWalk::new(addr2),
        }
    }

    #[inline(always)]
    pub(crate) fn next_cells_with_addrs_arg_deref(
        &mut self,
        heap: &impl Heap,
        sub: &Substitution,
    ) -> Option<((usize, Cell), (usize, Cell))> {
        Some((
            next_cell_with_addr_arg_deref(&mut self.walk1, heap, sub)?,
            next_cell_with_addr_arg_deref(&mut self.walk2, heap, sub)?,
        ))
    }
}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/walk.rs"]
mod tests;

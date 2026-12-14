use super::{HeapPoint, Tag::*};
use crate::bindings::VarBind::{self, *};
use std::{
    ops::{Index, IndexMut, Range, RangeFrom},
    sync::Arc,
};

/// Tag discriminant for heap cells.
///
/// Each cell on the heap is a `(Tag, usize)` pair. The tag determines how
/// the `usize` value is interpreted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Tag {
    /// Query variable (self-referencing = unbound).
    Var,
    /// Clause variable (index into substitution).
    Arg,
    /// Compound: value is the arity (following cells are functor + arguments).
    Comp,
    /// Tuple.
    Tup,
    /// Set.
    Set,
    /// List cons cell: value points to head, next cell is tail.
    Lis,
    /// Empty list.
    ELis,
    /// Constant: value is a symbol ID from the `SymbolDB`.
    Con,
    /// Integer: value is the raw bits of an `isize`.
    Int,
    /// Float: value is the raw bits of an `fsize`.
    Flt,
    /// String literal: value is an index into `SymbolDB` strings.
    Stri,
    /// Anonymous variable: terms starting with '_' which unify with any term but don't bind
    AVar,
}

impl std::fmt::Display for Tag {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// A single heap cell: a `(Tag, value)` pair.
pub type Cell = (Tag, usize);

pub const LIS: Cell = (Lis, 0);
pub const EMPTY_LIS: Cell = (ELis, 0);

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

    /// The source name of variable register `var_id`, if it has one.
    fn var_name(&self, _var_id: usize) -> Option<Arc<str>> {
        None
    }

    /// Record the source name of variable register `var_id`.
    fn set_var_name(&mut self, _var_id: usize, _symbol: Arc<str>) {}

    /// Unbind each variable in `bound_vars`.
    fn unbind(&mut self, bound_vars: &[usize]);

    /// Bind variable `var_id` to `binding`.
    fn bind(&mut self, var_id: usize, binding: VarBind);

    fn heap_push(&mut self, cell: Cell) -> usize;

    fn heap_len(&self) -> usize;

    fn heap_last(&mut self) -> &mut Cell;

    fn set_var(&mut self, var_id: Option<usize>) -> usize;

    fn bound(&self, var_id: usize) -> Option<VarBind>;

    /// Return VarBind for a given var_id
    /// If var_id unbound return Unbound
    /// If var_id bound follow binding chains
    /// Return either last unbound var as Var(var_id)
    /// Or return Addr(addr)
    fn var_deref(&self, var_id: usize) -> VarBind;

    fn get_deref_cell(&self, addr: usize) -> Cell {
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
    fn prog_addr(&self, _addr: usize) -> bool {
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

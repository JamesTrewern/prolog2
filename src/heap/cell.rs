//! The heap [`Cell`]: a [`Tag`] and a value.
//!
//! Every term is a run of cells. The tag says what the value is: a symbol id, a
//! variable id, an arg id, a number's bits or a count of sub terms.
//! [`int_cell`], [`flt_cell`], [`int_value`] and [`flt_value`] convert numbers,
//! and [`child_cells`] gives how many cells follow a compound term's header.

use fsize::fsize;
use Tag::*;

/// Tag discriminant for heap cells.
///
/// Each cell on the heap is a `(Tag, usize)` pair. The tag determines how
/// the `usize` value is interpreted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Tag {
    /// Query variable: value is its id, an index into the heap's variable
    /// registers, which hold what it is bound to.
    Var,
    /// Clause variable: value is its id, an index into a substitution.
    Arg,
    /// Compound: value is the arity plus one, the count of cells that
    /// follow inline (functor, then arguments).
    Func,
    /// Tuple: value is the count of elements that follow inline.
    Tup,
    /// Set: value is the count of elements that follow inline.
    Set,
    /// List cons cell: value is 0; the head and the tail follow inline.
    Lis,
    /// Empty list.
    ELis,
    /// Constant: value is a symbol ID from the `SymbolDB`.
    Con,
    /// Integer: value is the bits of an `isize`. See [`int_cell`].
    Int,
    /// Float: value is the bits of an `fsize`. See [`flt_cell`].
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

/// The cell holding integer `value`.
pub fn int_cell(value: isize) -> Cell {
    (Int, value as usize)
}

/// The cell holding float `value`.
pub fn flt_cell(value: fsize) -> Cell {
    (Flt, value.to_bits() as usize)
}

/// The integer held in the value of an `Int` cell.
pub fn int_value(bits: usize) -> isize {
    bits as isize
}

/// The float held in the value of a `Flt` cell.
pub fn flt_value(bits: usize) -> fsize {
    fsize::from_bits(bits as _)
}

/// How many cells follow `cell` inline as its children: the functor and
/// arguments of a compound, the elements of a tuple or set, the head and
/// tail of a list.
pub fn child_cells(cell: Cell) -> usize {
    match cell {
        (Func | Tup | Set, len) => len,
        LIS => 2,
        _ => 0,
    }
}

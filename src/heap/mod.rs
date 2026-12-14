//! Heap memory management for terms.
//!
//! The heap stores Prolog terms as flat arrays of [`Cell`](crate::heap::Cell) values.
//! [`ProgramHeap`](crate::heap::ProgramHeap) holds the loaded program's cells, and
//! [`QueryHeap`](crate::heap::QueryHeap) borrows those cells and extends them with
//! mutable storage for proof search. The names behind the numeric IDs the cells
//! store are in the [`SymbolDB`](crate::app::SymbolDB), which is passed alongside a
//! heap wherever a term is read from text or printed.

mod heap_trait;
mod program_heap;
mod query_heap;
mod walk;

// Public: what a predicate function needs to read its goal and build a result.
// `HeapPoint` and `VarReg` are here because they appear in the signatures of
// public `QueryHeap` methods rather than because they are named directly.
pub use heap_trait::{Cell, Heap, Tag, EMPTY_LIS, LIS};
pub use program_heap::ProgramHeap;
pub use query_heap::{HeapPoint, QueryHeap};
pub use walk::{TermWalk, Walk};

// Internal: argument registers belong to clause resolution, and the paired
// walks to unification.
pub(crate) use walk::{DualWalk, SubWalk};

/// The program heap tests build against when they do not need one of their own.
///
/// A singleton, and deliberately so: a constant interned through one call has
/// to be readable through any other, which a fresh heap per call would break.
/// It holds no cells, so query-heap addresses still start at zero, and every
/// [`QueryHeap`] built on it still gets a distinct ID.
///
/// That the whole test binary can share this safely -- tests run on several
/// threads and intern concurrently -- is the property the per-program
/// [`SymbolDB`] exists to provide.
#[cfg(test)]
pub(crate) fn test_prog() -> &'static ProgramHeap {
    static PROG: std::sync::OnceLock<ProgramHeap> = std::sync::OnceLock::new();
    PROG.get_or_init(ProgramHeap::new)
}

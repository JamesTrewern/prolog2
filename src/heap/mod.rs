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

#[cfg(test)]
#[path = "../../unit_tests/heap/test_helpers.rs"]
mod test_helpers;

// Public: what a predicate function needs to read its goal and build a result.
// `HeapPoint` is here because it appears in the signatures of public
// `QueryHeap` methods rather than because it is named directly.
pub use heap_trait::{Cell, Heap, Tag, EMPTY_LIS, LIS};
pub use program_heap::ProgramHeap;
pub use query_heap::{HeapPoint, QueryHeap};

#[cfg(test)]
pub(crate) use test_helpers::test_prog;

//! Helpers shared by tests that need a heap.

use super::ProgramHeap;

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
pub(crate) fn test_prog() -> &'static ProgramHeap {
    static PROG: std::sync::OnceLock<ProgramHeap> = std::sync::OnceLock::new();
    PROG.get_or_init(ProgramHeap::new)
}

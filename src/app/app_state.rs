//! The state of an [`App`](super::App) that a proof reads but never changes.

use super::{ResolutionConfig, SymbolDB};
use crate::program::PredicateTable;

/// What a proof needs of the [`App`](super::App) besides the program heap:
/// the clauses, the symbol names and the resolution settings.
///
/// `Copy`, so it is passed by value wherever the three would have been
/// listed. The symbol table can still be added to through its own locks.
#[derive(Clone, Copy)]
pub struct AppState<'a> {
    pub predicate_table: &'a PredicateTable,
    pub symbols: &'a SymbolDB,
    pub config: ResolutionConfig,
}

impl<'a> AppState<'a> {
    pub fn new(
        predicate_table: &'a PredicateTable,
        symbols: &'a SymbolDB,
        config: ResolutionConfig,
    ) -> Self {
        Self {
            predicate_table,
            symbols,
            config,
        }
    }
}

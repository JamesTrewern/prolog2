//! The state of an [`App`](super::App) that a proof reads but never changes.

use super::{ResolutionConfig, SymbolDB};
use crate::program::Program;

/// What a proof needs of the [`App`](super::App) besides the program heap:
/// the clauses, the symbol names and the resolution settings.
///
/// `Copy`, so it is passed by value wherever the three would have been
/// listed. The symbol table can still be added to through its own locks.
#[derive(Clone, Copy)]
pub struct AppState<'a> {
    pub program: &'a Program,
    pub symbols: &'a SymbolDB,
    pub resolution_config: ResolutionConfig,
}

impl<'a> AppState<'a> {
    pub fn new(
        program: &'a Program,
        symbols: &'a SymbolDB,
        resolution_config: ResolutionConfig,
    ) -> Self {
        Self {
            program,
            symbols,
            resolution_config,
        }
    }
}

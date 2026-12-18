//! [`AppState`]: the parts of an [`App`](super::App) a proof reads.
//!
//! It bundles the program, the symbol table and the resolution settings.
//! `App::state` makes one, and it is passed by value to `Proof::prove` and on
//! to every predicate function.

use super::{ResolutionConfig, SymbolDB};
use crate::program::Program;

/// What a proof needs of the [`App`](super::App) besides the program heap:
/// the clauses, the symbol names and the resolution settings.
///
/// Passed by value. The symbol table can still be added to through its
/// own locks.
#[derive(Clone, Copy)]
pub struct AppState<'a> {
    pub(crate) program: &'a Program,
    pub symbols: &'a SymbolDB,
    pub resolution_config: ResolutionConfig,
}

impl<'a> AppState<'a> {
    pub(crate) fn new(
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

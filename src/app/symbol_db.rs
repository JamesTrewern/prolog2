//! Per-program symbol database.
//!
//! Constants and string literals are interned here. Heap cells store integer
//! IDs rather than strings; this module provides the mapping in both
//! directions.
//!
//! Clause `Arg`s are named here too, by the program address of the cell.
//! Query variables are named here as well, by register id together with
//! the id of the heap that created them, as a register id means nothing
//! outside that heap.
//!
//! A [`SymbolDB`] is owned by an [`App`](super::App) rather than living in a
//! global static, so two engines in one process keep separate symbol spaces.

use std::{
    collections::HashMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc, RwLock,
    },
};

/// Symbols interned at construction, at these fixed IDs.
///
/// `maths.rs` depends on the operator and function indices.
const KNOWN_SYMBOLS: &[&str] = &[
    "false",
    "true", // indices 0, 1
    "+",
    "-",
    "*",
    "/",
    "**", // indices 2-6
    "cos",
    "sin",
    "tan",
    "acos",
    "asin",
    "atan", // indices 7-12
    "log",
    "abs",
    "round",
    "sqrt",
    "to_degrees",
    "to_radians", // indices 13-18
];

/// Start of an invented symbol's name; its number follows.
const INVENTED_PREFIX: &str = "pred_";

#[derive(Default)]
struct Interned {
    symbols: Vec<Arc<str>>,
    indexes: HashMap<Arc<str>, usize>,
}

/// Symbol table for one program.
///
/// Maps between string representations and numeric IDs so the heap can work
/// entirely with `usize` values. Constants and string literals are stored
/// separately.
///
/// Every method takes `&self`: the interior locks mean a symbol can be
/// interned through a shared reference, which is what lets a
/// goal parser intern while the program is borrowed, while
/// parsing a goal, and lets branches on worker threads read names.
///
/// Guards are never handed out, only taken and dropped inside a method, so
/// no caller can hold a read lock across a write and deadlock the
/// non-reentrant `RwLock`.
pub struct SymbolDB {
    /// Interned constants, and a reverse index so interning is not a scan.
    consts: RwLock<Interned>,
    /// Interned string literals. Each text has one index, so two `Stri`
    /// cells are equal exactly when their values are.
    strings: RwLock<Interned>,
    /// Id the next invented symbol takes, or 0 before the first is invented.
    ///
    /// 0 can stand for "none" because the preloaded symbols hold the low ids.
    /// Invented ids start at the number of interned constants, so no
    /// constant may be interned after the first invention.
    next_inv: AtomicUsize,
    /// Source names of clause variables, keyed by the address of the `Arg`
    /// cell: `Arg` ids are clause-local, so only the cell's position
    /// identifies a variable within the program.
    arg_symbols: RwLock<HashMap<usize, Arc<str>>>,
    /// Source names of query variables, keyed by `(var_id, heap_id)`.
    var_symbols: RwLock<HashMap<(usize, usize), Arc<str>>>,
}

impl Default for SymbolDB {
    fn default() -> Self {
        Self::new()
    }
}

impl SymbolDB {
    /// A table holding only the preloaded symbols.
    pub fn new() -> Self {
        let preloaded = KNOWN_SYMBOLS.iter().map(|&symbol| Arc::<str>::from(symbol));

        let mut symbols = Vec::new();
        let mut indexes = HashMap::new();
        for symbol in preloaded {
            indexes.insert(symbol.clone(), symbols.len());
            symbols.push(symbol);
        }

        SymbolDB {
            consts: RwLock::new(Interned { symbols, indexes }),
            strings: RwLock::new(Interned::default()),
            next_inv: AtomicUsize::new(0),
            arg_symbols: RwLock::new(HashMap::new()),
            var_symbols: RwLock::new(HashMap::new()),
        }
    }

    /// Intern a constant, returning its ID. Idempotent.
    pub fn set_const(&self, symbol: impl Into<Arc<str>>) -> usize {
        let symbol: Arc<str> = symbol.into();
        if let Some(&id) = self.consts.read().unwrap().indexes.get(&symbol) {
            return id;
        }
        let Interned { symbols, indexes } = &mut *self.consts.write().unwrap();
        // Re-check: another thread may have interned it between the two locks.
        *indexes.entry(symbol.clone()).or_insert_with(|| {
            debug_assert_eq!(
                self.next_inv.load(Ordering::Relaxed),
                0,
                "interning {symbol:?} after a symbol was invented would reuse an invented id"
            );
            symbols.push(symbol);
            symbols.len() - 1
        })
    }

    /// The id of a new invented symbol.
    ///
    /// An invented symbol has no stored name: its id is past the interned
    /// constants, and [`Self::get_const`] writes its name out on request.
    pub fn next_inv(&self) -> usize {
        let mut current = self.next_inv.load(Ordering::Relaxed);
        loop {
            let id = match current {
                0 => self.consts.read().unwrap().symbols.len(),
                id => id,
            };
            match self.next_inv.compare_exchange_weak(
                current,
                id + 1,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return id,
                Err(changed) => current = changed,
            }
        }
    }

    pub fn get_const(&self, id: usize) -> Arc<str> {
        let symbols = &self.consts.read().unwrap().symbols;
        match symbols.get(id) {
            Some(symbol) => symbol.clone(),
            None => format!("{INVENTED_PREFIX}{}", id - symbols.len()).into(),
        }
    }

    /// The source name of the `Arg` cell at program address `addr`.
    pub fn arg_symbol(&self, addr: usize) -> Option<Arc<str>> {
        self.arg_symbols.read().unwrap().get(&addr).cloned()
    }

    /// Record the source name of the `Arg` cell at program address `addr`.
    pub fn set_arg_symbol(&self, addr: usize, symbol: impl Into<Arc<str>>) {
        self.arg_symbols
            .write()
            .unwrap()
            .insert(addr, symbol.into());
    }

    /// The source name of variable `var_id` of heap `heap_id`.
    pub fn var_symbol(&self, var_id: usize, heap_id: usize) -> Option<Arc<str>> {
        self.var_symbols
            .read()
            .unwrap()
            .get(&(var_id, heap_id))
            .cloned()
    }

    /// Record the source name of variable `var_id` of heap `heap_id`.
    pub fn set_var_symbol(&self, var_id: usize, heap_id: usize, symbol: impl Into<Arc<str>>) {
        self.var_symbols
            .write()
            .unwrap()
            .insert((var_id, heap_id), symbol.into());
    }

    pub fn get_string(&self, index: usize) -> Arc<str> {
        self.strings.read().unwrap().symbols[index].clone()
    }

    /// Intern a string literal, returning its index. Idempotent.
    pub fn set_string(&self, value: impl Into<Arc<str>>) -> usize {
        let value: Arc<str> = value.into();
        if let Some(&index) = self.strings.read().unwrap().indexes.get(&value) {
            return index;
        }
        let Interned { symbols, indexes } = &mut *self.strings.write().unwrap();
        *indexes.entry(value.clone()).or_insert_with(|| {
            symbols.push(value);
            symbols.len() - 1
        })
    }
}

#[cfg(test)]
#[path = "../../unit_tests/app/symbol_db.rs"]
mod tests;

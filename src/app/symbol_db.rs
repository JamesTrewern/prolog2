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
        RwLock,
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

/// Give `text` the lifetime of the table rather than of the lock guard it
/// was read through.
///
/// # Safety
///
/// `text` must be the contents of a `Box<str>` the table owns. Those are
/// never dropped or changed before the table is: [`Interned`] only appends
/// and [`Names`] keeps what it replaces. The text does not move when the
/// collection holding its box grows, so it stays valid for `'a`.
unsafe fn outlive_guard<'a>(_table: &'a SymbolDB, text: &str) -> &'a str {
    unsafe { &*(text as *const str) }
}

/// Names by key. A replaced name is kept, as it may still be borrowed.
struct Names<K> {
    current: HashMap<K, Box<str>>,
    replaced: Vec<Box<str>>,
}

impl<K: std::hash::Hash + Eq> Names<K> {
    fn new() -> Self {
        Names {
            current: HashMap::new(),
            replaced: Vec::new(),
        }
    }

    fn set(&mut self, key: K, symbol: Box<str>) {
        if let Some(old) = self.current.insert(key, symbol) {
            self.replaced.push(old);
        }
    }
}

/// Append only: an id is an index into `symbols`.
#[derive(Default)]
struct Interned {
    symbols: Vec<Box<str>>,
    indexes: HashMap<Box<str>, usize>,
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
/// non-reentrant `RwLock`. A name is handed out as a `&str` that lives as
/// long as the table, which holds because no name is ever dropped before
/// the table is.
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
    arg_symbols: RwLock<Names<usize>>,
    /// Source names of query variables, keyed by `(var_id, heap_id)`.
    var_symbols: RwLock<Names<(usize, usize)>>,
}

impl Default for SymbolDB {
    fn default() -> Self {
        Self::new()
    }
}

impl SymbolDB {
    /// A table holding only the preloaded symbols.
    pub fn new() -> Self {
        let preloaded = KNOWN_SYMBOLS.iter().map(|&symbol| <Box<str>>::from(symbol));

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
            arg_symbols: RwLock::new(Names::new()),
            var_symbols: RwLock::new(Names::new()),
        }
    }

    /// Intern a constant, returning its ID. Idempotent.
    pub fn insert_const(&self, symbol: impl Into<Box<str>>) -> usize {
        let symbol: Box<str> = symbol.into();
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
    /// constants, and printing names it by [`Self::invented_number`].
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

    /// The name of constant `id`, or `None` for an invented symbol, which
    /// has no stored name: see [`Self::invented_number`].
    pub fn const_symbol(&self, id: usize) -> Option<&str> {
        let consts = self.consts.read().unwrap();
        let symbol = consts.symbols.get(id)?;
        // SAFETY: the text of a box the table owns.
        Some(unsafe { outlive_guard(self, symbol) })
    }

    /// Which invented symbol `id` is, counting from 0, if it is one.
    pub fn invented_number(&self, id: usize) -> Option<usize> {
        id.checked_sub(self.consts.read().unwrap().symbols.len())
    }

    /// The source name of the `Arg` cell at program address `addr`.
    pub fn arg_symbol(&self, addr: usize) -> Option<&str> {
        let names = self.arg_symbols.read().unwrap();
        let symbol = names.current.get(&addr)?;
        // SAFETY: the text of a box the table owns.
        Some(unsafe { outlive_guard(self, symbol) })
    }

    /// Record the source name of the `Arg` cell at program address `addr`.
    pub fn set_arg_symbol(&self, addr: usize, symbol: impl Into<Box<str>>) {
        self.arg_symbols.write().unwrap().set(addr, symbol.into());
    }

    /// The source name of variable `var_id` of heap `heap_id`.
    pub fn var_symbol(&self, var_id: usize, heap_id: usize) -> Option<&str> {
        let names = self.var_symbols.read().unwrap();
        let symbol = names.current.get(&(var_id, heap_id))?;
        // SAFETY: the text of a box the table owns.
        Some(unsafe { outlive_guard(self, symbol) })
    }

    /// Record the source name of variable `var_id` of heap `heap_id`.
    pub fn set_var_symbol(&self, var_id: usize, heap_id: usize, symbol: impl Into<Box<str>>) {
        self.var_symbols
            .write()
            .unwrap()
            .set((var_id, heap_id), symbol.into());
    }

    pub fn string(&self, index: usize) -> &str {
        let strings = self.strings.read().unwrap();
        // SAFETY: the text of a box the table owns.
        unsafe { outlive_guard(self, &strings.symbols[index]) }
    }

    /// Intern a string literal, returning its index. Idempotent.
    pub fn insert_string(&self, value: impl Into<Box<str>>) -> usize {
        let value: Box<str> = value.into();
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

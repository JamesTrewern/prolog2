//! [`Term`]: the parsed form of a term.
//!
//! `build_tree` produces terms and [`Term::encode`] writes one onto a heap,
//! interning its constants and strings in the `SymbolDB` and mapping variable
//! names to `Arg` cells for a clause or `Var` cells for a query.

use crate::app::SymbolDB;
use std::collections::HashMap;

use self::{CompoundKind::*, Term::*};
use fsize::fsize;

use crate::heap::{flt_cell, int_cell, Heap, Tag, EMPTY_LIS, LIS};
/// The kinds of compound term that are a header followed by their sub
/// terms. A list is a [`Term::List`].
#[derive(Debug, PartialEq, Clone, Eq, PartialOrd, Ord)]
pub(crate) enum CompoundKind {
    Func,
    Tup,
    Set,
}

impl CompoundKind {
    fn tag(&self) -> Tag {
        match self {
            Self::Func => Tag::Func,
            Self::Tup => Tag::Tup,
            Self::Set => Tag::Set,
        }
    }
}

/// A parsed term. [`build_tree`](super::build_tree) produces these and
/// [`Term::encode`] writes one onto a heap.
#[derive(Debug, PartialEq, Clone, PartialOrd)]
pub(crate) enum Term {
    Compound(CompoundKind, Vec<Term>),
    List(Vec<Term>, Box<Term>),
    EmptyList,
    EmptySet,
    Constant(String),
    Variable(String),
    Int(isize),
    Float(fsize),
    Text(String),
    AnonVar,
}

impl Term {
    pub(super) fn parse_unit(token: &str) -> Option<Self> {
        let c = token.chars().next()?;
        match c {
            '\'' => Some(Constant(token[1..token.len() - 1].into())),
            '"' => Some(Text(token[1..token.len() - 1].into())),
            '_' => Some(AnonVar),
            c if c.is_lowercase() => Some(Constant(token.into())),
            c if c.is_uppercase() => Some(Variable(token.into())),
            c if c == '-' || c.is_numeric() => {
                if let Ok(num) = token.parse::<isize>() {
                    Some(Int(num))
                } else if let Ok(num) = token.parse::<fsize>() {
                    Some(Float(num))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Encode this term onto `heap` and return its address.
    pub(super) fn encode(
        self,
        heap: &mut impl Heap,
        var_values: &mut HashMap<String, usize>,
        query: bool,
        symbols: &SymbolDB,
    ) -> usize {
        let addr = heap.heap_len();
        self.encode_rec(heap, var_values, query, symbols);
        addr
    }

    pub(super) fn encode_rec(
        self,
        heap: &mut impl Heap,
        var_values: &mut HashMap<String, usize>,
        query: bool,
        symbols: &SymbolDB,
    ) {
        match self {
            List(head, tail) => encode_list(head, *tail, heap, var_values, query, symbols),
            Compound(kind, terms) => encode_compound(kind, terms, heap, var_values, query, symbols),
            EmptyList => _ = heap.heap_push(EMPTY_LIS),
            EmptySet => _ = heap.heap_push((Tag::Set, 0)),
            Constant(symbol) => {
                let id = symbols.insert_const(symbol.clone());
                heap.heap_push((Tag::Con, id));
            }
            Variable(symbol) => encode_var(symbol, heap, var_values, query, symbols),
            Int(value) => {
                heap.heap_push(int_cell(value));
            }
            Float(value) => {
                heap.heap_push(flt_cell(value));
            }
            Text(text) => {
                let str_id = symbols.insert_string(text.clone());
                heap.heap_push((Tag::Stri, str_id));
            }
            AnonVar => _ = heap.heap_push((Tag::AVar, 0)),
        }
    }

    pub(crate) fn extract_vars(&self, vars: &mut Vec<String>) {
        match self {
            List(head, tail) => {
                for term in head {
                    term.extract_vars(vars);
                }
                tail.extract_vars(vars);
            }
            Compound(_, terms) => {
                for term in terms {
                    term.extract_vars(vars);
                }
            }
            Variable(symbol) if !vars.contains(symbol) => {
                vars.push(symbol.clone());
            }
            _ => (),
        }
    }
}

fn encode_var(
    symbol: String,
    heap: &mut impl Heap,
    var_values: &mut HashMap<String, usize>,
    query: bool,
    symbols: &SymbolDB,
) {
    match var_values.get(&symbol) {
        // Seen already: reuse the variable register, which carries the name.
        Some(&var_id) if query => _ = heap.heap_push((Tag::Var, var_id)),
        // Seen already, but as a clause variable. `Arg` names are per cell,
        // so this occurrence needs naming as well as the first.
        Some(&arg) => {
            let addr = heap.heap_push((Tag::Arg, arg));
            if heap.is_prog_addr(addr) {
                symbols.set_arg_symbol(addr, symbol);
            }
        }
        None if query => {
            let var_id = heap.set_var(None);
            var_values.insert(symbol.clone(), var_id);
            symbols.set_var_symbol(var_id, heap.id(), symbol);
        }
        None => {
            let arg = var_values.len();
            var_values.insert(symbol.clone(), arg);
            let addr = heap.heap_push((Tag::Arg, arg));
            if heap.is_prog_addr(addr) {
                symbols.set_arg_symbol(addr, symbol);
            }
        }
    }
}

fn encode_compound(
    kind: CompoundKind,
    mut terms: Vec<Term>,
    heap: &mut impl Heap,
    var_values: &mut HashMap<String, usize>,
    query: bool,
    symbols: &SymbolDB,
) {
    if kind == Set {
        terms.sort_by(|a, b| a.partial_cmp(b).unwrap());
        terms.dedup();
    }
    heap.heap_push((kind.tag(), terms.len()));
    for term in terms {
        term.encode_rec(heap, var_values, query, symbols);
    }
}

fn encode_list(
    head: Vec<Term>,
    tail: Term,
    heap: &mut impl Heap,
    var_values: &mut HashMap<String, usize>,
    query: bool,
    symbols: &SymbolDB,
) {
    for term in head {
        heap.heap_push(LIS);
        term.encode_rec(heap, var_values, query, symbols);
    }
    tail.encode_rec(heap, var_values, query, symbols);
}

#[cfg(test)]
#[path = "../../unit_tests/parser/term.rs"]
mod tests;

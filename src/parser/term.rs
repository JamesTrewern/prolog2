use std::{collections::HashMap, mem};

use self::{Str::*, Term::*};
use fsize::fsize;

use crate::heap::{Heap, Tag, EMPTY_LIS, LIS};
#[derive(Debug, PartialEq, Clone, Eq, PartialOrd, Ord)]
pub(crate) enum Str {
    Comp,
    Tup,
    Set,
}

impl Str {
    fn tag(&self) -> Tag {
        match self {
            Self::Comp => Tag::Comp,
            Self::Tup => Tag::Tup,
            Self::Set => Tag::Set,
        }
    }
}

#[derive(Debug, PartialEq, Clone, PartialOrd)]
pub(crate) enum Term {
    Str(Str, Vec<Term>),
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

    /// Convenience wrapper function for encode, returns address of new term
    /// Helps to maintian old code
    pub(super) fn encode(
        self,
        heap: &mut impl Heap,
        var_values: &mut HashMap<String, usize>,
        query: bool,
    ) -> usize {
        let addr = heap.heap_len();
        self.encode_rec(heap, var_values, query);
        addr
    }

    pub(super) fn encode_rec(
        self,
        heap: &mut impl Heap,
        var_values: &mut HashMap<String, usize>,
        query: bool,
    ) {
        match self {
            List(head, tail) => encode_list(head, *tail, heap, var_values, query),
            Str(str_type, terms) => encode_struct(str_type, terms, heap, var_values, query),
            EmptyList => _ = heap.heap_push(EMPTY_LIS),
            EmptySet => _ = heap.heap_push((Tag::Set, 0)),
            Constant(symbol) => {
                let id = heap.symbols().set_const(symbol.clone());
                heap.heap_push((Tag::Con, id));
            }
            Variable(symbol) => encode_var(symbol, heap, var_values, query),
            Int(value) => {
                heap.heap_push((Tag::Int, unsafe { mem::transmute_copy(&value) }));
            }
            Float(value) => {
                heap.heap_push((Tag::Flt, unsafe { mem::transmute_copy(&value) }));
            }
            Text(text) => {
                let str_id = heap.symbols().set_string(text.clone());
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
            Str(_, terms) => {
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
) {
    match var_values.get(&symbol) {
        // Seen already: reuse the variable register, which carries the name.
        Some(&var_id) if query => _ = heap.heap_push((Tag::Var, var_id)),
        // Seen already, but as a clause variable. `Arg` names are per cell,
        // so this occurrence needs naming as well as the first.
        Some(&arg) => {
            let addr = heap.heap_push((Tag::Arg, arg));
            heap.set_arg_name(addr, symbol.into());
        }
        None if query => {
            let var_id = heap.set_var(None);
            var_values.insert(symbol.clone(), var_id);
            heap.set_var_name(var_id, symbol.into());
        }
        None => {
            let arg = var_values.len();
            var_values.insert(symbol.clone(), arg);
            // Widen the program's argument window before the cell lands, so
            // the assertion in `ProgramHeap::heap_push` holds as we compile.
            heap.observe_arg_count(arg + 1);
            let addr = heap.heap_push((Tag::Arg, arg));
            heap.set_arg_name(addr, symbol.into());
        }
    }
}

fn encode_struct(
    str_type: Str,
    mut terms: Vec<Term>,
    heap: &mut impl Heap,
    var_values: &mut HashMap<String, usize>,
    query: bool,
) {
    if str_type == Set {
        terms.sort_by(|a, b| a.partial_cmp(b).unwrap());
        terms.dedup();
    }
    heap.heap_push((str_type.tag(), terms.len()));
    for term in terms {
        term.encode_rec(heap, var_values, query);
    }
}

fn encode_list(
    head: Vec<Term>,
    tail: Term,
    heap: &mut impl Heap,
    var_values: &mut HashMap<String, usize>,
    query: bool,
) {
    for term in head {
        heap.heap_push(LIS);
        term.encode_rec(heap, var_values, query);
    }
    tail.encode_rec(heap, var_values, query);
}

#[cfg(test)]
#[path = "../../unit_tests/parser/term.rs"]
mod tests;

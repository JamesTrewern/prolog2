//! [`TermPrint`]: terms as text.
//!
//! Implemented for every `Heap`. [`TermPrint::term_string`] writes a term as
//! Prolog source, taking names from the `SymbolDB`. A variable with no source
//! name prints as `Ref_<id>`, an unnamed clause variable by position (`A`, `B`,
//! ...), and an invented predicate as `pred_<n>`.

use crate::app::SymbolDB;
use crate::bindings::VarBind::*;
use crate::heap::{flt_value, int_value, Heap, Tag::*};
use std::{borrow::Cow, fmt::Write};

/// Start of an invented symbol's name; its number follows.
pub(crate) const INVENTED_PREFIX: &str = "pred_";

/// Start of the name a query variable prints under when it has none of its
/// own; its id follows.
pub(crate) const UNNAMED_VAR_PREFIX: &str = "Ref_";

/// The name of constant `id`, written out if it is an invented symbol.
pub fn const_string(id: usize, symbols: &SymbolDB) -> Cow<'_, str> {
    match symbols.const_symbol(id) {
        Some(symbol) => Cow::Borrowed(symbol),
        None => {
            let number = symbols
                .invented_number(id)
                .expect("a constant with no name is an invented symbol");
            Cow::Owned(format!("{INVENTED_PREFIX}{number}"))
        }
    }
}

/// The term at an address as text, and the heap as a table for debugging.
pub trait TermPrint: Heap {
    fn term_string(&self, mut addr: usize, symbols: &SymbolDB) -> String {
        let mut buf = String::new();
        term_string_rec(self, &mut addr, &mut buf, symbols).unwrap();
        buf
    }

    /// The source name of variable `var_id`, or `Ref_<var_id>` without one.
    fn var_string(&self, var_id: usize, symbols: &SymbolDB) -> String {
        match symbols.var_symbol(var_id, self.id()) {
            Some(symbol) => symbol.to_string(),
            None => format!("{UNNAMED_VAR_PREFIX}{var_id}"),
        }
    }
}

impl<H: Heap> TermPrint for H {}

/// Positional name for an unnamed clause variable: `A`, `B`, ... `Z`, then
/// `A2` onwards.
///
/// Used for `Arg` cells in query space, such as those of a learned clause,
/// which have no parsed name.
pub(crate) fn arg_name(arg_id: usize) -> String {
    let letter = (b'A' + (arg_id % 26) as u8) as char;
    match arg_id / 26 {
        0 => letter.to_string(),
        n => format!("{letter}{}", n + 1),
    }
}

///Create a string from a list
fn list_string(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    write!(buf, "[")?;
    loop {
        *addr += 1;
        term_string_rec(heap, addr, buf, symbols)?;
        *addr += 1;
        match heap[*addr].0 {
            Lis => {
                write!(buf, ",")?;
            }
            ELis => break,
            _ => {
                write!(buf, "|")?;
                term_string_rec(heap, addr, buf, symbols)?;
                break;
            }
        }
    }
    write!(buf, "]")?;
    Ok(())
}

/// Write the `count` terms after `addr` between `open` and `close`,
/// separated by commas.
fn sequence_string(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
    (open, close): (char, char),
    count: usize,
) -> Result<(), std::fmt::Error> {
    buf.push(open);
    for i in 0..count {
        if i > 0 {
            buf.push(',');
        }
        *addr += 1;
        term_string_rec(heap, addr, buf, symbols)?;
    }
    buf.push(close);
    Ok(())
}

/// Append the text of the term at `addr` to `buf`, recursing into compound
/// terms. `addr` is left on the term's last cell.
fn term_string_rec(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    match heap[*addr].0 {
        Con => buf.write_str(&const_string(heap[*addr].1, symbols)),
        Func => {
            // The functor, then the arguments.
            let arity = heap[*addr].1 - 1;
            *addr += 1;
            term_string_rec(heap, addr, buf, symbols)?;
            sequence_string(heap, addr, buf, symbols, ('(', ')'), arity)
        }
        Lis => list_string(heap, addr, buf, symbols),
        ELis => write!(buf, "[]"),
        Arg => match heap
            .is_prog_addr(*addr)
            .then(|| symbols.arg_symbol(*addr))
            .flatten()
        {
            Some(symbol) => buf.write_str(symbol),
            None => buf.write_str(&arg_name(heap[*addr].1)),
        },
        Var => match heap.var_deref(heap[*addr].1) {
            Addr(mut bound_addr) => term_string_rec(heap, &mut bound_addr, buf, symbols),
            VarId(var_id) => buf.write_str(&heap.var_string(var_id, symbols)),
        },
        Int => {
            write!(buf, "{}", int_value(heap[*addr].1))
        }
        Flt => {
            write!(buf, "{}", flt_value(heap[*addr].1))
        }
        Tup => sequence_string(heap, addr, buf, symbols, ('(', ')'), heap[*addr].1),
        Set => sequence_string(heap, addr, buf, symbols, ('{', '}'), heap[*addr].1),
        Stri => write!(buf, "\"{}\"", symbols.string(heap[*addr].1)),
        AVar => write!(buf, "_"),
    }
}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/print.rs"]
mod tests;

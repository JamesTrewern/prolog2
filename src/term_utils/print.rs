//! Terms as text.

use crate::app::SymbolDB;
use crate::bindings::VarBind::*;
use crate::heap::{Heap, Tag::*};
use fsize::fsize;
use std::{borrow::Cow, fmt::Write, mem};

/// Start of an invented symbol's name; its number follows.
const INVENTED_PREFIX: &str = "pred_";

/// The name of constant `id`, written out if it is an invented symbol.
pub fn const_string(id: usize, symbols: &SymbolDB) -> Cow<'_, str> {
    match symbols.get_const(id) {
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
        match symbols.var_symbol(var_id, self.get_id()) {
            Some(symbol) => symbol.to_string(),
            None => format!("Ref_{var_id}"),
        }
    }

    ///Debug function for printing formatted string of current heap state
    fn _print_heap(&self, symbols: &SymbolDB) {
        self._print_heap_from(0, symbols);
    }

    ///Debug function for printing formatted string of current heap state
    fn _print_heap_from(&self, from: usize, symbols: &SymbolDB) {
        let w = 6;
        for i in from..self.heap_len() {
            let (tag, value) = self[i];
            match tag {
                Con => {
                    println!("[{i:3}]|{tag:w$}|{:w$}|", const_string(value, symbols))
                }
                Lis => println!("[{i:3}]|{tag:w$}|{value:w$}|"),
                ELis => println!("[{i:3}]|{tag:w$}|{:w$}|", "[]"),
                Var | Arg => {
                    println!(
                        "[{i:3}]|{tag:w$?}|{value:w$}|:({})",
                        self.term_string(i, symbols)
                    )
                }
                Int => {
                    let value: isize = unsafe { mem::transmute_copy(&value) };
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Flt => {
                    let value: fsize = unsafe { mem::transmute_copy(&value) };
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Tup => println!("[{i:3}]| Tup |{value:w$}| {}", self.term_string(i, symbols)),
                Set => println!("[{i:3}]| Set |{value:w$}| {}", self.term_string(i, symbols)),
                Stri => println!(
                    "[{i:3}]|Stri |{value:w$}| \"{}\"",
                    symbols.get_string(value)
                ),
                _ => println!("[{i:3}]|{tag:w$?}|{value:w$}|"),
            };
            println!("{:-<w$}--------{:-<w$}", "", "");
        }
    }
}

impl<H: Heap> TermPrint for H {}

/// Positional name for an unnamed clause variable: `A`, `B`, ... `Z`, then
/// `A2` onwards.
///
/// Needs no storage, because an `Arg` id is clause-local and so the name is a
/// pure function of it. Used for `Arg` cells in query space, which have no
/// parsed name to recover: a clause learned during a proof was built from a
/// meta rule's template rather than written down by anyone, and a clause
/// copied out of program space is read through the program heap's own names.
///
/// `MAX_ARG` is 64, so the suffix never passes 3.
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

///Create a string for a compound structure
fn comp_string(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    let len = heap[*addr].1;
    *addr += 1;
    term_string_rec(heap, addr, buf, symbols)?;
    write!(buf, "(")?;
    for _ in 1..len {
        *addr += 1;
        term_string_rec(heap, addr, buf, symbols)?;
        write!(buf, ",")?;
    }

    buf.pop();
    write!(buf, ")")?;
    Ok(())
}

///Create a string for a tuple
fn tuple_string(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    let len = heap[*addr].1;
    write!(buf, "(")?;
    for _ in 0..len {
        *addr += 1;
        term_string_rec(heap, addr, buf, symbols)?;
        write!(buf, ",")?;
    }

    buf.pop();
    write!(buf, ")")?;
    Ok(())
}

///Create a string for a set
fn set_string(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    let len = heap[*addr].1;
    if len == 0 {
        buf.write_str("{}")?;
        return Ok(());
    }

    buf.write_str("{")?;
    for _ in 0..len {
        *addr += 1;
        term_string_rec(heap, addr, buf, symbols)?;
        buf.write_str(",")?;
    }
    buf.pop();
    buf.write_str("}")?;
    Ok(())
}

/// Create String to represent cell, can be recursively used to format complex structures or list
fn term_string_rec(
    heap: &impl Heap,
    addr: &mut usize,
    buf: &mut String,
    symbols: &SymbolDB,
) -> Result<(), std::fmt::Error> {
    // println!("[{addr}]:{:?}", heap[addr]);
    match heap[*addr].0 {
        Con => buf.write_str(&const_string(heap[*addr].1, symbols)),
        Comp => comp_string(heap, addr, buf, symbols),
        Lis => list_string(heap, addr, buf, symbols),
        ELis => write!(buf, "[]"),
        Arg => match heap
            .prog_addr(*addr)
            .then(|| symbols.arg_symbol(*addr))
            .flatten()
        {
            Some(symbol) => buf.write_str(symbol),
            None => buf.write_str(&arg_name(heap[*addr].1)),
        },
        Var => match heap.var_deref(heap[*addr].1) {
            Addr(mut ref_addr) => term_string_rec(heap, &mut ref_addr, buf, symbols),
            VarId(var_id) => buf.write_str(&heap.var_string(var_id, symbols)),
        },
        Int => {
            let value: isize = unsafe { mem::transmute_copy(&heap[*addr].1) };
            write!(buf, "{value}")
        }
        Flt => {
            let value: fsize = unsafe { mem::transmute_copy(&heap[*addr].1) };
            write!(buf, "{value}")
        }
        Tup => tuple_string(heap, addr, buf, symbols),
        Set => set_string(heap, addr, buf, symbols),
        Stri => write!(buf, "\"{}\"", symbols.get_string(heap[*addr].1)),
        AVar => write!(buf, "_"),
    }
}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/print.rs"]
mod tests;

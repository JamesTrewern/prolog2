//! [`TermInspect`]: reading the shape of a term: its symbol and arity, its sub
//! term addresses, its length and its variables.
//!
//! Implemented for every `Heap`. `resolution::step` reads a goal's predicate
//! with [`TermInspect::symbol_arity`] and splits a conjunction with
//! [`TermInspect::sequence_args`].

use super::{TermWalk, Walk};
use crate::bindings::VarBind::*;
use crate::heap::{child_cells, Heap, Tag::*};

/// Questions about the term at an address.
pub trait TermInspect: Heap {
    fn contains_args(&self, addr: usize) -> bool {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, _)) = walk.next_cell(self) {
            if tag == Arg {
                return true;
            }
        }
        false
    }

    /// The distinct ids in the term at `addr`: of its `Arg` cells if `args`,
    /// of its `Var` cells otherwise.
    fn term_vars(&self, addr: usize, args: bool) -> Vec<usize> {
        let mut walk = TermWalk::new(addr);
        let mut vars = Vec::new();
        while let Some((tag, value)) = walk.next_cell(self) {
            if ((!args && tag == Var) || (args && tag == Arg)) && !vars.contains(&value) {
                vars.push(value);
            }
        }
        vars
    }

    /// Whether the term at `addr` contains an unbound variable.
    fn term_has_var(&self, addr: usize) -> bool {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, _)) = walk.next_cell(self) {
            if tag == Var {
                return true;
            }
        }
        false
    }

    ///Get the symbol id and arity of functor structure (Func)
    fn symbol_arity(&self, addr: usize) -> (usize, usize) {
        if let (Func, arity) = self[addr] {
            let mut functor = self[addr + 1];
            if functor.0 == Var {
                let Addr(addr) = self.var_deref(functor.1) else {
                    return (0, arity - 1);
                };
                functor = self[addr];
            }
            match functor {
                (Arg, _) => (0, arity - 1),
                (Con, id) => (id, arity - 1),
                _ => unreachable!("symbol_arity: functor cell is not a constant or variable"),
            }
        } else if let (Con, symbol) = self[addr] {
            (symbol, 0)
        } else {
            unreachable!(
                "symbol_arity: expected functor structure or constant at {addr}, got {:?}",
                self[addr]
            )
        }
    }

    fn pred_var(&self, addr: usize) -> Option<usize> {
        if self[addr].0 != Func {
            return None;
        }
        let (Var, var_id) = self[addr + 1] else {
            return None;
        };
        match self.var_deref(var_id) {
            VarId(var_id) => Some(var_id),
            Addr(_) => None,
        }
    }

    /// The sub term addresses of the sequence (`Func`, `Tup` or `Set`) at
    /// `addr`, a `Func`'s functor included.
    fn sequence_args(&self, mut addr: usize) -> Vec<usize> {
        let len = self[addr].1;
        let mut args = Vec::with_capacity(len);
        addr += 1;
        for _ in 0..len {
            args.push(addr);
            addr += self.term_len(addr);
        }
        args
    }

    /// Find length of term on heap, ignoring dereference jumps.
    /// This length can be used to skip over subterms
    fn term_len(&self, mut addr: usize) -> usize {
        let mut term_len = 0;
        let mut cells_left = 1;
        while cells_left > 0 {
            cells_left += child_cells(self[addr]);
            cells_left -= 1;
            term_len += 1;
            addr += 1;
        }
        term_len
    }
}

impl<H: Heap> TermInspect for H {}

#[cfg(test)]
#[path = "../../unit_tests/term_utils/inspect.rs"]
mod tests;

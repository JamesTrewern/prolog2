//! Reading the shape of a term: its functor, arguments, length and variables.

use super::{TermWalk, Walk};
use crate::bindings::VarBind::*;
use crate::heap::{Heap, Tag::*, LIS};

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

    /// Collect all Ref or Arg ids in term
    /// @ args: true -> collect args, false -> collect refss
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

    ///Get the symbol id and arity of functor structure (Comp)
    fn symbol_arity(&self, addr: usize) -> (usize, usize) {
        if let (Comp, arity) = self[addr] {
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
                _ => unreachable!("str_symbol_arity: functor cell is not a constant or variable"),
            }
        } else if let (Con, symbol) = self[addr] {
            (symbol, 0)
        } else {
            unreachable!(
                "str_symbol_arity: expected structure or constant at {addr}, got {:?}",
                self[addr]
            )
        }
    }

    fn pred_var(&self, addr: usize) -> Option<usize> {
        if self[addr].0 != Comp {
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

    /// Given address to a str cell create an operator over the sub terms addresses, including functor/predicate
    fn str_args(&self, mut addr: usize) -> Vec<usize> {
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
            match self[addr] {
                (Comp | Tup | Set, len) => cells_left += len,
                LIS => cells_left += 2,
                _ => (),
            }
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

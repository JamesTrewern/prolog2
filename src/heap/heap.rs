use super::{
    HeapPoint, SymbolDB,
    Tag::*,
    TermWalk,
    VarBind::{self, *},
    Walk,
};
use std::{
    collections::HashMap,
    fmt::Write,
    mem,
    ops::{Index, IndexMut, Range, RangeFrom},
    sync::Arc,
};

use fsize::fsize;
/// Tag discriminant for heap cells.
///
/// Each cell on the heap is a `(Tag, usize)` pair. The tag determines how
/// the `usize` value is interpreted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Tag {
    /// Query variable (self-referencing = unbound).
    Var,
    /// Clause variable (index into substitution).
    Arg,
    /// Compound: value is the arity (following cells are functor + arguments).
    Comp,
    /// Tuple.
    Tup,
    /// Set.
    Set,
    /// List cons cell: value points to head, next cell is tail.
    Lis,
    /// Empty list.
    ELis,
    /// Constant: value is a symbol ID from the [`super::symbol_db::SymbolDB`].
    Con,
    /// Integer: value is the raw bits of an `isize`.
    Int,
    /// Float: value is the raw bits of an `fsize`.
    Flt,
    /// String literal: value is an index into [`super::symbol_db::SymbolDB`] strings.
    Stri,
    /// Anonymous variable: terms starting with '_' which unify with any term but don't bind
    AVar,
}

impl std::fmt::Display for Tag {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// A single heap cell: a `(Tag, value)` pair.
pub type Cell = (Tag, usize);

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

pub const LIS: Cell = (Lis, 0);
pub const EMPTY_LIS: Cell = (ELis, 0);

/// Core trait for heap storage.
///
/// Implemented by both the static program heap (`Vec<Cell>`) and the
/// query-time [`super::query_heap::QueryHeap`]. Provides cell access,
/// term construction, dereferencing, and display.
pub trait Heap:
    Sized
    + IndexMut<usize, Output = Cell>
    + Index<Range<usize>, Output = [Cell]>
    + Index<RangeFrom<usize>>
{
    /// How much of the heap is in use, for [`Self::truncate`] to return to.
    fn heap_point(&self) -> HeapPoint;

    /// Drop everything added since `heap_point` was taken.
    fn truncate(&mut self, heap_point: HeapPoint);

    /// The symbol table these cells are interpreted against.
    ///
    /// Every heap can reach one: the program heap owns it, and a query heap
    /// forwards to the program it borrows. This is why naming a constant or
    /// a variable needs no extra parameter anywhere -- any code holding a
    /// heap already holds its symbols.
    fn symbols(&self) -> &SymbolDB;

    /// The source name of the `Arg` cell at `addr`, if it has one.
    ///
    /// `Arg` ids are clause-local, so a name belongs to an address rather
    /// than to an id: the same id in two clauses is two different variables.
    /// Only the program heap records these, from parsing; an `Arg` in query
    /// space gets a positional name instead: `A`, `B`, ... `Z`, `A2`.
    fn arg_name(&self, _addr: usize) -> Option<Arc<str>> {
        None
    }

    /// The source name of variable register `var_id`, if it has one.
    fn var_name(&self, _var_id: usize) -> Option<Arc<str>> {
        None
    }

    /// Record the source name of the `Arg` cell at `addr`.
    fn set_arg_name(&mut self, _addr: usize, _symbol: Arc<str>) {}

    /// Record the source name of variable register `var_id`.
    fn set_var_name(&mut self, _var_id: usize, _symbol: Arc<str>) {}

    /// Report that a clause needing `count` argument registers has just been
    /// compiled into this heap.
    ///
    /// Only [`ProgramHeap`](super::ProgramHeap) keeps the figure; a query
    /// heap has no clause templates of its own, so it ignores this. See
    /// [`ProgramHeap::max_arg`](super::ProgramHeap::max_arg) for what the
    /// running maximum is used for.
    fn observe_arg_count(&mut self, _count: usize) {}

    /// Reset Ref cells affected by binding to self references
    /// @binding: List of (usize, usize) tuples representing heap indexes, left -> right
    fn unbind(&mut self, binding: &[usize]);

    /// Update address value of ref cells affected by binding
    /// @binding: List of (usize, usize) tuples representing heap indexes, left -> right
    fn bind(&mut self, var_id: usize, binding: VarBind);

    fn heap_push(&mut self, cell: Cell) -> usize;

    fn heap_len(&self) -> usize;

    fn heap_last(&mut self) -> &mut Cell;

    fn set_var(&mut self, var_id: Option<usize>) -> usize;

    fn bound(&self, var_id: usize) -> Option<VarBind>;

    /// Return VarBind for a given var_id
    /// If var_id unbound return Unbound
    /// If var_id bound follow binding chains
    /// Return either last unbound var as Var(var_id)
    /// Or return Addr(addr)
    fn var_deref(&self, var_id: usize) -> VarBind;

    fn get_deref_cell(&self, addr: usize) -> Cell {
        if let (Var, var_id) = self[addr] {
            match self.var_deref(var_id) {
                VarId(var_id) => (Var, var_id),
                Addr(addr) => self[addr],
            }
        } else {
            self[addr]
        }
    }

    fn prog_addr(&self, _addr: usize) -> bool {
        true
    }

    fn _set_arg(&mut self, value: usize) -> usize {
        //If no address provided set addr to current heap len
        self.heap_push((Arg, value));
        self.heap_len() - 1
    }

    fn set_const(&mut self, id: usize) -> usize {
        let h = self.heap_len();
        self.heap_push((Con, id));
        h
    }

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

    fn occurs(&self, addr: usize, var_id: usize, bound_args: &[usize]) -> bool {
        let mut walk = TermWalk::new(addr);
        while let Some(cell) = walk.next_cell(self) {
            match cell {
                (Arg, id) if bound_args.contains(&id) => {
                    return true;
                }
                (Var, var_id2) if var_id2 == var_id => {
                    return true;
                }
                _ => (),
            }
        }
        true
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

    /// Clone term from another heap, replacing ref cells with fresh references
    /// and inlining bound references to new term
    fn clone_term_from_other(
        &mut self,
        other: &impl Heap,
        addr: usize,
        ref_map: &mut HashMap<usize, usize>,
    ) {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, value)) = walk.next_cell(other) {
            if tag == Var {
                if let Some(var_id) = ref_map.get(&value) {
                    self.heap_push((tag, *var_id));
                } else {
                    let var_id = self.set_var(None);
                    ref_map.insert(value, var_id);
                }
            } else {
                self.heap_push((tag, value));
            }
        }
    }

    /// Clone term replacing ref cells with fresh references
    /// and inlining bound references to new term
    fn clone_term(&mut self, addr: usize, ref_map: &mut HashMap<usize, usize>) {
        let mut walk = TermWalk::new(addr);
        while let Some((tag, value)) = walk.next_cell(self) {
            if tag == Var {
                if let Some(var_id) = ref_map.get(&value) {
                    self.heap_push((tag, *var_id));
                } else {
                    let var_id = self.set_var(None);
                    ref_map.insert(value, var_id);
                }
            } else {
                self.heap_push((tag, value));
            }
        }
    }

    /// Naively copy cells from a term, with no dereferencing
    fn copy_term(&mut self, mut addr: usize) {
        // Can ignore variable dereferencing as refs can't bind to arg terms without rebuilding
        let mut cells_left = 1;
        while cells_left > 0 {
            cells_left -= 1;
            self.heap_push(self[addr]);
            match self[addr] {
                LIS => cells_left += 2,
                (Comp | Set | Tup, len) => cells_left += len,
                _ => (),
            }
            addr += 1;
        }
    }

    /// Are the terms at these two addresses structurally equal?
    ///
    /// Both terms are walked in step with [`TermWalk`], which normalises
    /// variables as it goes: one bound to a term is followed into it, and one
    /// aliased to another unbound variable is reported under its
    /// representative. That matters because variable bindings live in the
    /// registers rather than in the cells, so two cells naming the same
    /// variable -- `(Var, i)` where `i` is aliased to `j`, against
    /// `(Var, j)` -- are only equal once the walk has resolved them.
    ///
    /// Sets are the exception to walking in step: their elements are
    /// unordered, so they cannot be compared position by position. Each
    /// element is matched against any element of the other set, and both
    /// subterms are then consumed so the surrounding walk resumes after them.
    fn term_equal(&self, addr1: usize, addr2: usize) -> bool {
        if addr1 == addr2 {
            return true;
        }

        let (mut walk1, mut walk2) = (TermWalk::new(addr1), TermWalk::new(addr2));
        loop {
            match (
                walk1.next_cell_with_addr(self),
                walk2.next_cell_with_addr(self),
            ) {
                (None, None) => return true,

                // Equal sizes only; a size mismatch falls to the cell
                // comparison below and fails there.
                (Some((set1, (Set, len1))), Some((set2, (Set, len2)))) if len1 == len2 => {
                    if !sets_equal(self, set1, set2) {
                        return false;
                    }
                    consume_subterm(&mut walk1, self);
                    consume_subterm(&mut walk2, self);
                }

                // Equal text may have been interned twice under different
                // indices, so compare the content.
                (Some((_, (Stri, index1))), Some((_, (Stri, index2)))) => {
                    if *self.symbols().get_string(index1) != *self.symbols().get_string(index2) {
                        return false;
                    }
                }

                (Some((_, cell1)), Some((_, cell2))) => {
                    if cell1 != cell2 {
                        return false;
                    }
                }

                // One term ran out before the other.
                _ => return false,
            }
        }
    }

    /// Feed a content hash of the term at `addr` into `hasher`.
    ///
    /// The invariant this provides is one-directional:
    /// `term_equal(a, b)` implies equal hashes. The converse does not hold
    /// (hash collisions, and the `Set` case below), so a hash match must
    /// always be confirmed by [`Self::term_equal`] or unification.
    ///
    /// Mirrors [`Self::term_equal`] case by case:
    ///   - the walk dereferences variables through the registers, so a bound
    ///     variable hashes as the term it is bound to and an aliased one
    ///     under its representative;
    ///   - heap *addresses* are never hashed -- only tags, values, and
    ///     symbol ids -- so the hash is stable across heap relocation
    ///     (`shift_addrs`) and agrees between terms cloned onto different
    ///     heaps, exactly as `term_equal` does;
    ///   - strings hash by content, since equal text may be interned twice;
    ///   - sets hash as their tag and length only. `sets_equal` is
    ///     one-directional ("every element of the first matches some element
    ///     of the second"), which no element-wise hash can reproduce without
    ///     breaking the invariant above, so set contents are deliberately
    ///     left out and a content mismatch is caught by the confirming
    ///     `term_equal` instead.
    fn term_hash(&self, addr: usize, hasher: &mut impl std::hash::Hasher) {
        use std::hash::Hash;
        let mut walk = TermWalk::new(addr);
        while let Some(cell) = walk.next_cell(self) {
            match cell {
                (Set, len) => {
                    (Set, len).hash(hasher);
                    consume_subterm(&mut walk, self);
                }
                (Stri, index) => {
                    Stri.hash(hasher);
                    self.symbols().get_string(index).hash(hasher);
                }
                cell => cell.hash(hasher),
            }
        }
    }

    ///Debug function for printing formatted string of current heap state
    fn _print_heap(&self) {
        self._print_heap_from(0);
    }

    ///Debug function for printing formatted string of current heap state
    fn _print_heap_from(&self, from: usize) {
        let w = 6;
        for i in from..self.heap_len() {
            let (tag, value) = self[i];
            match tag {
                Con => {
                    println!("[{i:3}]|{tag:w$}|{:w$}|", self.symbols().get_const(value))
                }
                Lis => println!("[{i:3}]|{tag:w$}|{value:w$}|"),
                ELis => println!("[{i:3}]|{tag:w$}|{:w$}|", "[]"),
                Var | Arg => {
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|:({})", self.term_string(i))
                }
                Int => {
                    let value: isize = unsafe { mem::transmute_copy(&value) };
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Flt => {
                    let value: fsize = unsafe { mem::transmute_copy(&value) };
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Tup => println!("[{i:3}]| Tup |{value:w$}| {}", self.term_string(i)),
                Set => println!("[{i:3}]| Set |{value:w$}| {}", self.term_string(i)),
                Stri => println!(
                    "[{i:3}]|Stri |{value:w$}| \"{}\"",
                    self.symbols().get_string(value)
                ),
                _ => println!("[{i:3}]|{tag:w$?}|{value:w$}|"),
            };
            println!("{:-<w$}--------{:-<w$}", "", "");
        }
    }

    ///Create a string from a list
    fn list_string(&self, addr: &mut usize, buf: &mut String) -> Result<(), std::fmt::Error> {
        write!(buf, "[")?;
        loop {
            *addr += 1;
            self.term_string_rec(addr, buf)?;
            *addr += 1;
            match self[*addr].0 {
                Lis => {
                    write!(buf, ",")?;
                }
                ELis => break,
                _ => {
                    write!(buf, "|")?;
                    self.term_string_rec(addr, buf)?;
                    break;
                }
            }
        }
        write!(buf, "]")?;
        Ok(())
    }

    ///Create a string for a compound structure
    fn comp_string(&self, addr: &mut usize, buf: &mut String) -> Result<(), std::fmt::Error> {
        let len = self[*addr].1;
        *addr += 1;
        self.term_string_rec(addr, buf)?;
        write!(buf, "(")?;
        for _ in 1..len {
            *addr += 1;
            self.term_string_rec(addr, buf)?;
            write!(buf, ",")?;
        }

        buf.pop();
        write!(buf, ")")?;
        Ok(())
    }

    ///Create a string for a tuple
    fn tuple_string(&self, addr: &mut usize, buf: &mut String) -> Result<(), std::fmt::Error> {
        let len = self[*addr].1;
        write!(buf, "(")?;
        for _ in 0..len {
            *addr += 1;
            self.term_string_rec(addr, buf)?;
            write!(buf, ",")?;
        }

        buf.pop();
        write!(buf, ")")?;
        Ok(())
    }

    ///Create a string for a set
    fn set_string(&self, addr: &mut usize, buf: &mut String) -> Result<(), std::fmt::Error> {
        let len = self[*addr].1;
        if len == 0 {
            buf.write_str("{}")?;
            return Ok(());
        }

        buf.write_str("{")?;
        for _ in 0..len {
            *addr += 1;
            self.term_string_rec(addr, buf)?;
            buf.write_str(",")?;
        }
        buf.pop();
        buf.write_str("}")?;
        Ok(())
    }

    /// Create String to represent cell, can be recursively used to format complex structures or list
    fn term_string_rec(&self, addr: &mut usize, buf: &mut String) -> Result<(), std::fmt::Error> {
        // println!("[{addr}]:{:?}", self[addr]);
        match self[*addr].0 {
            Con => buf.write_str(&self.symbols().get_const(self[*addr].1)),
            Comp => self.comp_string(addr, buf),
            Lis => self.list_string(addr, buf),
            ELis => write!(buf, "[]"),
            Arg => match self.arg_name(*addr) {
                Some(symbol) => buf.write_str(&symbol),
                None => buf.write_str(&arg_name(self[*addr].1)),
            },
            Var => match self.var_deref(self[*addr].1) {
                Addr(mut ref_addr) => self.term_string_rec(&mut ref_addr, buf),
                VarId(var_id) => match self.var_name(var_id) {
                    Some(symbol) => buf.write_str(&symbol),
                    // Name the *representative*, not the cell. Unifying two
                    // free variables aliases one to the other without binding
                    // either to a term, so several distinct cell ids can
                    // denote a single variable. Printing the cell id gives
                    // that one variable several names, which matters most for
                    // invented predicates: an invented predicate reached
                    // through an alias would render as a second, apparently
                    // unrelated predicate.
                    None => write!(buf, "Ref_{var_id}"),
                },
            },
            Int => {
                let value: isize = unsafe { mem::transmute_copy(&self[*addr].1) };
                write!(buf, "{value}")
            }
            Flt => {
                let value: fsize = unsafe { mem::transmute_copy(&self[*addr].1) };
                write!(buf, "{value}")
            }
            Tup => self.tuple_string(addr, buf),
            Set => self.set_string(addr, buf),
            Stri => write!(buf, "\"{}\"", self.symbols().get_string(self[*addr].1)),
            AVar => write!(buf, "_"),
        }
    }

    fn term_string(&self, mut addr: usize) -> String {
        let mut buf = String::new();
        self.term_string_rec(&mut addr, &mut buf).unwrap();
        buf
    }
}

/// Do two sets hold the same elements, in any order?
///
/// Equal sizes plus a match for every element of the first is enough, since
/// a set holds no duplicates.
fn sets_equal(heap: &impl Heap, addr1: usize, addr2: usize) -> bool {
    let (elements1, elements2) = (heap.str_args(addr1), heap.str_args(addr2));
    elements1
        .iter()
        .all(|&a| elements2.iter().any(|&b| heap.term_equal(a, b)))
}

/// Step `walk` past the subterm whose header it just returned.
///
/// [`TermWalk::sub_walk`] takes the subterm's cells off the parent frame and
/// hands back a walk over them; draining that walk leaves the parent pointing
/// at whatever follows. Needed because the subterm's cell count is not the
/// element count recorded in its header once its elements are themselves
/// multi-cell.
fn consume_subterm(walk: &mut TermWalk, heap: &impl Heap) {
    let mut sub_walk = walk.sub_walk(heap);
    while sub_walk.next_cell(heap).is_some() {}
}

#[cfg(test)]
#[path = "../../unit_tests/heap/heap.rs"]
mod tests;

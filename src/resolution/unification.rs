//! [`unify`]: unification of two terms on a heap.
//!
//! One side is usually a clause head, whose `Arg` cells are bound in the
//! `Substitution` returned; variables of either term are bound on the heap and
//! recorded in the substitution's bound variables. `step::try_clause` and
//! `step::try_hypothesis` unify a goal with a head, and the `=/2` family of
//! predicates call [`unify`] directly. Sets unify only when equal.
use crate::bindings::{Substitution, VarBind::*};
use crate::heap::{Cell, Heap, QueryHeap, Tag::*};
use crate::term_utils::*;
use smallvec::SmallVec;

/// Unify the terms at `addr1` and `addr2`, binding variables on `heap`.
///
/// `Arg` cells are bound in the returned substitution, which has
/// `arg_count` registers. On failure every binding made is undone and
/// `None` is returned.
pub(crate) fn unify(
    heap: &mut QueryHeap,
    addr1: usize,
    addr2: usize,
    arg_count: usize,
) -> Option<Substitution> {
    unify_from(heap, Substitution::new(arg_count), addr1, addr2)
}

/// As [`unify`], continuing from `substitution`, whose argument registers
/// may already be bound.
///
/// An `Arg` cell with a bound register is read as the term it is bound to,
/// so pre-loading a meta clause's meta variables makes it unify as the
/// clause those bindings stand for. A register may hold a variable that has
/// been bound since; it is dereferenced when read.
pub(super) fn unify_from(
    heap: &mut QueryHeap,
    mut substitution: Substitution,
    addr1: usize,
    addr2: usize,
) -> Option<Substitution> {
    let mut walk = DualWalk::new(addr1, addr2);
    while let Some((res1, res2)) = walk.next_cells_with_addrs_arg_deref(heap, &substitution) {
        let (addr1, (tag1, value1)) = res1;
        let (addr2, (tag2, value2)) = res2;
        match (tag1, tag2) {
            (Arg, Arg) => {
                if value1 != value2 {
                    todo!("How to handle two args unifiying")
                }
            }
            (Arg, _) => {
                if !bind_arg(heap, &mut substitution, value1, res2, &mut walk.walk2) {
                    return undo_substitution(heap, substitution);
                }
            }
            (_, Arg) => {
                if !bind_arg(heap, &mut substitution, value2, res1, &mut walk.walk1) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Var, Var) => {
                if value1 != value2 {
                    heap.bind(value1, VarId(value2));
                    substitution.push_bound_var(value1, false, VarId(value2));
                }
            }
            (Var, Lis | Func | Set | Tup) => {
                if !bind_var_to_compound(heap, &mut substitution, value1, addr2, &mut walk.walk2) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Lis | Func | Set | Tup, Var) => {
                if !bind_var_to_compound(heap, &mut substitution, value2, addr1, &mut walk.walk1) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Var, _) => {
                heap.bind(value1, Addr(addr2));
                substitution.push_bound_var(value1, false, Addr(addr2));
            }
            (_, Var) => {
                heap.bind(value2, Addr(addr1));
                substitution.push_bound_var(value2, false, Addr(addr1));
            }
            (Set, Set) => {
                if !unify_sets(heap, addr1, addr2, &mut walk) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Func | Tup, Func | Tup) if heap[addr1] == heap[addr2] => continue,
            (Lis, Lis) => continue,
            (AVar, _) | (_, AVar) => continue,
            _ if (tag1, value1) == (tag2, value2) => continue,
            _ => return undo_substitution(heap, substitution),
        }
    }
    Some(substitution)
}

fn undo_substitution(heap: &mut QueryHeap, substitution: Substitution) -> Option<Substitution> {
    // Borrowed: unification fails on about 95% of calls, so the failing
    // path must not allocate.
    heap.unbind(&substitution.bound_vars);
    None
}

/// Set unification: equality check only.
///
/// Two sets unify iff they have the same length and every element in one has a
/// structurally equal counterpart in the other. No variable is bound.
///
/// Both walks have just returned their set's header, and are stepped past
/// its elements.
fn unify_sets(heap: &mut QueryHeap, addr1: usize, addr2: usize, walk: &mut DualWalk) -> bool {
    walk.walk1.skip_elements(heap, addr1);
    walk.walk2.skip_elements(heap, addr2);
    heap[addr1].1 == heap[addr2].1 && heap.term_equal(addr1, addr2)
}

fn bind_var_to_compound(
    heap: &mut QueryHeap,
    substitution: &mut Substitution,
    var_id: usize,
    compound_addr: usize,
    walk: &mut TermWalk,
) -> bool {
    let Some(needs_rebuild) = occurs(heap, substitution, var_id, walk.sub_walk(heap)) else {
        return false;
    };
    heap.bind(var_id, Addr(compound_addr));
    substitution.push_bound_var(var_id, needs_rebuild, Addr(compound_addr));
    true
}

fn occurs(
    heap: &mut QueryHeap,
    substitution: &Substitution,
    var_id: usize,
    mut walk: SubWalk,
) -> Option<bool> {
    let mut bound_args = SmallVec::<[usize; 2]>::new();
    //TODO make this quicker perhaps SIMD?
    for (arg_id, arg_reg) in substitution.arg_regs.iter().enumerate() {
        if let Some(VarId(var_id_2)) = arg_reg.binding() {
            if matches!(heap.var_deref(var_id_2), VarId(rep) if rep == var_id) {
                bound_args.push(arg_id);
            }
        }
    }
    let mut contains_args = false;

    while let Some((tag, value)) = walk.next_cell(heap) {
        match tag {
            Var if value == var_id => return None,
            Arg if bound_args.contains(&value) => return None,
            Arg => contains_args = true,
            _ => (),
        }
    }

    Some(contains_args)
}

fn bind_arg(
    heap: &mut QueryHeap,
    substitution: &mut Substitution,
    arg_id: usize,
    (addr, (tag, value)): (usize, Cell),
    walk: &mut TermWalk,
) -> bool {
    match tag {
        // Multi-cell terms: `sub_walk` both runs the occurs check and steps
        // the walk over the subterm. Leaving a tag out here does not just
        // skip the occurs check -- the walk then descends into the term's
        // elements and pairs them against whatever follows in the other
        // term, which misaligns everything after it.
        Func | Tup | Lis | Set => {
            if arg_occurs(heap, arg_id, walk.sub_walk(heap)) {
                return false;
            } else {
                substitution.set_arg(arg_id, Addr(addr));
            }
        }
        Var => substitution.set_arg(arg_id, VarId(value)),
        _ => substitution.set_arg(arg_id, Addr(addr)),
    }
    true
}

fn arg_occurs(heap: &mut QueryHeap, arg_id: usize, mut walk: SubWalk) -> bool {
    while let Some((tag, value)) = walk.next_cell(heap) {
        if tag == Arg && value == arg_id {
            return true;
        }
    }
    false
}

#[cfg(test)]
#[path = "../../unit_tests/resolution/unification.rs"]
mod tests;

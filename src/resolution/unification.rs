//! Unification algorithm and substitution management.
use crate::heap::{Cell, DualWalk, Heap, QueryHeap, SubWalk, Tag::*, TermWalk, Walk};
use crate::substitution::{Substitution, VarBind::*};
use smallvec::SmallVec;

pub fn unify(
    heap: &mut QueryHeap,
    addr1: usize,
    addr2: usize,
    max_arg: usize,
) -> Option<Substitution> {
    unify_from(heap, Substitution::new(max_arg), addr1, addr2)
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
            (Var, Lis | Comp | Set | Tup) => {
                if !bind_ref_to_complex(heap, &mut substitution, value1, addr2, &mut walk.walk2) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Lis | Comp | Set | Tup, Var) => {
                if !bind_ref_to_complex(heap, &mut substitution, value2, addr1, &mut walk.walk1) {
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
                if !set_equal(heap, addr1, addr2, &mut walk) {
                    return undo_substitution(heap, substitution);
                }
            }
            (Comp | Tup, Comp | Tup) if heap[addr1] == heap[addr2] => continue,
            (Lis, Lis) => continue,
            (AVar, _) | (_, AVar) => continue,
            _ if (tag1, value1) == (tag2, value2) => continue,
            _ => return undo_substitution(heap, substitution),
        }
    }
    Some(substitution)
}

fn undo_substitution(heap: &mut QueryHeap, substitution: Substitution) -> Option<Substitution> {
    // Borrowed. This used to go through a `get_bound_vars` that returned a
    // `Box<[usize]>`, and `into_boxed_slice` allocates however few ids are
    // held -- so every *failed* unification paid for a heap allocation just
    // to hand `unbind` a slice it dropped immediately. Unification fails on
    // about 95% of calls, which is why that one line cost 27% of cycles.
    heap.unbind(&substitution.bound_vars);
    None
}

/// Set unification: equality check only.
///
/// Two sets unify iff they have the same length and every element in one has a
/// structurally equal counterpart in the other. No variable bindings are
/// created — this is a deliberate design choice because with two or more
/// unbound variables the lack of element ordering makes correct binding
/// impossible.
fn set_equal(heap: &mut QueryHeap, addr1: usize, addr2: usize, walk: &mut DualWalk) -> bool {
    let len_1 = heap[addr1].1;
    let len_2 = heap[addr2].1;
    if len_1 != len_2 {
        return false;
    }
    walk.walk1.skip_addrs(len_1);
    walk.walk2.skip_addrs(len_1);

    let mut r1 = addr1 + 1..=addr1 + len_1;
    let r2 = addr2 + 1..=addr2 + len_2;

    // Every element in set1 must match some element in set2.
    r1.all(|a| r2.clone().any(|b| heap.term_equal(a, b)))
}

fn bind_ref_to_complex(
    heap: &mut QueryHeap,
    substitution: &mut Substitution,
    var_id: usize,
    complex_addr: usize,
    walk: &mut TermWalk,
) -> bool {
    let Some(needs_rebuild) = occurs(heap, substitution, var_id, walk.sub_walk(heap)) else {
        return false;
    };
    heap.bind(var_id, Addr(complex_addr));
    substitution.push_bound_var(var_id, needs_rebuild, Addr(complex_addr));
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
        if let Some(VarId(var_id_2)) = arg_reg.get_bind() {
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
        Comp | Tup | Lis | Set => {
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

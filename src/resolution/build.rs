//! [`build`]: writing a term to the heap from a clause literal and a
//! substitution.
//!
//! An `Arg` cell is replaced by what its register holds, or by a fresh variable
//! when it holds nothing. `step::expand` builds a clause's body literals as the
//! new goals. With a meta threshold, meta variables are substituted and the
//! others left as `Arg` cells, which is how a learned clause is built for
//! printing.

use crate::bindings::{Substitution, VarBind::*};
use crate::heap::{Heap, QueryHeap, Tag::*};
use crate::term_utils::*;

/// If a ref if bound to some compound term which contains args we want
/// to rebuild this term in the query space replacing args with refs or arg reg values
pub(super) fn rebuild_bound_arg_terms(heap: &mut QueryHeap, substitution: &mut Substitution) {
    for i in 0..substitution.len() {
        if substitution.needs_rebuild[i] {
            // Assume if needs rebuild is true variable register is an addr
            let mut bound_addr = heap.var_regs[substitution[i]].value();
            //Update bound_addr to newly built term
            bound_addr = build(heap, substitution, None, bound_addr);
            // don't use heap.bind() to avoid overwrite guards
            heap.var_regs[substitution[i]] = Addr(bound_addr).into();
        }
    }
}

/// Build a copy of the term at `src_addr` with its `Arg` cells replaced
/// through `substitution`. `src_addr` must not be a bound variable.
pub(crate) fn build(
    heap: &mut impl Heap,
    substitution: &mut Substitution,
    meta_threshold: Option<usize>,
    src_addr: usize,
) -> usize {
    let new_addr = heap.heap_len();
    let mut walk = TermWalk::new(src_addr);

    while let Some(cell) = walk.next_cell(heap) {
        if cell.0 == Arg {
            build_arg(heap, substitution, meta_threshold, cell.1);
        } else {
            heap.heap_push(cell);
        }
    }
    new_addr
}

fn build_arg(
    heap: &mut impl Heap,
    substitution: &mut Substitution,
    meta_threshold: Option<usize>,
    arg_id: usize,
) {
    match meta_threshold {
        // Below the threshold: a first-order variable of the template, which
        // stays an `Arg` so the clause remains a template.
        Some(threshold) if arg_id < threshold => _ = heap.heap_push((Arg, arg_id)),
        _ => match substitution.arg(arg_id) {
            Some(Addr(bound_addr)) => _ = build(heap, substitution, meta_threshold, bound_addr),
            Some(VarId(var_id)) => _ = heap.heap_push((Var, var_id)),
            None => {
                let var_id = heap.set_var(None);
                substitution.set_arg(arg_id, VarId(var_id));
            }
        },
    }
}

#[cfg(test)]
#[path = "../../unit_tests/resolution/build.rs"]
mod tests;

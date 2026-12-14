//! Whether constrained meta variables hold different values.

use crate::{
    bindings::{
        VarBind::{self, *},
        VarReg,
    },
    heap::Heap,
    program::BitFlag64,
    term_utils::*,
    utils::BitFlag,
};
use smallvec::SmallVec;

/// Whether the registers of `regs` flagged in `constrained` all hold
/// different values. Each must be bound.
pub(crate) fn check_constraints(heap: &impl Heap, regs: &[VarReg], constrained: BitFlag64) -> bool {
    let derefs: SmallVec<[VarBind; 8]> = regs
        .iter()
        .enumerate()
        .filter_map(|(index, reg)| {
            if constrained.get(index) {
                match reg.get_bind() {
                    Some(VarId(var_id)) => Some(heap.var_deref(var_id)),
                    Some(addr) => Some(addr),
                    None => unreachable!("a constrained register is bound"),
                }
            } else {
                None
            }
        })
        .collect();

    for i in 0..derefs.len() {
        for j in (i + 1)..derefs.len() {
            match (derefs[i], derefs[j]) {
                (Addr(addr1), Addr(addr2)) if heap.term_equal(addr1, addr2) => return false,
                (v1, v2) if v1 == v2 => return false,
                _ => (),
            }
        }
    }
    true
}

#[cfg(test)]
#[path = "../../unit_tests/resolution/constraints.rs"]
mod tests;

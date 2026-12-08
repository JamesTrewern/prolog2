use crate::substitution::VarReg;
use crate::{heap::QueryHeap, program::BitFlag64, utils::BitFlag};

pub(super) fn pre_pass_constraint(
    arg_regs: &mut [VarReg],
    constrained_args: Option<BitFlag64>,
    heap: &mut QueryHeap,
) {
    if let Some(constrained_args) = constrained_args {
        for (i, arg_reg) in arg_regs.iter_mut().enumerate() {
            // If arg_id constrained ensure arg reg set to constrained var
            if constrained_args.get(i) && !arg_reg.var() {
                *arg_reg = VarReg::from_var(heap.new_var(*arg_reg))
            }
        }
    }
}

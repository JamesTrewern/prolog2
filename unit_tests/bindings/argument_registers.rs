use super::ArgRegs;
use crate::ARG_REGS_DEFAULT_SIZE;

#[test]
fn a_clause_that_fits_inline_is_not_boxed() {
    for max_arg in [0, 1, ARG_REGS_DEFAULT_SIZE] {
        let regs = ArgRegs::new_from_max_arg(max_arg);
        assert!(matches!(regs, ArgRegs::A8(_)), "{max_arg} variables");
        assert!(regs.len() >= max_arg);
    }
    for max_arg in [ARG_REGS_DEFAULT_SIZE + 1, 64] {
        let regs = ArgRegs::new_from_max_arg(max_arg);
        assert!(matches!(regs, ArgRegs::A64(_)), "{max_arg} variables");
        assert!(regs.len() >= max_arg);
    }
}

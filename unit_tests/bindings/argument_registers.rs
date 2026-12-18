use super::ArgRegs;
use crate::ARG_REGS_DEFAULT_SIZE;

#[test]
fn a_clause_that_fits_inline_is_not_boxed() {
    for arg_count in [0, 1, ARG_REGS_DEFAULT_SIZE] {
        let regs = ArgRegs::new_from_arg_count(arg_count);
        assert!(matches!(regs, ArgRegs::A8(_)), "{arg_count} variables");
        assert!(regs.len() >= arg_count);
    }
    for arg_count in [ARG_REGS_DEFAULT_SIZE + 1, 64] {
        let regs = ArgRegs::new_from_arg_count(arg_count);
        assert!(matches!(regs, ArgRegs::A64(_)), "{arg_count} variables");
        assert!(regs.len() >= arg_count);
    }
}

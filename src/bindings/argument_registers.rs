//! [`ArgRegs`]: the registers of one clause's `Arg` cells, indexed by arg id.
//!
//! A `Substitution` owns one set. Unification fills it for all args in the head as it binds the clause's
//! variables, and `resolution::build` reads and writes to it when building goals from the clause's body. It
//! is held inline for a clause of up to `ARG_REGS_DEFAULT_SIZE` variables and
//! boxed up to `MAX_ARG_COUNT`.

use std::ops::{Deref, DerefMut};

use super::VarReg;
use crate::ARG_REGS_DEFAULT_SIZE;
use multiversion::multiversion;

/// The inline registers, aligned so the two 32 byte stores that clear them
/// never straddle a cache line. A register read straight after a store that
/// does cannot be forwarded from it and waits for the store to retire.
#[derive(Debug, PartialEq, Eq, Clone)]
#[repr(align(32))]
pub(crate) struct InlineRegs([VarReg; ARG_REGS_DEFAULT_SIZE]);

/// The registers of a clause's `Arg` cells, indexed by arg id. A
/// [`Substitution`](super::Substitution) holds one set per unification.
#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) enum ArgRegs {
    /// Inline, for a clause of at most 8 variables.
    A8(InlineRegs),
    /// Boxed, for a clause of up to 64 variables.
    A64(Box<[VarReg; 64]>),
}

impl ArgRegs {
    /// Registers for a clause of `arg_count` variables, one more than its
    /// highest argument id.
    pub(super) fn new_from_arg_count(arg_count: usize) -> Self {
        if arg_count <= ARG_REGS_DEFAULT_SIZE {
            Self::new_8()
        } else {
            Self::new_64()
        }
    }

    const fn new_8() -> Self {
        ArgRegs::A8(InlineRegs([VarReg::UNBOUND; ARG_REGS_DEFAULT_SIZE]))
    }

    pub(super) fn new_64() -> Self {
        ArgRegs::A64(Box::new([VarReg::UNBOUND; 64]))
    }

    pub(super) fn find_replace(&mut self, find: VarReg, replace: VarReg) {
        match self {
            ArgRegs::A8(regs) => find_replace_8(&mut regs.0, find, replace),
            ArgRegs::A64(regs) => find_replace_64(regs, find, replace),
        }
    }
}

#[multiversion(targets = "simd")] // generates avx512/avx2/sse2/neon clones + runtime dispatch
fn find_replace_8(regs: &mut [VarReg; ARG_REGS_DEFAULT_SIZE], find: VarReg, replace: VarReg) {
    for r in regs.iter_mut() {
        *r = if r.0 == find.0 { replace } else { *r }; // autovectorizes per-clone
    }
}

#[multiversion(targets = "simd")] // generates avx512/avx2/sse2/neon clones + runtime dispatch
fn find_replace_64(regs: &mut [VarReg; 64], find: VarReg, replace: VarReg) {
    for r in regs.iter_mut() {
        *r = if r.0 == find.0 { replace } else { *r }; // autovectorizes per-clone
    }
}

impl Deref for ArgRegs {
    type Target = [VarReg];

    fn deref(&self) -> &Self::Target {
        match self {
            ArgRegs::A8(inner) => &inner.0,
            ArgRegs::A64(inner) => &**inner,
        }
    }
}

impl DerefMut for ArgRegs {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            ArgRegs::A8(inner) => &mut inner.0,
            ArgRegs::A64(inner) => &mut **inner,
        }
    }
}

#[cfg(test)]
#[path = "../../unit_tests/bindings/argument_registers.rs"]
mod tests;

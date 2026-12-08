//! Substitutions and the bindings they are made of.
//!
//! - `VarBind` is one binding: a heap address or another variable.
//! - `VarReg` is a register holding one binding, or unbound.
//! - `ArgRegs` are the registers of a clause's `Arg` cells.
//! - `Substitution` is the result of one unification: the argument
//!   registers and the `BoundVars` to undo on backtracking.

mod argument_registers;
#[allow(clippy::module_inception)]
mod substitution;
mod varbind;

pub use substitution::BoundVars;
pub use varbind::{VarBind, VarReg};

pub(crate) use argument_registers::ArgRegs;
pub(crate) use substitution::Substitution;

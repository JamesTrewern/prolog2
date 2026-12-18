//! [`Substitution`]: the result of one unification.
//!
//! It holds the argument registers of the clause unified against and the
//! [`BoundVars`]: the heap variables bound on the way, which the caller unbinds
//! on backtracking. `resolution::unify` makes one, `resolution::build` reads
//! it, and a `MetaSub` is read out of its registers when a clause is learned.

use std::ops::{Deref, DerefMut};

use super::{
    ArgRegs,
    VarBind::{self, *},
    VarReg,
};
use crate::BOUND_VARS_DEFAULT_SIZE;
use smallvec::SmallVec;

/// The variables one unification bound, in the order they were bound.
///
/// Held inline because unification runs tens of millions of times and almost
/// always binds nothing.
pub type BoundVars = SmallVec<[usize; BOUND_VARS_DEFAULT_SIZE]>;

/// Substitution mapping clause `Arg` cells to heap addresses.
///
/// Tracks argument register bindings and direct heap-to-heap bindings
/// produced during unification.
#[derive(Debug, PartialEq)]
pub(crate) struct Substitution {
    pub(crate) arg_regs: ArgRegs,
    /// The variables this unification bound, to be undone on backtracking.
    pub(crate) bound_vars: BoundVars,
    /// Parallel to `bound_vars`: was each bound to a compound term?
    pub(crate) needs_rebuild: SmallVec<[bool; BOUND_VARS_DEFAULT_SIZE]>,
}

impl Deref for Substitution {
    type Target = [usize];
    fn deref(&self) -> &Self::Target {
        &self.bound_vars
    }
}

impl DerefMut for Substitution {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.bound_vars
    }
}

impl Default for Substitution {
    fn default() -> Self {
        Self {
            arg_regs: ArgRegs::new_64(),
            bound_vars: SmallVec::new(),
            needs_rebuild: SmallVec::new(),
        }
    }
}

impl Substitution {
    pub(crate) fn new(arg_count: usize) -> Self {
        Self {
            arg_regs: ArgRegs::new_from_arg_count(arg_count),
            bound_vars: SmallVec::new(),
            needs_rebuild: SmallVec::new(),
        }
    }

    pub(crate) fn arg(&self, arg_id: usize) -> Option<VarBind> {
        self.arg_regs[arg_id].binding()
    }

    pub(crate) fn set_arg(&mut self, arg_id: usize, binding: VarBind) {
        self.arg_regs[arg_id] = binding.into();
    }

    pub(crate) fn push_bound_var(&mut self, var_id: usize, needs_rebuild: bool, binding: VarBind) {
        self.bound_vars.push(var_id);
        self.needs_rebuild.push(needs_rebuild);
        self.update_arg_regs(var_id, binding);
    }

    /// When binding a var in heap, check if any args are bound to var
    /// and update arg binding if they are
    fn update_arg_regs(&mut self, var_id: usize, binding: VarBind) {
        let find: VarReg = VarId(var_id).into();
        let replace: VarReg = binding.into();
        self.arg_regs.find_replace(find, replace);
    }
}

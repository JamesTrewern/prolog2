use self::VarBind::{Addr, VarId};

const VAR_MASK: usize = 1 << (usize::BITS - 1);
const UNBOUND_VALUE: usize = usize::MAX;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum VarBind {
    VarId(usize),
    Addr(usize),
}

#[repr(transparent)]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct VarReg(pub usize);

impl Default for VarReg {
    fn default() -> Self {
        Self(UNBOUND_VALUE)
    }
}

impl VarReg {
    pub const UNBOUND: Self = Self(UNBOUND_VALUE);

    /// Is the register bound?
    pub fn bound(&self) -> bool {
        self.0 != UNBOUND_VALUE
    }
    /// Is the register bound to another variable?
    pub fn var(&self) -> bool {
        self.bound() && self.0 & VAR_MASK != 0
    }
    /// Is the register bound to a heap address
    pub fn addr(&self) -> bool {
        self.bound() && self.0 & VAR_MASK == 0
    }

    /// Quick accessor for usize value represent by either address or variable binding.
    /// No guards on if the register in unbound!
    pub fn value(&self) -> usize {
        self.0 & !VAR_MASK
    }

    /// If the register is bound convert to VarBind type,
    /// else return None
    pub fn get_bind(&self) -> Option<VarBind> {
        if *self != Self::UNBOUND {
            if self.addr() {
                Some(Addr(self.0))
            } else {
                Some(VarId(self.value()))
            }
        } else {
            None
        }
    }

    /// Bind the register with guards against overwrite
    pub fn bind(&mut self, binding: VarBind) {
        debug_assert!(
            *self == Self::UNBOUND,
            "Should not overwrite existing binding {:?}",
            self.get_bind()
        );
        *self = binding.into();
    }

    /// Unbind register, guards against unbinding unbound
    pub fn unbind(&mut self) {
        debug_assert!(self.bound(), "Can't unbind unbound");
        self.0 = UNBOUND_VALUE
    }

    pub fn from_addr(addr: usize) -> Self {
        Self(addr)
    }

    pub fn from_var(var_id: usize) -> Self {
        Self(var_id | VAR_MASK)
    }
}

impl From<VarBind> for VarReg {
    fn from(binding: VarBind) -> Self {
        match binding {
            VarId(value) => Self(value | VAR_MASK),
            Addr(value) => Self(value),
        }
    }
}

impl TryInto<VarBind> for VarReg {
    type Error = ();

    fn try_into(self) -> Result<VarBind, Self::Error> {
        if self != Self::UNBOUND {
            if self.var() {
                Ok(VarId(self.value()))
            } else {
                Ok(Addr(self.0))
            }
        } else {
            Err(())
        }
    }
}

#[cfg(test)]
#[path = "../../unit_tests/bindings/variable_register.rs"]
mod tests;

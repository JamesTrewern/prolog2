use std::assert_eq;

use crate::heap::{
    varbind::VAR_MASK,
    VarBind::{self, Addr, VarId},
};

use super::{VarReg, UNBOUND_VALUE};

#[test]
fn bound() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.bound());
    let var_reg = VarReg(VAR_MASK);
    assert!(var_reg.bound());
    let var_reg = VarReg(0);
    assert!(var_reg.bound());
}

#[test]
fn addr() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.addr());
    let var_reg = VarReg(10 | VAR_MASK);
    assert!(!var_reg.addr());
    let var_reg = VarReg(10);
    assert!(var_reg.addr());
}

#[test]
fn var() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.var());
    let var_reg = VarReg(10 | VAR_MASK);
    assert!(var_reg.var());
    let var_reg = VarReg(10);
    assert!(!var_reg.var());
}

#[test]
fn from_var_bind() {
    let var_reg: VarReg = VarId(5).into();
    assert_eq!(var_reg.0, 5 | VAR_MASK);
    assert!(var_reg.bound());
    assert!(var_reg.var());

    let var_reg: VarReg = Addr(5).into();
    assert_eq!(var_reg.0, 5);
    assert!(var_reg.bound());
    assert!(var_reg.addr());
}

#[test]
fn bind() {
    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(VarId(0));
    assert_eq!(var_reg.0, VAR_MASK);
    assert!(var_reg.bound());
    assert!(var_reg.var());
    assert!(!var_reg.addr());
    assert_eq!(var_reg.get_bind(), Some(VarId(0)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(VarId(5));
    assert_eq!(var_reg.0, 5 | VAR_MASK);
    assert!(var_reg.bound());
    assert!(var_reg.var());
    assert!(!var_reg.addr());
    assert_eq!(var_reg.get_bind(), Some(VarId(5)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(Addr(0));
    assert_eq!(var_reg.0, 0);
    assert!(var_reg.bound());
    assert!(!var_reg.var());
    assert!(var_reg.addr());
    assert_eq!(var_reg.get_bind(), Some(Addr(0)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(Addr(5));
    assert_eq!(var_reg.0, 5);
    assert!(var_reg.bound());
    assert!(!var_reg.var());
    assert!(var_reg.addr());
    assert_eq!(var_reg.get_bind(), Some(Addr(5)));
}

#[test]
#[should_panic]
fn bind_already_bound_addr() {
    let mut var_reg = VarReg(10);
    var_reg.bind(VarId(10));
}

#[test]
#[should_panic]
fn bind_already_bound_var() {
    let mut var_reg = VarReg(10 | VAR_MASK);
    var_reg.bind(Addr(10));
}

#[test]
fn get_bind() {
    let var_reg = VarReg(5);
    assert_eq!(var_reg.get_bind(), Some(Addr(5)));
    let res: Result<VarBind, ()> = var_reg.try_into();
    assert_eq!(res, Ok(Addr(5)));

    let var_reg = VarReg(5 | VAR_MASK);
    assert_eq!(var_reg.get_bind(), Some(VarId(5)));
    let res: Result<VarBind, ()> = var_reg.try_into();
    assert_eq!(res, Ok(VarId(5)));

    let var_reg = VarReg::UNBOUND;
    assert_eq!(var_reg.get_bind(), None);
    let res: Result<VarBind, ()> = var_reg.try_into();
    assert_eq!(res, Err(()));
}

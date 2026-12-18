use std::assert_eq;

use super::{
    VarBind::{Addr, VarId},
    VarReg, UNBOUND_VALUE, VAR_MASK,
};

#[test]
fn is_bound() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.is_bound());
    let var_reg = VarReg(VAR_MASK);
    assert!(var_reg.is_bound());
    let var_reg = VarReg(0);
    assert!(var_reg.is_bound());
}

#[test]
fn is_addr() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.is_addr());
    let var_reg = VarReg(10 | VAR_MASK);
    assert!(!var_reg.is_addr());
    let var_reg = VarReg(10);
    assert!(var_reg.is_addr());
}

#[test]
fn is_var() {
    let var_reg = VarReg(UNBOUND_VALUE);
    assert!(!var_reg.is_var());
    let var_reg = VarReg(10 | VAR_MASK);
    assert!(var_reg.is_var());
    let var_reg = VarReg(10);
    assert!(!var_reg.is_var());
}

#[test]
fn from_var_bind() {
    let var_reg: VarReg = VarId(5).into();
    assert_eq!(var_reg.0, 5 | VAR_MASK);
    assert!(var_reg.is_bound());
    assert!(var_reg.is_var());

    let var_reg: VarReg = Addr(5).into();
    assert_eq!(var_reg.0, 5);
    assert!(var_reg.is_bound());
    assert!(var_reg.is_addr());
}

#[test]
fn bind() {
    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(VarId(0));
    assert_eq!(var_reg.0, VAR_MASK);
    assert!(var_reg.is_bound());
    assert!(var_reg.is_var());
    assert!(!var_reg.is_addr());
    assert_eq!(var_reg.binding(), Some(VarId(0)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(VarId(5));
    assert_eq!(var_reg.0, 5 | VAR_MASK);
    assert!(var_reg.is_bound());
    assert!(var_reg.is_var());
    assert!(!var_reg.is_addr());
    assert_eq!(var_reg.binding(), Some(VarId(5)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(Addr(0));
    assert_eq!(var_reg.0, 0);
    assert!(var_reg.is_bound());
    assert!(!var_reg.is_var());
    assert!(var_reg.is_addr());
    assert_eq!(var_reg.binding(), Some(Addr(0)));

    let mut var_reg = VarReg::UNBOUND;
    var_reg.bind(Addr(5));
    assert_eq!(var_reg.0, 5);
    assert!(var_reg.is_bound());
    assert!(!var_reg.is_var());
    assert!(var_reg.is_addr());
    assert_eq!(var_reg.binding(), Some(Addr(5)));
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
fn binding() {
    let var_reg = VarReg(5);
    assert_eq!(var_reg.binding(), Some(Addr(5)));

    let var_reg = VarReg(5 | VAR_MASK);
    assert_eq!(var_reg.binding(), Some(VarId(5)));

    let var_reg = VarReg::UNBOUND;
    assert_eq!(var_reg.binding(), None);
}

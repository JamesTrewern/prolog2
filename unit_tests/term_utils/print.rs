use crate::heap::test_prog;
use crate::test_helpers::test_symbols;

use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::heap::{QueryHeap, Tag::*, EMPTY_LIS, LIS};
use crate::term_utils::*;

#[test]
fn dereference() {
    let prog = test_prog();
    let symbols = test_symbols();
    let f = symbols.set_const("f");
    let a = symbols.set_const("a");

    let mut heap = QueryHeap::new(prog);
    heap.var_regs.extend_from_slice(&[
        VarId(1).into(),
        VarId(2).into(),
        Addr(3).into(),
        VarReg::UNBOUND,
    ]);

    heap.cells = vec![(Var, 0), (Var, 1), (Var, 2), (Var, 3)];
    assert_eq!(heap.term_string(0, symbols), "Ref_3");

    heap.cells = vec![(Var, 0), (Var, 1), (Var, 2), (Arg, 0)];
    assert_eq!(heap.term_string(0, symbols), "A");

    heap.cells = vec![(Var, 0), (Var, 1), (Var, 2), (Con, a)];
    assert_eq!(heap.term_string(0, symbols), "a");

    heap.cells = vec![
        (Var, 0),
        (Var, 1),
        (Var, 2),
        (Comp, 3),
        (Con, f),
        (Con, a),
        (Var, 3),
    ];
    assert_eq!(heap.term_string(0, symbols), "f(a,Ref_3)");

    heap.cells = vec![(Var, 0), (Var, 1), (Var, 2), (Tup, 2), (Con, a), (Var, 3)];
    assert_eq!(heap.term_string(0, symbols), "(a,Ref_3)");

    heap.cells = vec![(Var, 0), (Var, 1), (Var, 2), (Set, 2), (Con, a), (Var, 3)];
    assert_eq!(heap.term_string(0, symbols), "{a,Ref_3}");

    heap.cells = vec![
        (Var, 0),
        (Var, 1),
        (Var, 2),
        LIS,
        (Con, a),
        LIS,
        (Var, 3),
        EMPTY_LIS,
    ];
    assert_eq!(heap.term_string(0, symbols), "[a,Ref_3]");
}

#[test]
fn an_invented_symbol_is_named_by_its_number() {
    let symbols = &crate::app::SymbolDB::new();
    let constant = symbols.set_const("named");
    let first = symbols.next_inv();
    let second = symbols.next_inv();

    assert_eq!(const_string(constant, symbols), "named");
    assert_eq!(const_string(first, symbols), "pred_0");
    assert_eq!(const_string(second, symbols), "pred_1");
}

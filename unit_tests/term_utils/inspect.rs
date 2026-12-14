use crate::heap::test_prog;
use crate::test_helpers::test_symbols;

use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::heap::{QueryHeap, Tag::*};
use crate::term_utils::*;

#[test]
fn str_symbol_arity() {
    let prog = test_prog();
    let symbols = test_symbols();
    let p = symbols.set_const("p");
    let f = symbols.set_const("f");
    let a = symbols.set_const("a");

    let mut heap = QueryHeap::new(prog, None);

    //p(a)
    heap.cells = vec![(Comp, 2), (Con, p), (Con, a)];
    assert_eq!(heap.symbol_arity(0), (p, 1));

    //p
    heap.cells = vec![(Con, p)];
    assert_eq!(heap.symbol_arity(0), (p, 0));

    // p(f(a),f(a))
    heap.cells = vec![
        (Comp, 3),
        (Con, p),
        (Comp, 2),
        (Con, f),
        (Con, a),
        (Comp, 2),
        (Con, f),
        (Con, a),
    ];
    assert_eq!(heap.symbol_arity(0), (p, 2));
    assert_eq!(heap.symbol_arity(2), (f, 1));
    assert_eq!(heap.symbol_arity(5), (f, 1));

    //Arg
    heap.cells = vec![(Comp, 2), (Arg, 0), (Con, a)];
    assert_eq!(heap.symbol_arity(0), (0, 1));

    //Var chain to con
    heap.cells = vec![(Con, p), (Comp, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), Addr(0).into()];
    assert_eq!(heap.symbol_arity(1), (p, 1));

    //Unbound var + chain to unbound var
    heap.cells = vec![(Comp, 2), (Var, 0), (Con, a), (Comp, 2), (Var, 1), (Var, 2)];
    heap.var_regs = vec![VarReg::UNBOUND, VarId(2).into(), VarReg::UNBOUND];
    assert_eq!(heap.symbol_arity(0), (0, 1));
    assert_eq!(heap.symbol_arity(3), (0, 1));
}

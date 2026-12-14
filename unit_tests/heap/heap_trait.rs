use crate::heap::test_prog;

use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::heap::{query_heap::QueryHeap, Heap};

#[test]
fn var_deref() {
    let prog = test_prog();
    let mut heap = QueryHeap::new(prog, None);
    heap.var_regs.extend_from_slice(&[
        VarId(1).into(),
        VarId(2).into(),
        Addr(3).into(),
        VarId(4).into(),
        VarId(5).into(),
        VarReg::UNBOUND,
    ]);

    assert_eq!(Addr(3), heap.var_deref(0));
    assert_eq!(Addr(3), heap.var_deref(1));
    assert_eq!(Addr(3), heap.var_deref(2));
    assert_eq!(VarId(5), heap.var_deref(3));
    assert_eq!(VarId(5), heap.var_deref(4));
    assert_eq!(VarId(5), heap.var_deref(5));
}

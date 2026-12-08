use super::*;
use crate::heap::{test_prog, QueryHeap};
use crate::substitution::{VarBind::VarId, VarReg};

#[test]
fn invented_predicates_are_compared_through_aliases() {
    // Unifying two predicate variables aliases one to the other, so
    // either id names the invented predicate.
    let mut heap = QueryHeap::new(test_prog(), None);
    heap.var_regs = vec![VarReg::UNBOUND; 3];
    heap.var_regs[1] = VarId(0).into();

    let mut h = ActiveHypothesis::default();
    assert!(h.add_invented_pred(&heap, 1));
    assert!(h.is_invented_pred(&heap, 0));
    assert!(!h.is_invented_pred(&heap, 2));
}

#[test]
fn re_registering_an_aliased_variable_is_a_no_op() {
    let mut heap = QueryHeap::new(test_prog(), None);
    heap.var_regs = vec![VarReg::UNBOUND; 2];
    heap.var_regs[1] = VarId(0).into();

    let mut h = ActiveHypothesis::default();
    assert!(h.add_invented_pred(&heap, 0));
    assert!(
        !h.add_invented_pred(&heap, 0),
        "the same variable must not be recorded twice"
    );
    assert_eq!(h.invented_pred_count(), 1);
}

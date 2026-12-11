use super::head_is_invented;
use crate::bindings::{
    Substitution,
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::test_helpers::test_symbols;
use crate::{
    heap::{
        test_prog, Heap, QueryHeap,
        Tag::{Arg, Comp, Con},
    },
    hypothesis::ActiveHypothesis,
};

/// A template head `P(X)` with `P` at arg 1, and two query variables.
fn template_head(heap: &mut QueryHeap) -> usize {
    heap.cells = vec![(Comp, 2), (Arg, 1), (Arg, 0)];
    heap.var_regs = vec![VarReg::UNBOUND, VarReg::UNBOUND];
    0
}

#[test]
fn a_head_bound_to_an_invented_predicate_variable_is_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(0));
    assert!(head_is_invented(&heap, &hypothesis, &substitution, head));

    // Another variable, not invented.
    substitution.set_arg(1, VarId(1));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_head_register_recorded_before_its_variable_was_bound_is_dereferenced() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);
    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(1));

    // Variable 1 now stands for the invented predicate.
    heap.var_regs[1] = VarId(0).into();
    assert!(head_is_invented(&heap, &hypothesis, &substitution, head));

    // Bound to a constant since, the predicate is no longer invented.
    let p = test_symbols().set_const("step_tests_p");
    let p_addr = heap.heap_push((Con, p));
    heap.var_regs[0] = Addr(p_addr).into();
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_head_bound_to_a_constant_is_not_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let p = test_symbols().set_const("step_tests_p");
    let p_addr = heap.heap_push((Con, p));
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, Addr(p_addr));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_constant_headed_template_is_not_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let p = test_symbols().set_const("step_tests_p");
    heap.cells = vec![(Comp, 2), (Con, p), (Arg, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(0));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, 0));
}

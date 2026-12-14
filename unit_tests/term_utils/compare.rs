use crate::heap::test_prog;
use crate::test_helpers::test_symbols;

use crate::bindings::{VarBind, VarReg};
use crate::heap::{Cell, Heap, QueryHeap, Tag::*, EMPTY_LIS, LIS};
use crate::term_utils::*;

fn con(name: &str) -> Cell {
    let _prog = test_prog();
    let symbols = test_symbols();
    (Con, symbols.set_const(name))
}

/// Lay `cells` on a fresh heap and return the address they start at.
fn push(heap: &mut QueryHeap, cells: &[Cell]) -> usize {
    let addr = heap.heap_len();
    for &cell in cells {
        heap.heap_push(cell);
    }
    addr
}

fn heap() -> QueryHeap<'static> {
    QueryHeap::new(test_prog(), None)
}

#[test]
fn atoms_compare_by_symbol() {
    let mut heap = heap();
    let a = push(&mut heap, &[con("a")]);
    let same = push(&mut heap, &[con("a")]);
    let other = push(&mut heap, &[con("b")]);

    assert!(heap.term_equal(a, same));
    assert!(!heap.term_equal(a, other));
}

/// The case that used to be wrong: two compounds of the same arity were
/// reported equal whatever their functors or arguments, because only the
/// header cells were ever compared.
#[test]
fn compounds_of_equal_arity_compare_their_contents() {
    let mut heap = heap();
    let f_a = push(&mut heap, &[(Comp, 2), con("f"), con("a")]);
    let f_a_again = push(&mut heap, &[(Comp, 2), con("f"), con("a")]);
    let g_b = push(&mut heap, &[(Comp, 2), con("g"), con("b")]);
    let f_b = push(&mut heap, &[(Comp, 2), con("f"), con("b")]);

    assert!(heap.term_equal(f_a, f_a_again));
    assert!(!heap.term_equal(f_a, g_b), "different functor");
    assert!(!heap.term_equal(f_a, f_b), "different argument");
}

#[test]
fn compounds_of_different_arity_differ() {
    let mut heap = heap();
    let f_a = push(&mut heap, &[(Comp, 2), con("f"), con("a")]);
    let f_a_b = push(&mut heap, &[(Comp, 3), con("f"), con("a"), con("b")]);
    assert!(!heap.term_equal(f_a, f_a_b));
}

#[test]
fn nested_compounds_compare_all_the_way_down() {
    let mut heap = heap();
    let outer = push(
        &mut heap,
        &[(Comp, 2), con("f"), (Comp, 2), con("g"), con("a")],
    );
    let same = push(
        &mut heap,
        &[(Comp, 2), con("f"), (Comp, 2), con("g"), con("a")],
    );
    let inner_differs = push(
        &mut heap,
        &[(Comp, 2), con("f"), (Comp, 2), con("g"), con("b")],
    );

    assert!(heap.term_equal(outer, same));
    assert!(!heap.term_equal(outer, inner_differs));
}

/// Sets are unordered, so equality has to match elements in any order.
#[test]
fn sets_compare_regardless_of_order() {
    let mut heap = heap();
    let a_b = push(&mut heap, &[(Set, 2), con("a"), con("b")]);
    let b_a = push(&mut heap, &[(Set, 2), con("b"), con("a")]);
    let a_c = push(&mut heap, &[(Set, 2), con("a"), con("c")]);

    assert!(heap.term_equal(a_b, b_a));
    assert!(!heap.term_equal(a_b, a_c));
}

/// A set holding multi-cell elements: its members have to be found by
/// walking each one's length, not by assuming a cell apiece.
#[test]
fn sets_of_compounds_compare_regardless_of_order() {
    let mut heap = heap();
    let f_a_then_g_b = push(
        &mut heap,
        &[
            (Set, 2),
            (Comp, 2),
            con("f"),
            con("a"),
            (Comp, 2),
            con("g"),
            con("b"),
        ],
    );
    let g_b_then_f_a = push(
        &mut heap,
        &[
            (Set, 2),
            (Comp, 2),
            con("g"),
            con("b"),
            (Comp, 2),
            con("f"),
            con("a"),
        ],
    );
    let differs = push(
        &mut heap,
        &[
            (Set, 2),
            (Comp, 2),
            con("f"),
            con("a"),
            (Comp, 2),
            con("g"),
            con("c"),
        ],
    );

    assert!(heap.term_equal(f_a_then_g_b, g_b_then_f_a));
    assert!(!heap.term_equal(f_a_then_g_b, differs));
}

#[test]
fn sets_of_different_size_differ() {
    let mut heap = heap();
    let two = push(&mut heap, &[(Set, 2), con("a"), con("b")]);
    let one = push(&mut heap, &[(Set, 1), con("a")]);
    assert!(!heap.term_equal(two, one));
}

#[test]
fn lists_compare_element_by_element() {
    let mut heap = heap();
    let a_b = push(&mut heap, &[LIS, con("a"), LIS, con("b"), EMPTY_LIS]);
    let same = push(&mut heap, &[LIS, con("a"), LIS, con("b"), EMPTY_LIS]);
    let reversed = push(&mut heap, &[LIS, con("b"), LIS, con("a"), EMPTY_LIS]);
    let shorter = push(&mut heap, &[LIS, con("a"), EMPTY_LIS]);

    assert!(heap.term_equal(a_b, same));
    assert!(!heap.term_equal(a_b, reversed), "lists are ordered");
    assert!(!heap.term_equal(a_b, shorter));
}

#[test]
fn lists_of_compounds_compare_their_elements() {
    let mut heap = heap();
    let cells = |last: &str| {
        vec![
            LIS,
            (Comp, 2),
            con("f"),
            con("a"),
            LIS,
            con(last),
            EMPTY_LIS,
        ]
    };
    let first = push(&mut heap, &cells("b"));
    let same = push(&mut heap, &cells("b"));
    let differs = push(&mut heap, &cells("c"));

    assert!(heap.term_equal(first, same));
    assert!(!heap.term_equal(first, differs));
}

/// Equal text is interned once, so equal strings have equal cells.
#[test]
fn equal_strings_are_equal_terms() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let hi = symbols.set_string("hi");
    let hi_again = symbols.set_string("hi");
    let ho = symbols.set_string("ho");
    let first = push(&mut heap, &[(Stri, hi)]);
    let same = push(&mut heap, &[(Stri, hi_again)]);
    let other = push(&mut heap, &[(Stri, ho)]);

    assert!(heap.term_equal(first, same));
    assert!(!heap.term_equal(first, other));
}

/// Bindings live in the registers, not the cells, so `(Var, i)` and
/// `(Var, j)` are different cells even when `i` is aliased to `j`. The
/// walk reports both under the representative, which is the only reason
/// they compare equal.
#[test]
fn variables_aliased_to_one_representative_compare_equal() {
    let mut heap = heap();
    let j = heap.new_var(VarReg::UNBOUND);
    let i = heap.new_var(VarReg::UNBOUND);
    heap.bind(i, VarBind::VarId(j));

    let cell_i = push(&mut heap, &[(Var, i)]);
    let cell_j = push(&mut heap, &[(Var, j)]);

    assert!(heap.term_equal(cell_i, cell_j));
    assert!(heap.term_equal(cell_j, cell_i), "and the other way round");
}

#[test]
fn distinct_unbound_variables_differ() {
    let mut heap = heap();
    let i = heap.new_var(VarReg::UNBOUND);
    let j = heap.new_var(VarReg::UNBOUND);

    let cell_i = push(&mut heap, &[(Var, i)]);
    let cell_j = push(&mut heap, &[(Var, j)]);

    assert!(!heap.term_equal(cell_i, cell_j));
}

/// The same aliasing, nested inside a term the walk has to recurse into.
#[test]
fn aliased_variables_inside_a_compound_compare_equal() {
    let mut heap = heap();
    let j = heap.new_var(VarReg::UNBOUND);
    let i = heap.new_var(VarReg::UNBOUND);
    let unrelated = heap.new_var(VarReg::UNBOUND);
    heap.bind(i, VarBind::VarId(j));

    let f_i = push(&mut heap, &[(Comp, 2), con("f"), (Var, i)]);
    let f_j = push(&mut heap, &[(Comp, 2), con("f"), (Var, j)]);
    let f_other = push(&mut heap, &[(Comp, 2), con("f"), (Var, unrelated)]);

    assert!(heap.term_equal(f_i, f_j));
    assert!(!heap.term_equal(f_i, f_other));
}

#[test]
fn a_bound_variable_compares_as_the_term_it_names() {
    let mut heap = heap();
    let f_a = push(&mut heap, &[(Comp, 2), con("f"), con("a")]);
    let var_id = heap.set_var(None);
    let var_cell = push(&mut heap, &[(Var, var_id)]);
    heap.bind(var_id, VarBind::Addr(f_a));

    assert!(heap.term_equal(var_cell, f_a));
}

use super::*;
use crate::heap::{Cell, Heap, QueryHeap};
use crate::test_helpers::test_symbols;

fn con_cell(name: &str) -> Cell {
    (Con, test_symbols().insert_const(name))
}

/// `f(a)` laid out as the cells of a finished term.
fn compound_cells() -> Vec<Cell> {
    vec![(Comp, 2), con_cell("f"), con_cell("a")]
}

#[test]
fn a_list_can_be_built_from_cells() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let list = build_list(&mut heap, &[con_cell("a"), con_cell("b")], symbols);
    assert_eq!(heap.term_string(list, symbols), "[a,b]");
}

#[test]
fn a_list_can_be_built_from_addresses() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let a = push_const(&mut heap, "a", symbols);
    let b = push_const(&mut heap, "b", symbols);
    let list = build_list(&mut heap, &[a, b], symbols);
    assert_eq!(heap.term_string(list, symbols), "[a,b]");
}

/// The `[Cell]` impl, reached through the blanket impl for references, is
/// what allows an element that is itself several cells.
#[test]
fn a_list_can_be_built_from_prebuilt_terms() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let term = compound_cells();
    let list = build_list(&mut heap, &[term.as_slice(), term.as_slice()], symbols);
    assert_eq!(heap.term_string(list, symbols), "[f(a),f(a)]");
}

#[test]
fn an_empty_list_is_the_empty_list() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let list = build_list(&mut heap, &[] as &[Cell], symbols);
    assert_eq!(heap.term_string(list, symbols), "[]");
}

#[test]
fn a_compound_takes_its_functor_first() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let comp = build_compound(
        &mut heap,
        &[con_cell("f"), con_cell("a"), con_cell("b")],
        symbols,
    );
    assert_eq!(heap.term_string(comp, symbols), "f(a,b)");
}

#[test]
fn a_tuple_holds_its_elements() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let tuple = build_tuple(&mut heap, &[con_cell("a"), con_cell("b")], symbols);
    assert_eq!(heap.term_string(tuple, symbols), "(a,b)");
}

/// Two addresses holding the same atom are distinct addresses but the
/// same term, so only one survives.
#[test]
fn a_set_drops_duplicate_atoms() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let first_a = push_const(&mut heap, "a", symbols);
    let b = push_const(&mut heap, "b", symbols);
    let second_a = push_const(&mut heap, "a", symbols);

    let set = build_set(&mut heap, &[first_a, b, second_a], symbols);
    assert_eq!(heap.term_string(set, symbols), "{a,b}");
}

/// The interesting case for the rollback: a duplicate that occupies more
/// than one cell has to be removed from the heap in full, and the header
/// must still report the surviving count.
#[test]
fn a_set_drops_duplicate_compound_terms() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let term = compound_cells();

    let set = build_set(
        &mut heap,
        &[term.as_slice(), term.as_slice(), term.as_slice()],
        symbols,
    );
    assert_eq!(heap.term_string(set, symbols), "{f(a)}");

    // Header plus exactly one copy of `f(a)`: nothing from the rolled
    // back duplicates is left behind.
    assert_eq!(heap.heap_len(), set + 1 + term.len());
}

/// Distinct compound elements must both survive -- the dedup check has
/// to compare whole terms, not just their first cell.
#[test]
fn a_set_keeps_distinct_compound_terms() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let f_a: Vec<Cell> = vec![(Comp, 2), con_cell("f"), con_cell("a")];
    let g_b: Vec<Cell> = vec![(Comp, 2), con_cell("g"), con_cell("b")];

    let set = build_set(&mut heap, &[f_a.as_slice(), g_b.as_slice()], symbols);
    assert_eq!(heap.term_string(set, symbols), "{f(a),g(b)}");
}

#[test]
fn a_set_of_distinct_terms_keeps_all_of_them() {
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(&[]);
    let set = build_set(
        &mut heap,
        &[con_cell("a"), con_cell("b"), con_cell("c")],
        symbols,
    );
    assert_eq!(heap.term_string(set, symbols), "{a,b,c}");
}

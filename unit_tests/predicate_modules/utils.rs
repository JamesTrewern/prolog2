use super::*;
use crate::heap::test_prog;
use crate::heap::{Cell, Heap, ProgramHeap, QueryHeap};
use crate::test_helpers::test_symbols;

fn con_cell(_prog: &ProgramHeap, name: &str) -> Cell {
    (Con, test_symbols().set_const(name))
}

/// `f(a)` laid out as the cells of a finished term.
fn compound_cells(prog: &ProgramHeap) -> Vec<Cell> {
    vec![(Comp, 2), con_cell(prog, "f"), con_cell(prog, "a")]
}

#[test]
fn a_list_can_be_built_from_cells() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let list = build_list(
        &mut heap,
        &[con_cell(prog, "a"), con_cell(prog, "b")],
        symbols,
    );
    assert_eq!(heap.term_string(list, symbols), "[a,b]");
}

#[test]
fn a_list_can_be_built_from_addresses() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let a = push_const(&mut heap, "a", symbols);
    let b = push_const(&mut heap, "b", symbols);
    let list = build_list(&mut heap, &[a, b], symbols);
    assert_eq!(heap.term_string(list, symbols), "[a,b]");
}

/// The `[Cell]` impl, reached through the blanket impl for references, is
/// what allows an element that is itself several cells.
#[test]
fn a_list_can_be_built_from_prebuilt_terms() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let term = compound_cells(prog);
    let list = build_list(&mut heap, &[term.as_slice(), term.as_slice()], symbols);
    assert_eq!(heap.term_string(list, symbols), "[f(a),f(a)]");
}

#[test]
fn an_empty_list_is_the_empty_list() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let list = build_list(&mut heap, &[] as &[Cell], symbols);
    assert_eq!(heap.term_string(list, symbols), "[]");
}

#[test]
fn a_compound_takes_its_functor_first() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let comp = build_compound(
        &mut heap,
        &[
            con_cell(prog, "f"),
            con_cell(prog, "a"),
            con_cell(prog, "b"),
        ],
        symbols,
    );
    assert_eq!(heap.term_string(comp, symbols), "f(a,b)");
}

#[test]
fn a_tuple_holds_its_elements() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let tuple = build_tuple(
        &mut heap,
        &[con_cell(prog, "a"), con_cell(prog, "b")],
        symbols,
    );
    assert_eq!(heap.term_string(tuple, symbols), "(a,b)");
}

/// Two addresses holding the same atom are distinct addresses but the
/// same term, so only one survives.
#[test]
fn a_set_drops_duplicate_atoms() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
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
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let term = compound_cells(prog);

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
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let f_a: Vec<Cell> = vec![(Comp, 2), con_cell(prog, "f"), con_cell(prog, "a")];
    let g_b: Vec<Cell> = vec![(Comp, 2), con_cell(prog, "g"), con_cell(prog, "b")];

    let set = build_set(&mut heap, &[f_a.as_slice(), g_b.as_slice()], symbols);
    assert_eq!(heap.term_string(set, symbols), "{f(a),g(b)}");
}

#[test]
fn a_set_of_distinct_terms_keeps_all_of_them() {
    let prog = test_prog();
    let symbols = test_symbols();
    let mut heap = QueryHeap::new(prog, None);
    let set = build_set(
        &mut heap,
        &[
            con_cell(prog, "a"),
            con_cell(prog, "b"),
            con_cell(prog, "c"),
        ],
        symbols,
    );
    assert_eq!(heap.term_string(set, symbols), "{a,b,c}");
}

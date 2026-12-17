use crate::heap::test_prog;
use crate::test_helpers::{parse_goals, parse_goals_vars, parse_term, test_symbols};

use crate::bindings::VarBind;
use crate::heap::{Heap, QueryHeap};
use crate::term_utils::*;

fn heap() -> QueryHeap<'static> {
    QueryHeap::new(test_prog())
}

/// Build `term`, written as `f(X, a).`, and return where it starts.
fn term(heap: &mut QueryHeap, term: &str) -> usize {
    parse_term(heap, term, test_symbols())
}

/// Whether the two terms, each built on its own, are equal.
fn equal(first: &str, second: &str) -> bool {
    let mut heap = heap();
    let first = term(&mut heap, first);
    let second = term(&mut heap, second);
    heap.term_equal(first, second)
}

#[test]
fn atoms_compare_by_symbol() {
    assert!(equal("a.", "a."));
    assert!(!equal("a.", "b."));
}

/// The case that used to be wrong: two compounds of the same arity were
/// reported equal whatever their functors or arguments, because only the
/// header cells were ever compared.
#[test]
fn compounds_of_equal_arity_compare_their_contents() {
    assert!(equal("f(a).", "f(a)."));
    assert!(!equal("f(a).", "g(b)."), "different functor");
    assert!(!equal("f(a).", "f(b)."), "different argument");
}

#[test]
fn compounds_of_different_arity_differ() {
    assert!(!equal("f(a).", "f(a,b)."));
}

#[test]
fn nested_compounds_compare_all_the_way_down() {
    assert!(equal("f(g(a)).", "f(g(a))."));
    assert!(!equal("f(g(a)).", "f(g(b))."));
}

/// Sets are unordered, so equality has to match elements in any order.
#[test]
fn sets_compare_regardless_of_order() {
    assert!(equal("{a,b}.", "{b,a}."));
    assert!(!equal("{a,b}.", "{a,c}."));
}

/// A set holding multi-cell elements: its members have to be found by
/// walking each one's length, not by assuming a cell apiece.
#[test]
fn sets_of_compounds_compare_regardless_of_order() {
    assert!(equal("{f(a),g(b)}.", "{g(b),f(a)}."));
    assert!(!equal("{f(a),g(b)}.", "{f(a),g(c)}."));
}

#[test]
fn sets_of_different_size_differ() {
    assert!(!equal("{a,b}.", "{a}."));
}

#[test]
fn lists_compare_element_by_element() {
    assert!(equal("[a,b].", "[a,b]."));
    assert!(!equal("[a,b].", "[b,a]."), "lists are ordered");
    assert!(!equal("[a,b].", "[a]."));
}

#[test]
fn lists_of_compounds_compare_their_elements() {
    assert!(equal("[f(a),b].", "[f(a),b]."));
    assert!(!equal("[f(a),b].", "[f(a),c]."));
}

/// Equal text is interned once, so equal strings have equal cells.
#[test]
fn equal_strings_are_equal_terms() {
    assert!(equal("\"hi\".", "\"hi\"."));
    assert!(!equal("\"hi\".", "\"ho\"."));
}

/// Bindings live in the registers, not the cells, so `(Var, i)` and
/// `(Var, j)` are different cells even when `i` is aliased to `j`. The
/// walk reports both under the representative, which is the only reason
/// they compare equal.
#[test]
fn variables_aliased_to_one_representative_compare_equal() {
    let mut heap = heap();
    let (goals, [i, j]) = parse_goals_vars(&mut heap, "f(I), f(J).", test_symbols());
    let (cell_i, cell_j) = (goals[0] + 2, goals[1] + 2);
    heap.bind(i, VarBind::VarId(j));

    assert!(heap.term_equal(cell_i, cell_j));
    assert!(heap.term_equal(cell_j, cell_i), "and the other way round");
}

#[test]
fn distinct_unbound_variables_differ() {
    let mut heap = heap();
    let goals = parse_goals(&mut heap, "f(I), f(J).", test_symbols());

    assert!(!heap.term_equal(goals[0] + 2, goals[1] + 2));
    assert!(!heap.term_equal(goals[0], goals[1]));
}

/// The same aliasing, nested inside a term the walk has to recurse into.
#[test]
fn aliased_variables_inside_a_compound_compare_equal() {
    let mut heap = heap();
    let (goals, [i, j, _]) =
        parse_goals_vars(&mut heap, "f(I), f(J), f(Unrelated).", test_symbols());
    heap.bind(i, VarBind::VarId(j));

    assert!(heap.term_equal(goals[0], goals[1]));
    assert!(!heap.term_equal(goals[0], goals[2]));
}

#[test]
fn a_bound_variable_compares_as_the_term_it_names() {
    let mut heap = heap();
    let (goals, [x]) = parse_goals_vars(&mut heap, "f(a), g(X).", test_symbols());
    let (f_a, var_cell) = (goals[0], goals[1] + 2);
    heap.bind(x, VarBind::Addr(f_a));

    assert!(heap.term_equal(var_cell, f_a));
}

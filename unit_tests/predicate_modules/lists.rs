use super::{
    super::{DEFAULTS, MATHS, META_PREDICATES},
    LISTS,
};
use crate::test_helpers::TestWrapper;

fn tw() -> TestWrapper {
    TestWrapper::new(&[DEFAULTS, LISTS, MATHS, META_PREDICATES])
}

// ── length/2 ──────────────────────────────────────────────────────────

#[test]
fn length_bind() {
    let tw = tw();
    tw.assert_binding("length([a, b, c], N).", ("N", "3"));
    tw.assert_binding("length([], N).", ("N", "0"));
    tw.assert_binding("length([1, 2], N).", ("N", "2"));
}

#[test]
fn length_check() {
    let tw = tw();
    tw.assert_true("length([a, b, c], 3).");
    tw.assert_false("length([a, b, c], 2).");
    tw.assert_false("length([a, b, c], 4).");
    tw.assert_true("length([], 0).");
}

#[test]
fn length_fails_non_list() {
    let tw = tw();
    tw.assert_false("length(hello, N).");
    tw.assert_false("length(42, N).");
}

#[test]
fn length_fails_partial_list() {
    let tw = tw();
    tw.assert_false("length([a|_], N).");
}

// ── sort/2 ────────────────────────────────────────────────────────────

#[test]
fn sort_integers() {
    let tw = tw();
    tw.assert_binding("sort([3, 1, 2], X).", ("X", "[1,2,3]"));
    tw.assert_binding("sort([1], X).", ("X", "[1]"));
}

#[test]
fn sort_floats() {
    let tw = tw();
    tw.assert_binding("sort([3.5, 1.5, 2.5], X).", ("X", "[1.5,2.5,3.5]"));
}

#[test]
fn sort_atoms() {
    let tw = tw();
    tw.assert_binding("sort([b, a, c], X).", ("X", "[a,b,c]"));
    tw.assert_binding("sort([c, b, a], X).", ("X", "[a,b,c]"));
}

#[test]
fn sort_empty() {
    let tw = tw();
    tw.assert_binding("sort([], X).", ("X", "[]"));
}

#[test]
fn sort_already_sorted() {
    let tw = tw();
    tw.assert_binding("sort([1, 2, 3], X).", ("X", "[1,2,3]"));
}

#[test]
fn sort_fails_mixed() {
    let tw = tw();
    tw.assert_false("sort([1, a, 2], X).");
}

#[test]
fn sort_fails_partial_list() {
    let tw = tw();
    tw.assert_false("sort([a|_], X).");
}

// ── member/2 (Prolog-defined) ─────────────────────────────────────────

#[test]
fn member_check() {
    let tw = tw();
    tw.assert_true("member(a, [a, b, c]).");
    tw.assert_true("member(b, [a, b, c]).");
    tw.assert_false("member(d, [a, b, c]).");
}

#[test]
fn member_enumerate() {
    let tw = tw();
    let results = tw.all_bindings("member(X, [a, b, c]).", "X");
    assert_eq!(results.len(), 3);
    assert!(results.contains(&"a".to_string()));
    assert!(results.contains(&"b".to_string()));
    assert!(results.contains(&"c".to_string()));
}

#[test]
fn list_for_all() {
    let tw = tw();
    tw.assert_true("list_for_all([2,3,4],'<'(1)).");
}

#[test]
fn count_true() {
    let tw = tw();
    tw.assert_true("count_true([2,3,4],'<'(2),N).");
    let mut results = tw.all_bindings("count_true([X, b, c], nonvar, N).", "N");
    assert_eq!(results.pop().unwrap(), "2");
}

// ── arguments reached through a binding ───────────────────────────────

#[test]
fn a_list_bound_to_a_variable_is_read() {
    let tw = tw();
    tw.assert_binding("X = [2,1,3], sort(X, Y).", ("Y", "[1,2,3]"));
    tw.assert_binding("X = [a,b], length(X, N).", ("N", "2"));
}

#[test]
fn a_bound_tail_is_followed() {
    let tw = tw();
    tw.assert_binding("T = [b,c], length([a|T], N).", ("N", "3"));
    tw.assert_false("length([a|T], N).");
}

#[test]
fn sort_reads_elements_bound_to_variables() {
    let tw = tw();
    tw.assert_binding("X = 2, sort([X,1,3], Y).", ("Y", "[1,2,3]"));
    tw.assert_binding("X = b, sort([c,X,a], Y).", ("Y", "[a,b,c]"));
}

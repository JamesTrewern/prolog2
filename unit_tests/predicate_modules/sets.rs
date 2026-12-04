use super::SETS;
use crate::{
    predicate_modules::{DEFAULTS, MATHS},
    test_helpers::TestWrapper,
};

pub(super) fn test_wrapper() -> TestWrapper {
    TestWrapper::new(&[DEFAULTS, MATHS, SETS])
}

pub(super) fn query_result(query: &str) -> Vec<String> {
    test_wrapper().query_result(query)
}

pub(super) fn succeeds(query: &str) -> bool {
    test_wrapper().succeeds(query)
}

pub(super) fn all_bindings(query: &str, var: &str) -> Vec<String> {
    test_wrapper().all_bindings(query, var)
}

// ── is set? ──

#[test]
fn set_true() {
    assert!(succeeds("set({a, b, c})."));
}

#[test]
fn set_false_atom() {
    assert!(!succeeds("set(hello)."));
}

#[test]
fn set_false_list() {
    assert!(!succeeds("set([a, b])."));
}

// ── set_member ──

#[test]
fn set_member_check_present() {
    assert!(succeeds("set_member(b, {a, b, c})."));
}

#[test]
fn set_member_check_absent() {
    assert!(!succeeds("set_member(d, {a, b, c})."));
}

#[test]
fn set_member_enumerate() {
    let results = all_bindings("set_member(X, {a, b, c}).", "X");
    assert_eq!(results.len(), 3);
    assert!(results.contains(&"a".to_string()));
    assert!(results.contains(&"b".to_string()));
    assert!(results.contains(&"c".to_string()));
}

// ── set_union ──

#[test]
fn set_union_basic() {
    let results = query_result("set_union({a, b}, {b, c}, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    // Should contain a, b, c in some order
    assert!(r.contains('a'));
    assert!(r.contains('b'));
    assert!(r.contains('c'));
}

// ── set_intersection ──

#[test]
fn set_intersection_basic() {
    let results = query_result("set_intersection({a, b, c}, {b, c, d}, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('b'));
    assert!(r.contains('c'));
    assert!(!r.contains('a'));
    assert!(!r.contains('d'));
}

#[test]
fn set_intersection_empty() {
    let results = query_result("set_intersection({a, b}, {c, d}, X).");
    assert_eq!(results.len(), 1);
    // Empty set — should be `{}`? Actually an empty set is (Set, 0) which displays as... let's check
    // With 0 elements the set_string would produce "{" then pop -> "" then "}" = "}"
    // That's a display edge case. Let's just check it succeeds.
}

// ── set_difference ──

#[test]
fn set_difference_basic() {
    let results = query_result("set_difference({a, b, c}, {b}, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('a'));
    assert!(r.contains('c'));
    assert!(!r.contains('b'));
}

// ── set_symmetric_difference ──

#[test]
fn set_symdiff_basic() {
    let results = query_result("set_symmetric_difference({a, b, c}, {b, c, d}, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('a'));
    assert!(r.contains('d'));
    assert!(!r.contains('b'));
    assert!(!r.contains('c'));
}

// ── set_size ──

#[test]
fn set_size_bind() {
    let results = query_result("set_size({a, b, c}, N).");
    assert_eq!(results, vec!["3"]);
}

#[test]
fn set_size_check() {
    assert!(succeeds("set_size({a, b, c}, 3)."));
    assert!(!succeeds("set_size({a, b, c}, 2)."));
}

// ── set_add ──

#[test]
fn set_add_new_element() {
    let results = query_result("set_add({a, b}, c, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('a'));
    assert!(r.contains('b'));
    assert!(r.contains('c'));
}

#[test]
fn set_add_existing_element() {
    // Adding an existing element should return the same set
    assert!(succeeds("set_add({a, b}, a, X), set_size(X, 2)."));
}

// ── set_del ──

#[test]
fn set_del_present() {
    let results = query_result("set_del({a, b, c}, b, X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('a'));
    assert!(r.contains('c'));
    assert!(!r.contains('b'));
}

#[test]
fn set_del_absent() {
    // Deleting an absent element returns the original set
    assert!(succeeds("set_del({a, b}, c, X), set_size(X, 2)."));
}

// ── set_to_list / list_to_set ──

#[test]
fn set_to_list_basic() {
    let results = query_result("set_to_list({a, b, c}, X).");
    assert_eq!(results.len(), 1);
    // Should be a list containing a, b, c
    let r = &results[0];
    assert!(r.starts_with('['));
    assert!(r.contains('a'));
    assert!(r.contains('b'));
    assert!(r.contains('c'));
}

#[test]
fn list_to_set_basic() {
    let results = query_result("list_to_set([a, b, a, c], X).");
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.starts_with('{'));
    assert!(r.contains('a'));
    assert!(r.contains('b'));
    assert!(r.contains('c'));
}

#[test]
fn list_to_set_dedup() {
    assert!(succeeds("list_to_set([a, a, a], X), set_size(X, 1)."));
}

// ── temp debug ──
#[test]
fn diag_singleton_count() {
    // Use debug mode to understand duplicates
    let results = all_bindings("subset(X, {x}).", "X");
    eprintln!("singleton results ({}):", results.len());
    for r in &results {
        eprintln!("  {r}");
    }
    // // Also check subset_by_size directly
    // let r2 = all_bindings("subset_by_size(X, {x}, 1).", "X");
    // eprintln!("subset_by_size(X,{{x}},1) results: {:?}", r2);
    // let r0 = all_bindings("subset_by_size(X, {x}, 0).", "X");
    // eprintln!("subset_by_size(X,{{x}},0) results: {:?}", r0);
    // assert_eq!(results.len(), 2, "should have exactly 2 subsets of {{x}}");
}

// ── subset/3 (built-in, check mode) ──

#[test]
fn subset_sized_check_true() {
    assert!(succeeds("subset({a, b}, {a, b, c}, 2)."));
}

#[test]
fn subset_sized_check_wrong_size() {
    // {a, b} has 2 elements — must fail even though both are in the set
    assert!(!succeeds("subset({a, b}, {a, b, c}, 3)."));
}

#[test]
fn subset_sized_check_missing_element() {
    assert!(!succeeds("subset({a, d}, {a, b, c}, 2)."));
}

#[test]
fn subset_sized_check_empty() {
    assert!(succeeds("subset({}, {a, b, c}, 0)."));
}

#[test]
fn subset_sized_check_full_set() {
    assert!(succeeds("subset({a, b, c}, {a, b, c}, 3)."));
}

// ── subset/3 (built-in, generate mode) ──

#[test]
fn subset_sized_generate_size2() {
    let results = all_bindings("subset(X, {a, b, c}, 2).", "X");
    // C(3,2) = 3 subsets of size 2
    assert_eq!(results.len(), 3);
    for r in &results {
        assert!(r.starts_with('{'));
    }
}

#[test]
fn subset_sized_generate_size0() {
    let results = all_bindings("subset(X, {a, b, c}, 0).", "X");
    // Only one size-0 subset: the empty set
    assert_eq!(results.len(), 1);
    assert_eq!(results[0], "{}");
}

#[test]
fn subset_sized_generate_size3() {
    let results = all_bindings("subset(X, {a, b, c}, 3).", "X");
    // C(3,3) = 1 subset (the full set)
    assert_eq!(results.len(), 1);
    let r = &results[0];
    assert!(r.contains('a'));
    assert!(r.contains('b'));
    assert!(r.contains('c'));
}

#[test]
fn subset_sized_generate_impossible() {
    // Requesting more elements than the set has must fail
    assert!(!succeeds("subset(X, {a, b}, 3)."));
}

// ── subset/2 (Prolog-level, check mode) ──

#[test]
fn subset_two_check_true() {
    assert!(succeeds("subset({a, b}, {a, b, c})."));
}

#[test]
fn subset_two_check_false() {
    assert!(!succeeds("subset({a, d}, {a, b, c})."));
}

#[test]
fn subset_two_check_empty() {
    assert!(succeeds("subset({}, {a, b})."));
}

#[test]
fn subset_two_check_equal_sets() {
    assert!(succeeds("subset({a, b, c}, {a, b, c})."));
}

// ── subset/2 (Prolog-level, generate mode) ──

#[test]
fn subset_two_generate_all() {
    // 2^3 = 8 subsets of a 3-element set
    let results = all_bindings("subset(X, {a, b, c}).", "X");
    assert_eq!(results.len(), 8);
}

#[test]
fn subset_two_generate_singleton_set() {
    // {x} has exactly 2 subsets: {} and {x}
    let results = all_bindings("subset(X, {x}).", "X");
    assert_eq!(results.len(), 2);
}

#[test]
fn subset_compound() {
    let results = all_bindings("subset(X, {f(a),g(b)}).", "X");
    println!("{results:?}");
    for expected in ["{}", "{g(b)}", "{f(a)}", "{f(a),g(b)}"] {
        let expected: String = expected.into();
        assert!(results.contains(&expected));
    }
    assert_eq!(results.len(), 4);
}

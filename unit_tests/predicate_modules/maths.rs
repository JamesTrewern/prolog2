use super::MATHS;
use crate::test_helpers::TestWrapper;

// ── helpers ──────────────────────────────────────────────────────────────

/// Load a fresh App with only the MATHS module registered.
fn test_wrapper() -> TestWrapper {
    TestWrapper::new(&[MATHS])
}

/// Run a query and return the display string bound to `var` in the first
/// solution, or `None` if the query fails.
fn binding(query: &str, var: &str) -> Option<String> {
    test_wrapper().binding(query, var)
}

/// Run a query and return whether it has at least one solution.
fn succeeds(query: &str) -> bool {
    test_wrapper().succeeds(query)
}

// ── is/2 ─────────────────────────────────────────────────────────────────

#[test]
fn is_binds_result() {
    assert_eq!(binding("Z is 2 + 3.", "Z").as_deref(), Some("5"));
}

#[test]
fn is_checks_bound_lhs() {
    assert!(succeeds("5 is 2 + 3."));
    assert!(!succeeds("6 is 2 + 3."));
}

// ── comparison predicates ─────────────────────────────────────────────────

#[test]
fn less_than() {
    assert!(succeeds("3 < 5."));
    assert!(!succeeds("5 < 3."));
    assert!(!succeeds("3 < 3."));
}

#[test]
fn greater_than() {
    assert!(succeeds("5 > 3."));
    assert!(!succeeds("3 > 5."));
    assert!(!succeeds("3 > 3."));
}

#[test]
fn less_than_or_equal() {
    assert!(succeeds("3 =< 5."));
    assert!(succeeds("3 =< 3."));
    assert!(!succeeds("5 =< 3."));
}

#[test]
fn greater_than_or_equal() {
    assert!(succeeds("5 >= 3."));
    assert!(succeeds("3 >= 3."));
    assert!(!succeeds("3 >= 5."));
}

#[test]
fn arith_eq() {
    assert!(succeeds("3 =:= 3."));
    assert!(!succeeds("3 =:= 4."));
}

// ── succ/2 ───────────────────────────────────────────────────────────────

#[test]
fn succ_forward() {
    assert_eq!(binding("succ(4, Y).", "Y").as_deref(), Some("5"));
}

#[test]
fn succ_backward() {
    assert_eq!(binding("succ(X, 5).", "X").as_deref(), Some("4"));
}

// ── plus/3 ───────────────────────────────────────────────────────────────

#[test]
fn plus_forward() {
    assert_eq!(binding("plus(3, 4, Z).", "Z").as_deref(), Some("7"));
}

#[test]
fn plus_backward_x() {
    assert_eq!(binding("plus(X, 4, 7).", "X").as_deref(), Some("3"));
}

#[test]
fn plus_backward_y() {
    assert_eq!(binding("plus(3, Y, 7).", "Y").as_deref(), Some("4"));
}

// ── minus/3 ──────────────────────────────────────────────────────────────

#[test]
fn minus_forward() {
    assert_eq!(binding("minus(10, 3, Z).", "Z").as_deref(), Some("7"));
}

#[test]
fn minus_backward_x() {
    assert_eq!(binding("minus(X, 3, 7).", "X").as_deref(), Some("10"));
}

#[test]
fn minus_backward_y() {
    assert_eq!(binding("minus(10, Y, 3).", "Y").as_deref(), Some("7"));
}

// ── times/3 ──────────────────────────────────────────────────────────────

#[test]
fn times_forward() {
    assert_eq!(binding("times(3, 4, Z).", "Z").as_deref(), Some("12"));
}

#[test]
fn times_backward_x() {
    assert_eq!(binding("times(X, 4, 12).", "X").as_deref(), Some("3"));
}

#[test]
fn times_backward_y() {
    assert_eq!(binding("times(3, Y, 12).", "Y").as_deref(), Some("4"));
}

// ── divide/3 ─────────────────────────────────────────────────────────────

#[test]
fn divide_forward() {
    assert_eq!(binding("divide(12, 4, Z).", "Z").as_deref(), Some("3"));
}

#[test]
fn divide_backward_x() {
    assert_eq!(binding("divide(X, 4, 3).", "X").as_deref(), Some("12"));
}

// ── pow/3 ────────────────────────────────────────────────────────────────

#[test]
fn pow_forward() {
    assert_eq!(binding("pow(2, 10, Z).", "Z").as_deref(), Some("1024"));
}

// ── mod/3 ────────────────────────────────────────────────────────────────

#[test]
fn mod_forward() {
    assert_eq!(binding("mod(7, 3, Z).", "Z").as_deref(), Some("1"));
    assert_eq!(binding("mod(9, 3, Z).", "Z").as_deref(), Some("0"));
}

// ── max/3 and min/3 ──────────────────────────────────────────────────────

#[test]
fn max_picks_larger() {
    assert_eq!(binding("max(3, 7, Z).", "Z").as_deref(), Some("7"));
    assert_eq!(binding("max(7, 3, Z).", "Z").as_deref(), Some("7"));
    assert_eq!(binding("max(5, 5, Z).", "Z").as_deref(), Some("5"));
}

#[test]
fn min_picks_smaller() {
    assert_eq!(binding("min(3, 7, Z).", "Z").as_deref(), Some("3"));
    assert_eq!(binding("min(7, 3, Z).", "Z").as_deref(), Some("3"));
    assert_eq!(binding("min(5, 5, Z).", "Z").as_deref(), Some("5"));
}

// ── between/3 ────────────────────────────────────────────────────────────
// Check mode only: all arguments must be bound. Floats are supported.

#[test]
fn between_check() {
    assert!(succeeds("between(1, 5, 3)."));
    assert!(succeeds("between(1, 5, 1)."));
    assert!(succeeds("between(1, 5, 5)."));
    assert!(!succeeds("between(1, 5, 0)."));
    assert!(!succeeds("between(1, 5, 6)."));
    // floats work too
    assert!(succeeds("between(1.0, 5.0, 2.5)."));
    assert!(!succeeds("between(1.0, 5.0, 5.1)."));
}

// ── negate/2 ─────────────────────────────────────────────────────────────

#[test]
fn negate_forward() {
    assert_eq!(binding("negate(5, Y).", "Y").as_deref(), Some("-5"));
}

#[test]
fn negate_backward() {
    assert_eq!(binding("negate(X, -5).", "X").as_deref(), Some("5"));
}

// ── =~= (approximately equal) ────────────────────────────────────────────

#[test]
fn approx_eq_within_tolerance() {
    // 100 and 109 differ by 9 %; within the default 10 % tolerance.
    assert!(succeeds("100 =~= 109."));
    assert!(succeeds("109 =~= 100."));
}

#[test]
fn approx_eq_at_boundary() {
    // 100 and 110 differ by exactly 10 %; should succeed at the boundary.
    assert!(succeeds("100 =~= 110."));
}

#[test]
fn approx_eq_outside_tolerance() {
    // |100 - 112| / max(100, 112) = 12/112 ≈ 10.7 %; outside 10 % tolerance.
    assert!(!succeeds("100 =~= 112."));
}

#[test]
fn approx_eq_exact() {
    assert!(succeeds("42 =~= 42."));
    assert!(succeeds("0 =~= 0."));
}

#[test]
fn approx_eq_floats() {
    assert!(succeeds("1.0 =~= 1.05."));
    assert!(!succeeds("1.0 =~= 1.15."));
}

#[test]
fn approx_eq_expressions() {
    // Both sides may be arithmetic expressions.
    assert!(succeeds("10 * 10 =~= 99."));
}

// ── log, overflow and arity ───────────────────────────────────────────────

#[test]
fn log_of_one_argument_is_natural() {
    assert!(succeeds("X is log(1), X =:= 0."));
    assert!(succeeds("X is log(8), X > 2.07, X < 2.08."));
}

#[test]
fn log_of_two_arguments_takes_the_base_first() {
    assert!(succeeds("X is log(2, 8), X =~= 3."));
    assert!(succeeds("X is log(10, 100), X =~= 2."));
}

#[test]
fn an_integer_power_too_large_becomes_a_float() {
    assert_eq!(binding("X is 2 ** 10.", "X").as_deref(), Some("1024"));
    assert!(succeeds("X is 2 ** 64, X > 18000000000000000000.0."));
}

#[test]
fn a_function_with_the_wrong_number_of_arguments_fails() {
    assert!(!succeeds("X is cos(1, 2)."));
    assert!(!succeeds("X is sqrt(4, 2)."));
    assert!(!succeeds("X is abs(1, 2, 3)."));
}

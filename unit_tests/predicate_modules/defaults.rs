use super::DEFAULTS;
use crate::test_helpers::TestWrapper;

fn tw() -> TestWrapper {
    TestWrapper::new(&[DEFAULTS])
}

// ── unification / equality ────────────────────────────────────────────

#[test]
fn unify() {
    let tw = tw();
    // tw.assert_binding("X = X.", ("X", "X"));
    tw.assert_binding("X = Y.", ("X", "Y"));
    tw.assert_binding("X = 1.", ("X", "1"));
    tw.assert_binding("1 = X.", ("X", "1"));
    tw.assert_false("1 = 2.");
}

#[test]
fn not_unify() {
    let tw = tw();
    tw.assert_false("X \\= X.");
    tw.assert_false("X \\= Y.");
    tw.assert_false("X \\= 1.");
    tw.assert_false("1 \\= X.");
    tw.assert_true("1 \\= 2.");
}

#[test]
fn not_equal() {
    let tw = tw();
    tw.assert_false("X =\\= X.");
    tw.assert_true("X =\\= Y.");
    tw.assert_true("X =\\= 1.");
    tw.assert_true("1 =\\= 2.");
}

#[test]
fn equal() {
    let tw = tw();
    tw.assert_true("X == X.");
    tw.assert_false("X == Y.");
    tw.assert_false("X == 1.");
    tw.assert_false("1 = 2.");
}

// ── =.. (univ) ────────────────────────────────────────────────────────

#[test]
fn univ_var_list() {
    let tw = tw();
    tw.assert_binding("p(a,Y)=..X.", ("X", "[p,a,Y]"));
    tw.assert_binding("p(a,q(Y))=..X.", ("X", "[p,a,q(Y)]"));
}

#[test]
fn univ_var_func() {
    let tw = tw();
    tw.assert_binding("X=..[p,a,Y].", ("X", "p(a,Y)"));
    tw.assert_binding("X=..[p,a,q(Y)].", ("X", "p(a,q(Y))"));
}

#[test]
fn univ_func_list() {
    let tw = tw();
    tw.assert_false("p(a,b)=..[p,a].");
    tw.assert_false("p(a,b)=..[p,a,b,c].");
    tw.assert_true("p(a,b)=..[p,a,b].");
    tw.assert_bindings("p(a,b)=..[P,A,B].", &[("P", "p"), ("A", "a"), ("B", "b")]);
    tw.assert_bindings("p(A,B)=..[P,a,b].", &[("P", "p"), ("A", "a"), ("B", "b")]);
    tw.assert_bindings("p(a,b,c,d)=..[p,a|T].", &[("T", "[b,c,d]")]);
}

// ── type checks ───────────────────────────────────────────────────────

#[test]
fn type_var() {
    let tw = tw();
    tw.assert_true("var(X).");
    tw.assert_false("var(hello).");
    tw.assert_false("var(42).");
    tw.assert_false("var(3.14).");
    tw.assert_false("X = hello, var(X).");
}

#[test]
fn type_const() {
    let tw = tw();
    tw.assert_true("const(hello).");
    tw.assert_true("const('42').");
    tw.assert_false("const(42).");
    tw.assert_false("const(X).");
    tw.assert_false("const(\"hello\").");
}

#[test]
fn type_int() {
    let tw = tw();
    tw.assert_true("int(42).");
    tw.assert_true("int(0).");
    tw.assert_false("int(3.14).");
    tw.assert_false("int(hello).");
    tw.assert_false("int(X).");
}

#[test]
fn type_float() {
    let tw = tw();
    tw.assert_true("float(3.14).");
    tw.assert_false("float(42).");
    tw.assert_false("float(hello).");
    tw.assert_false("float(X).");
}

#[test]
fn type_number() {
    let tw = tw();
    tw.assert_true("number(42).");
    tw.assert_true("number(3.14).");
    tw.assert_false("number(hello).");
    tw.assert_false("number(X).");
    tw.assert_false("number(\"hi\").");
}

#[test]
fn type_string() {
    let tw = tw();
    tw.assert_true("string(\"hello\").");
    tw.assert_false("string(hello).");
    tw.assert_false("string(42).");
    tw.assert_false("string(X).");
}

#[test]
fn type_compound() {
    let tw = tw();
    tw.assert_true("compound(f(x)).");
    tw.assert_true("compound(f(x,y,z)).");
    tw.assert_false("compound(hello).");
    tw.assert_false("compound(42).");
    tw.assert_false("compound(X).");
}

#[test]
fn compound_covers_tuples_sets_and_lists() {
    let tw = tw();
    tw.assert_true("compound((a,b)).");
    tw.assert_true("compound({a,b}).");
    tw.assert_true("compound([a,b]).");
    tw.assert_true("compound([a|T]).");
    tw.assert_true("X = [a], compound(X).");
}

#[test]
fn an_empty_list_set_or_tuple_is_not_compound() {
    let tw = tw();
    tw.assert_false("compound([]).");
    tw.assert_false("compound({}).");
    tw.assert_false("compound(()).");
}

#[test]
fn type_func() {
    let tw = tw();
    tw.assert_true("func(f(x)).");
    tw.assert_true("X = f(a,b), func(X).");
    tw.assert_false("func((a,b)).");
    tw.assert_false("func({a,b}).");
    tw.assert_false("func([a,b]).");
    tw.assert_false("func(hello).");
    tw.assert_false("func(X).");
}

#[test]
fn type_list() {
    let tw = tw();
    tw.assert_true("list([]).");
    tw.assert_true("list([a,b,c]).");
    tw.assert_true("list([1,2,3]).");
    tw.assert_false("list(hello).");
    tw.assert_false("list(X).");
    tw.assert_false("list([a|_])."); // partial list fails
}

#[test]
fn type_set() {
    let tw = tw();
    tw.assert_true("set({a,b,c}).");
    tw.assert_false("set([a,b]).");
    tw.assert_false("set(hello).");
}

// ── Prolog-defined: atomic/1 and list/1 ────────────────────────────

#[test]
fn type_atomic() {
    let tw = tw();
    tw.assert_true("atomic(hello).");
    tw.assert_true("atomic(42).");
    tw.assert_true("atomic(3.14).");
    tw.assert_true("atomic(\"hi\").");
    tw.assert_false("atomic(X).");
    tw.assert_false("atomic(f(x)).");
}

// ── arguments longer than one cell, or reached through a binding ──────

#[test]
fn equality_compares_whole_compound_arguments() {
    let tw = tw();
    tw.assert_true("f(a) == f(a).");
    tw.assert_true("f(a,g(b)) == f(a,g(b)).");
    tw.assert_false("f(a) == f(b).");
    tw.assert_true("f(a) =\\= f(b).");
    tw.assert_false("f(a) =\\= f(a).");
    tw.assert_true("f(a) \\= g(a).");
    tw.assert_false("f(a) \\= f(a).");
}

#[test]
fn not_unify_leaves_no_binding() {
    let tw = tw();
    // `f(X)` and `f(a)` unify, so this fails without having bound X.
    tw.assert_false("f(X) \\= f(a).");
    tw.assert_true("g(X) \\= f(a), var(X).");
}

#[test]
fn type_checks_follow_a_bound_variable() {
    let tw = tw();
    tw.assert_true("X = a, const(X).");
    tw.assert_true("X = a, nonvar(X).");
    tw.assert_false("X = a, var(X).");
    tw.assert_true("X = a, valid_functor(X).");
    tw.assert_true("X = 1, int(X).");
    tw.assert_true("X = 1.5, float(X).");
    tw.assert_true("X = 1, number(X).");
    tw.assert_true("X = \"s\", string(X).");
    tw.assert_true("X = f(a), compound(X).");
    tw.assert_true("X = [a,b], list(X).");
    tw.assert_true("X = [], list(X).");
    tw.assert_false("X = f(a), const(X).");
    tw.assert_false("X = a, int(X).");
}

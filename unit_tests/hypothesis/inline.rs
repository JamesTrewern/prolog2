use crate::app::SymbolDB;
use crate::bindings::Substitution;
use crate::term_utils::*;
use crate::{
    heap::{ProgramHeap, QueryHeap},
    hypothesis::{ClauseH, Hypothesis},
    program::{Clause, Program},
    resolution::build,
    test_helpers::parse_clause,
};

/// `source` inlined with `t/2` kept, a clause to a string.
fn inlined(source: &[&str]) -> Vec<String> {
    inlined_with(source, &Program::new())
}

fn inlined_with(source: &[&str], program: &Program) -> Vec<String> {
    let mut prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let parsed: ClauseH = source
        .iter()
        .map(|clause| parse_clause(&mut prog, clause, symbols))
        .collect();
    let t = symbols.insert_const("t");
    let mut heap = QueryHeap::new(&prog);
    // Rebuilt in query space with every variable left an `Arg`, as the
    // clauses of a hypothesis are.
    let clauses: ClauseH = parsed
        .iter()
        .map(|clause| {
            let mut substitution = Substitution::new(clause.arg_count);
            let literals = clause
                .iter()
                .map(|&literal| {
                    build(
                        &mut heap,
                        &mut substitution,
                        Some(clause.arg_count),
                        literal,
                    )
                })
                .collect();
            Clause::new(literals, None, clause.arg_count)
        })
        .collect();
    clauses
        .inlined(&[(t, 2)], &mut heap, program, symbols)
        .clause_strings(&mut heap, program, symbols)
}

#[test]
fn a_single_clause_predicate_is_unfolded_into_its_caller() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X,Y).", "inv(X,Y):-q(X,Y),r(X,Y)."]),
        ["t(A,B):-q(A,B),r(A,B)."]
    );
}

#[test]
fn the_call_arguments_replace_the_head_variables() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(Y,X).", "inv(X,Y):-q(X,Y,c)."]),
        ["t(A,B):-q(B,A,c)."]
    );
}

#[test]
fn a_chain_of_definitions_is_unfolded_in_full() {
    assert_eq!(
        inlined(&[
            "t(X,Y):-inv1(X,Y).",
            "inv1(X,Y):-q(X,Y),inv2(X,Y).",
            "inv2(X,Y):-r(X,Y).",
        ]),
        ["t(A,B):-q(A,B),r(A,B)."]
    );
}

#[test]
fn every_caller_gets_the_body() {
    assert_eq!(
        inlined(&[
            "t(X,Y):-inv(X,Y).",
            "t(X,Y):-p(X,Y),inv(Y,X).",
            "inv(X,Y):-q(X,Y).",
        ]),
        ["t(A,B):-q(A,B).", "t(A,B):-p(A,B),q(B,A)."]
    );
}

#[test]
fn a_variable_only_in_the_body_is_new_at_each_call() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X),inv(Y).", "inv(X):-q(X,Z),r(Z)."]),
        ["t(A,B):-q(A,C),r(C),q(B,D),r(D)."]
    );
}

#[test]
fn a_predicate_with_two_clauses_is_left() {
    let source = [
        "t(X,Y):-inv(X,Y).",
        "inv(X,Y):-q(X,Y).",
        "inv(X,Y):-r(X,Y).",
    ];
    assert_eq!(
        inlined(&source),
        [
            "t(A,B):-inv(A,B).",
            "inv(A,B):-q(A,B).",
            "inv(A,B):-r(A,B)."
        ]
    );
}

#[test]
fn a_recursive_predicate_is_left() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X,Y).", "inv(X,Y):-q(X,Z),inv(Z,Y)."]),
        ["t(A,B):-inv(A,B).", "inv(A,B):-q(A,C),inv(C,B)."]
    );
}

#[test]
fn mutual_recursion_is_folded_into_one_recursive_predicate() {
    assert_eq!(
        inlined(&[
            "t(X,Y):-inv1(X,Y).",
            "inv1(X,Y):-q(X,Z),inv2(Z,Y).",
            "inv2(X,Y):-r(X,Z),inv1(Z,Y).",
        ]),
        [
            "t(A,B):-q(A,C),inv2(C,B).",
            "inv2(A,B):-r(A,C),q(C,D),inv2(D,B)."
        ]
    );
}

#[test]
fn the_kept_predicate_is_not_unfolded() {
    assert_eq!(
        inlined(&["t(X,Y):-q(X,Y).", "s(X,Y):-t(X,Y)."]),
        ["t(A,B):-q(A,B).", "s(A,B):-t(A,B)."]
    );
}

#[test]
fn a_head_with_a_constant_is_left() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X,Y).", "inv(X,c):-q(X)."]),
        ["t(A,B):-inv(A,B).", "inv(A,c):-q(A)."]
    );
}

#[test]
fn a_head_repeating_a_variable_is_left() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X,Y).", "inv(X,X):-q(X)."]),
        ["t(A,B):-inv(A,B).", "inv(A,A):-q(A)."]
    );
}

#[test]
fn a_predicate_passed_as_an_argument_is_left() {
    assert_eq!(
        inlined(&["t(X,Y):-inv(X,Y),map(inv,X,Y).", "inv(X,Y):-q(X,Y)."]),
        ["t(A,B):-inv(A,B),map(inv,A,B).", "inv(A,B):-q(A,B)."]
    );
}

#[test]
fn a_predicate_the_program_also_defines_is_left() {
    let mut prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut program = Program::new();
    let clause = parse_clause(&mut prog, "inv(a,b).", symbols);
    let key = prog.symbol_arity(clause.head());
    program.add_clause_to_predicate(clause, key).unwrap();
    // The symbol ids of `prog` and of the heap `inlined_with` makes agree,
    // as `inv` is the first symbol either sees.
    let source = ["inv(X,Y):-q(X,Y).", "t(X,Y):-inv(X,Y)."];
    assert_eq!(
        inlined_with(&source, &program),
        ["inv(A,B):-q(A,B).", "t(A,B):-inv(A,B)."]
    );
}

#[test]
fn literals_and_clauses_made_identical_are_kept_once() {
    assert_eq!(
        inlined(&[
            "t(X,Y):-inv1(X,Y),inv2(X,Y).",
            "t(X,Y):-inv2(X,Y),inv1(X,Y).",
            "inv1(X,Y):-q(X,Y).",
            "inv2(X,Y):-q(X,Y).",
        ]),
        ["t(A,B):-q(A,B)."]
    );
}

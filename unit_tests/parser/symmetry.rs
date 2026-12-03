use super::{symmetries, Rule};
use crate::parser::{
    build_tree::TreeClause,
    execute_tree::{extract_meta_rule_vars, strip_namespaces},
    term::Term,
    tokenise, TokenStream,
};

struct Parsed {
    literals: Vec<Term>,
    meta_vars: Vec<String>,
    namespaced: Vec<(String, String)>,
}

impl Parsed {
    fn rule(&self) -> Rule<'_> {
        Rule {
            literals: &self.literals,
            meta_vars: &self.meta_vars,
            namespaced: &self.namespaced,
        }
    }
}

fn parse(code: &str) -> Parsed {
    let clause = TokenStream::new(tokenise(code).unwrap())
        .parse_clause()
        .unwrap()
        .unwrap();
    let TreeClause::MetaRule(mut literals) = clause else {
        panic!("`{code}` is not a meta rule");
    };
    let mut namespaced = Vec::new();
    for declaration in literals.iter_mut().rev().take(2) {
        namespaced.append(&mut strip_namespaces(declaration));
    }
    let (meta_vars, _) = extract_meta_rule_vars(&mut literals).unwrap();
    Parsed {
        literals,
        meta_vars,
        namespaced,
    }
}

fn symmetries_of(code: &str) -> Vec<Vec<u8>> {
    symmetries(&parse(code).rule())
}

#[test]
fn identity_and_chain_have_none() {
    assert!(symmetries_of("P(X,Y):-Q(X,Y),{P,Q}.").is_empty());
    assert!(symmetries_of("P(X,Y):-Q(X,Z),R(Z,Y),{P,Q,R}.").is_empty());
}

/// The literals unify, but only by merging head variables.
#[test]
fn head_variables_stay_put() {
    assert!(symmetries_of("P(X,Y):-Q(X),R(Y),{P,Q,R}.").is_empty());
}

/// `Q(X,Z)` and `R(Z,X)` unify by binding `Z` to `X`, which is not a
/// renaming.
#[test]
fn variables_are_renamed_not_merged() {
    assert!(symmetries_of("P(X):-Q(X,Z),R(Z,X),{P,Q,R}.").is_empty());
}

#[test]
fn two_literals_alike_swap() {
    // Slots: P, Q, R.
    assert_eq!(symmetries_of("P(X):-Q(X),R(X),{P,Q,R}."), [[0, 2, 1]]);
}

#[test]
fn the_swap_carries_the_constants_with_it() {
    // Slots: P, C, A, D, B, Q.
    assert_eq!(
        symmetries_of("P(X,Y,Z):-C(Z,A),D(Z,B),Q(X,Y),{P,Q,C,D,A,B}."),
        [[0, 3, 4, 1, 2, 5]]
    );
}

/// `Q` swaps with `R` only if `S` swaps with `T` too.
#[test]
fn a_joint_swap_is_one_symmetry() {
    // Slots: P, Q, R, S, T.
    assert_eq!(
        symmetries_of("P(X):-Q(X,A),R(X,B),S(A),T(B),{P,Q,R,S,T}."),
        [[0, 2, 1, 4, 3]]
    );
}

#[test]
fn three_literals_alike_give_every_reordering() {
    assert_eq!(symmetries_of("P(X):-Q(X),R(X),S(X),{P,Q,R,S}.").len(), 5);
}

#[test]
fn a_constant_predicate_breaks_the_symmetry() {
    assert!(symmetries_of("P(X):-q(X),R(X),{P,R}.").is_empty());
}

/// Being constrained matters to the proof, not to whether two sets of
/// bindings give the same clause.
#[test]
fn constrained_and_unconstrained_variables_swap() {
    assert_eq!(symmetries_of("P(X):-Q(X),R(X),{P,Q},[R]."), [[0, 2, 1]]);
}

#[test]
fn a_namespaced_variable_swaps_only_within_its_namespace() {
    assert!(symmetries_of("P(X):-Q(X),R(X),{P,Q:cmp,R}.").is_empty());
    assert_eq!(
        symmetries_of("P(X):-Q(X),R(X),{P,Q:cmp,R:cmp}."),
        [[0, 2, 1]]
    );
}

/// A meta variable never swaps with a first order one.
#[test]
fn meta_and_first_order_variables_do_not_swap() {
    assert!(symmetries_of("P(X):-q(X,A),q(X,B),{P,A}.").is_empty());
}

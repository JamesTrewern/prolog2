use super::*;

/// The invented-predicate tokens of `s`, in order of appearance.
fn find_pred_tokens(s: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    map_pred_tokens(s, |token, _| tokens.push(token.to_string()));
    tokens
}

/// A hypothesis as one string that ignores how its invented predicates and
/// variables are numbered.
fn hypothesis_canonical_key(clauses: &[String]) -> String {
    normalise_hypothesis(clauses).join("|")
}

#[test]
fn identical_structure_different_ids() {
    let h1 = vec![
        "in_cluster(Arg_0):-Arg_0(Arg_1),pred_42(Arg_1,Arg_2).".to_string(),
        "pred_42(Arg_0,Arg_1):-ring(Arg_0,Arg_1),aromatic(Arg_1,Arg_1).".to_string(),
    ];
    let h2 = vec![
        "in_cluster(Arg_0):-Arg_0(Arg_1),pred_99(Arg_1,Arg_2).".to_string(),
        "pred_99(Arg_0,Arg_1):-ring(Arg_0,Arg_1),aromatic(Arg_1,Arg_1).".to_string(),
    ];
    assert_eq!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
}

#[test]
fn different_structure_different_keys() {
    let h1 = vec![
        "in_cluster(Arg_0):-Arg_0(Arg_1),pred_1(Arg_1,Arg_2).".to_string(),
        "pred_1(Arg_0,Arg_1):-ring(Arg_0,Arg_1).".to_string(),
    ];
    let h2 = vec![
        "in_cluster(Arg_0):-Arg_0(Arg_1),pred_1(Arg_1,Arg_2).".to_string(),
        "pred_1(Arg_0,Arg_1):-bound(Arg_0,Arg_1).".to_string(),
    ];
    assert_ne!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
}

#[test]
fn multiple_invented_predicates() {
    let h1 = vec![
        "in_cluster(A):-A(M),pred_50(M,P).".to_string(),
        "pred_50(X,Z):-pred_51(X,Y),bound(Y,Z).".to_string(),
        "pred_51(X,Y):-ring(X,Y),aromatic(Y,Y).".to_string(),
    ];
    let h2 = vec![
        "in_cluster(A):-A(M),pred_7(M,P).".to_string(),
        "pred_7(X,Z):-pred_8(X,Y),bound(Y,Z).".to_string(),
        "pred_8(X,Y):-ring(X,Y),aromatic(Y,Y).".to_string(),
    ];
    assert_eq!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
}

#[test]
fn pred_10_not_confused_with_pred_1() {
    let tokens = find_pred_tokens("pred_1(X):-pred_10(X,Y).");
    assert_eq!(tokens, vec!["pred_1", "pred_10"]);
}

#[test]
fn text_outside_ascii_is_kept() {
    let clauses = vec![
        "café(A):-pred_7(A,\"naïve ✓\").".to_string(),
        "pred_7(A,B):-π(A,B).".to_string(),
    ];
    assert_eq!(
        normalise_hypothesis(&clauses),
        // Clauses come back in canonical order.
        ["pred_1(A,B):-π(A,B).", "café(A):-pred_1(A,\"naïve ✓\")."]
    );
}

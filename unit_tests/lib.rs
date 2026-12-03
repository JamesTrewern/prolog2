use super::*;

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

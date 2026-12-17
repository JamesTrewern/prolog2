use super::{hypothesis_text, key_continues, query_complete};
use console::Key;
use std::io::{Error, ErrorKind};

#[test]
fn a_query_ends_with_a_full_stop_at_the_end_of_a_line() {
    for complete in ["p(X).\n", "p(X),\nq(X).\n", "X is 1.5 + 2.  \n"] {
        assert!(query_complete(complete), "{complete:?}");
    }
    // A full stop inside a number or a string does not end the query.
    for unfinished in ["", "p(X),\n", "X is 1.5 +\n", "p(\"a.b\"),\n"] {
        assert!(!query_complete(unfinished), "{unfinished:?}");
    }
}

#[test]
fn keys_ask_for_another_solution_or_stop() {
    for more in [Key::Char(' '), Key::Char(';'), Key::Tab] {
        assert_eq!(key_continues(Ok(more)), Some(true));
    }
    for stop in [Key::Enter, Key::Backspace, Key::Char('.')] {
        assert_eq!(key_continues(Ok(stop)), Some(false));
    }
    assert_eq!(key_continues(Ok(Key::Char('x'))), None);
}

#[test]
fn with_no_key_to_read_the_proof_stops() {
    let not_a_terminal = Error::new(ErrorKind::NotConnected, "not a terminal");
    assert_eq!(key_continues(Err(not_a_terminal)), Some(false));
}

#[test]
fn invented_predicates_are_numbered_as_they_first_appear() {
    let clauses = [
        "p(A,B):-Ref_9(A,C),Ref_4(C,B).".to_string(),
        "Ref_4(A,B):-q(A,B).".to_string(),
        "Ref_9(A,B):-Ref_4(A,B).".to_string(),
    ];
    assert_eq!(
        hypothesis_text(&clauses),
        "p(A,B):-pred_1(A,C),pred_2(C,B).\npred_2(A,B):-q(A,B).\npred_1(A,B):-pred_2(A,B).\n"
    );
}

/// `Ref_1` and `Ref_10` are different variables, and one that is an
/// argument is no predicate.
#[test]
fn only_a_variable_in_functor_position_is_named() {
    let clauses = ["Ref_10(Ref_1,é):-Ref_1(xRef_2(a),Ref_x(a)).".to_string()];
    assert_eq!(
        hypothesis_text(&clauses),
        "pred_1(Ref_1,é):-pred_2(xRef_2(a),Ref_x(a)).\n"
    );
}

#[test]
fn no_clauses_is_no_text() {
    assert_eq!(hypothesis_text(&[]), "");
}

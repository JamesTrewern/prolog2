use super::*;
use crate::program::Clause;

fn clause(literal: usize) -> Clause {
    Clause::new(vec![literal], None, 0)
}

/// What is offered, in order: the literal of each program clause, then
/// each hypothesis index plus 100.
fn drain(mut choices: Choices<'_>) -> Vec<usize> {
    let mut out = Vec::new();
    while let Some(clause) = choices.next() {
        out.push(clause[0]);
    }
    while let Some(index) = choices.next_hypothesis() {
        out.push(100 + index);
    }
    out
}

/// The order is the one the old `Vec` + `pop` produced: categories in
/// reverse, and each category back-to-front.
#[test]
fn categories_and_slices_are_consumed_in_reverse() {
    let var = [clause(20), clause(21)];
    let body = [clause(30), clause(31)];

    let choices = Choices::with_hypothesis(2)
        .var_pred(Some(&var))
        .body_preds(&body);

    assert_eq!(
        drain(choices),
        vec![31, 30, 21, 20, 101, 100],
        "body, then meta, then hypothesis -- each back-to-front"
    );
}

/// A known predicate's own clauses sit between the body clauses and the
/// meta clauses, matching the old insertion order.
#[test]
fn a_known_predicate_is_tried_before_the_hypothesis() {
    let known = [clause(50), clause(51)];
    let choices = Choices::with_hypothesis(1).known_pred(&known);

    assert_eq!(drain(choices), vec![51, 50, 100]);
}

#[test]
fn empty_categories_and_an_empty_hypothesis_yield_nothing() {
    let choices = Choices::with_hypothesis(0)
        .var_pred(Some(&[]))
        .body_preds(&[]);

    assert_eq!(choices.remaining(), 0);
    assert!(drain(choices).is_empty());
}

/// The cursor counts down from the length it was given, so clauses the
/// search adds after a goal gathered its choices are not offered to it.
#[test]
fn hypothesis_clauses_added_later_are_not_offered() {
    assert_eq!(drain(Choices::with_hypothesis(1)), vec![100]);
}

/// The cursor only reports protection; `Env::try_hypothesis` does the
/// skipping, since it needs the clause's substitution to decide.
#[test]
fn a_protected_cursor_reports_it_and_still_indexes_every_clause() {
    let protected = Choices::with_protected_hypothesis(2);
    assert!(protected.protects_hypothesis());
    assert_eq!(drain(protected), vec![101, 100]);
    assert!(!Choices::with_hypothesis(2).protects_hypothesis());
}

#[test]
fn remaining_counts_every_category() {
    let var = [clause(20)];
    let body = [clause(40), clause(41)];
    let choices = Choices::with_hypothesis(2)
        .var_pred(Some(&var))
        .body_preds(&body);

    assert_eq!(choices.remaining(), 5);
}

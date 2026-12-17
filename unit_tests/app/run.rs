use super::{key_continues, query_complete};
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

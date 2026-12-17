use super::{super::DEFAULTS, STRINGS};
use crate::test_helpers::TestWrapper;

/// Strings tests that also need DEFAULTS (for atomic/1, type checks, etc.)
fn tw() -> TestWrapper {
    TestWrapper::new(&[DEFAULTS, STRINGS])
}

// ── atom_string/2 ─────────────────────────────────────────────────────

#[test]
fn atom_string_forward() {
    assert_eq!(
        tw().binding("atom_string(hello, S).", "S").as_deref(),
        Some("\"hello\"")
    );
}

#[test]
fn atom_string_backward() {
    assert_eq!(
        tw().binding("atom_string(A, \"world\").", "A").as_deref(),
        Some("world")
    );
}

#[test]
fn atom_string_check() {
    tw().assert_true("atom_string(hello, \"hello\").");
    tw().assert_false("atom_string(hello, \"world\").");
}

// ── atom_number/2 ─────────────────────────────────────────────────────

#[test]
fn atom_number_forward() {
    assert_eq!(
        tw().binding("atom_number('42', N).", "N").as_deref(),
        Some("42")
    );
    assert_eq!(
        tw().binding("atom_number('3.14', N).", "N").as_deref(),
        Some("3.14")
    );
}

#[test]
fn atom_number_backward() {
    assert_eq!(
        tw().binding("atom_number(A, 42).", "A").as_deref(),
        Some("42")
    );
}

// ── number_string/2 ───────────────────────────────────────────────────

#[test]
fn number_string_forward() {
    assert_eq!(
        tw().binding("number_string(42, S).", "S").as_deref(),
        Some("\"42\"")
    );
}

#[test]
fn number_string_backward() {
    assert_eq!(
        tw().binding("number_string(N, \"42\").", "N").as_deref(),
        Some("42")
    );
}

// ── term_string/2 ─────────────────────────────────────────────────────

#[test]
fn term_string_atom() {
    assert_eq!(
        tw().binding("term_string(hello, S).", "S").as_deref(),
        Some("\"hello\"")
    );
}

#[test]
fn term_string_number() {
    assert_eq!(
        tw().binding("term_string(42, S).", "S").as_deref(),
        Some("\"42\"")
    );
}

// ── char_code/2 ───────────────────────────────────────────────────────

#[test]
fn char_code_forward() {
    assert_eq!(tw().binding("char_code(a, C).", "C").as_deref(), Some("97"));
}

#[test]
fn char_code_backward() {
    assert_eq!(
        tw().binding("char_code(Ch, 65).", "Ch").as_deref(),
        Some("A")
    );
}

#[test]
fn char_code_check() {
    tw().assert_true("char_code(a, 97).");
    tw().assert_false("char_code(a, 98).");
}

/// A code that is not a character fails. The second once wrapped round to
/// `a` (97), read as the low 32 bits of the cell.
#[test]
fn char_code_rejects_a_code_that_is_no_character() {
    // A negative integer does parse, so the failures below are the predicate's.
    assert_eq!(
        tw().binding("atom_number(A, -5).", "A").as_deref(),
        Some("-5")
    );
    tw().assert_false("char_code(Ch, -1).");
    tw().assert_false("char_code(Ch, -4294967199).");
    tw().assert_false("char_code(a, -4294967199).");
    tw().assert_false("char_code(Ch, 1114112).");
}

#[test]
fn codes_reject_a_code_that_is_no_character() {
    tw().assert_false("atom_codes(A, [104, -1]).");
    tw().assert_false("atom_codes(a, [-4294967199]).");
    tw().assert_false("string_codes(S, [-4294967199]).");
}

#[test]
fn chars_and_codes_check_a_given_list() {
    tw().assert_true("atom_chars(hi, [h, i]).");
    tw().assert_false("atom_chars(hi, [h]).");
    tw().assert_false("atom_chars(hi, [h, ii]).");
    tw().assert_true("string_codes(\"hi\", [104, 105]).");
    tw().assert_false("string_codes(\"hi\", [104, 106]).");
}

/// A float is not the integer its text also reads as, and each predicate
/// keeps to its own kind of text.
#[test]
fn number_text_checks() {
    tw().assert_true("atom_number('5', 5).");
    tw().assert_true("atom_number('5', 5.0).");
    tw().assert_false("atom_number('5.5', 5).");
    tw().assert_false("atom_number(abc, 5).");
    tw().assert_true("number_string(2.5, \"2.5\").");
    tw().assert_false("number_string(5, hello).");
    tw().assert_false("atom_number(\"5\", N).");
}

// ── atom_length/2 ─────────────────────────────────────────────────────

#[test]
fn atom_length_bind() {
    assert_eq!(
        tw().binding("atom_length(hello, N).", "N").as_deref(),
        Some("5")
    );
    assert_eq!(
        tw().binding("atom_length('', N).", "N").as_deref(),
        Some("0")
    );
}

#[test]
fn atom_length_check() {
    tw().assert_true("atom_length(hello, 5).");
    tw().assert_false("atom_length(hello, 4).");
    tw().assert_binding("atom_length(hello, N).", ("N", "5"));
    // Each predicate keeps to its own representation, even though both
    // are readable as text.
    tw().assert_false("atom_length(\"hello\", 5).");
    tw().assert_true("string_length(\"hello\", 5).");
    tw().assert_false("string_length(\"hello\", 4).");
    tw().assert_binding("string_length(\"hello\", N).", ("N", "5"));
    tw().assert_false("string_length(hello, 5).");
}

// ── string_length/2 ───────────────────────────────────────────────────

#[test]
fn string_length_bind() {
    assert_eq!(
        tw().binding("string_length(\"hello\", N).", "N").as_deref(),
        Some("5")
    );
}

// ── atom_concat/3 ─────────────────────────────────────────────────────

#[test]
fn atom_concat_forward() {
    assert_eq!(
        tw().binding("atom_concat(hello, world, X).", "X")
            .as_deref(),
        Some("helloworld")
    );
}

#[test]
fn atom_concat_strip_prefix() {
    assert_eq!(
        tw().binding("atom_concat(hello, B, helloworld).", "B")
            .as_deref(),
        Some("world")
    );
}

#[test]
fn atom_concat_strip_suffix() {
    assert_eq!(
        tw().binding("atom_concat(A, world, helloworld).", "A")
            .as_deref(),
        Some("hello")
    );
}

#[test]
fn atom_concat_check() {
    tw().assert_true("atom_concat(foo, bar, foobar).");
    tw().assert_false("atom_concat(foo, bar, foobaz).");
}

// ── string_concat/3 ───────────────────────────────────────────────────

#[test]
fn string_concat_forward() {
    assert_eq!(
        tw().binding("string_concat(\"foo\", \"bar\", X).", "X")
            .as_deref(),
        Some("\"foobar\""),
    );
}

// ── Case conversion ───────────────────────────────────────────────────

#[test]
fn upcase_atom() {
    assert_eq!(
        tw().binding("upcase_atom(hello, U).", "U").as_deref(),
        Some("HELLO")
    );
}

#[test]
fn downcase_atom() {
    assert_eq!(
        tw().binding("downcase_atom('HELLO', D).", "D").as_deref(),
        Some("hello")
    );
}

#[test]
fn upcase_string() {
    assert_eq!(
        tw().binding("upcase_string(\"hello\", U).", "U").as_deref(),
        Some("\"HELLO\"")
    );
}

// ── atom_chars/2 ─────────────────────────────────────────────────────

#[test]
fn atom_chars_forward() {
    assert_eq!(
        tw().binding("atom_chars(hi, Cs).", "Cs").as_deref(),
        Some("[h,i]")
    );
}

#[test]
fn atom_chars_backward() {
    assert_eq!(
        tw().binding("atom_chars(A, [h, i]).", "A").as_deref(),
        Some("hi")
    );
}

#[test]
fn atom_chars_empty() {
    assert_eq!(
        tw().binding("atom_chars('', Cs).", "Cs").as_deref(),
        Some("[]")
    );
}

// ── atom_codes/2 ─────────────────────────────────────────────────────

#[test]
fn atom_codes_forward() {
    assert_eq!(
        tw().binding("atom_codes(hi, Cs).", "Cs").as_deref(),
        Some("[104,105]")
    );
}

#[test]
fn atom_codes_backward() {
    assert_eq!(
        tw().binding("atom_codes(A, [104, 105]).", "A").as_deref(),
        Some("hi")
    );
}

// ── string_chars/2 ────────────────────────────────────────────────────

#[test]
fn string_chars_forward() {
    assert_eq!(
        tw().binding("string_chars(\"hi\", Cs).", "Cs").as_deref(),
        Some("[h,i]")
    );
}

// ── sub_atom/5 ───────────────────────────────────────────────────────

#[test]
fn sub_atom_check() {
    tw().assert_true("sub_atom(abcde, 1, 3, 1, bcd).");
    tw().assert_false("sub_atom(abcde, 1, 3, 1, xyz).");
    tw().assert_false("sub_atom(abcde, 1, 3, 2, bcd).");
}

#[test]
fn sub_atom_extract() {
    assert_eq!(
        tw().binding("sub_atom(abcde, 1, 3, After, Sub).", "Sub")
            .as_deref(),
        Some("bcd")
    );
    assert_eq!(
        tw().binding("sub_atom(abcde, 1, 3, After, Sub).", "After")
            .as_deref(),
        Some("1")
    );
}

#[test]
fn sub_atom_find_first() {
    assert_eq!(
        tw().binding("sub_atom(abcabc, B, L, A, bc).", "B")
            .as_deref(),
        Some("1")
    );
    assert_eq!(
        tw().binding("sub_atom(abcabc, B, L, A, bc).", "L")
            .as_deref(),
        Some("2")
    );
}

#[test]
fn sub_atom_enumerates_every_occurrence() {
    assert_eq!(
        tw().all_bindings("sub_atom(abcabc, B, L, A, bc).", "B"),
        ["1", "4"]
    );
    // Overlapping occurrences are each found.
    assert_eq!(
        tw().all_bindings("sub_atom(aaa, B, 2, A, aa).", "B"),
        ["0", "1"]
    );
    tw().assert_false("sub_atom(abc, B, L, A, x).");
}

#[test]
fn sub_atom_enumerates_every_part() {
    // Earliest first, and shortest first from each start.
    assert_eq!(
        tw().all_bindings("sub_atom(ab, B, L, A, Sub).", "Sub"),
        ["", "a", "ab", "", "b", ""]
    );
    assert_eq!(
        tw().all_bindings("sub_atom(abc, B, 2, A, Sub).", "Sub"),
        ["ab", "bc"]
    );
    // Prefixes and suffixes.
    assert_eq!(
        tw().all_bindings("sub_atom(abc, 0, L, A, Sub).", "Sub"),
        ["", "a", "ab", "abc"]
    );
    assert_eq!(
        tw().all_bindings("sub_atom(abc, B, L, 0, Sub).", "Sub"),
        ["abc", "bc", "c", ""]
    );
}

#[test]
fn sub_atom_out_of_range_fails() {
    tw().assert_false("sub_atom(abc, 2, 2, A, Sub).");
    tw().assert_false("sub_atom(abc, 4, L, A, Sub).");
    tw().assert_false("sub_atom(abc, B, 2, 2, Sub).");
    tw().assert_false("sub_atom(abc, -1, L, A, Sub).");
    tw().assert_false("sub_atom(abc, a, L, A, Sub).");
    tw().assert_false("sub_atom(W, 0, 1, A, Sub).");
}

#[test]
fn sub_atom_with_one_variable_for_two_positions() {
    // Before and After equal: all of it, or the middle character.
    assert_eq!(
        tw().all_bindings("sub_atom(abc, N, L, N, Sub).", "Sub"),
        ["abc", "b"]
    );
    assert_eq!(
        tw().all_bindings("sub_atom(abcd, N, N, A, Sub).", "Sub"),
        ["", "b", "cd"]
    );
}

#[test]
fn sub_atom_counts_characters_not_bytes() {
    assert_eq!(
        tw().binding("sub_atom('héllo', 1, 3, A, Sub).", "Sub")
            .as_deref(),
        Some("éll")
    );
    assert_eq!(
        tw().binding("sub_atom('héllo', B, L, A, llo).", "B")
            .as_deref(),
        Some("2")
    );
}

#[test]
fn sub_string_gives_a_string() {
    assert_eq!(
        tw().binding("sub_string(\"abcde\", 1, 3, A, Sub).", "Sub")
            .as_deref(),
        Some("\"bcd\"")
    );
    // Either kind of text is read.
    tw().assert_true("sub_string(abcde, 1, 3, 1, \"bcd\").");
    tw().assert_true("sub_atom(\"abcde\", 1, 3, 1, bcd).");
}

#[test]
fn sub_atom_with_anonymous_positions() {
    assert_eq!(
        tw().all_bindings("sub_atom(hello, _, 2, _, Sub).", "Sub"),
        ["he", "el", "ll", "lo"]
    );
    tw().assert_true("sub_atom(hello, _, _, _, ell).");
}

// ── Prolog-source predicates ──────────────────────────────────────────

#[test]
fn string_to_atom() {
    assert_eq!(
        tw().binding("string_to_atom(\"hello\", A).", "A")
            .as_deref(),
        Some("hello")
    );
}

#[test]
fn atomic_type() {
    // atomic/1 is now defined in defaults.pl
    tw().assert_true("atomic(hello).");
    tw().assert_true("atomic(42).");
    tw().assert_true("atomic(\"hi\").");
    tw().assert_false("atomic(X).");
    tw().assert_false("atomic(f(x)).");
}

#[test]
fn atomic_list_concat_test() {
    assert_eq!(
        tw().binding("atomic_list_concat([hello, ' ', world], R).", "R")
            .as_deref(),
        Some("hello world"),
    );
}

// ── arguments reached through a binding ───────────────────────────────

#[test]
fn arguments_bound_to_variables_are_read() {
    let tw = tw();
    tw.assert_binding("X = a, char_code(X, C).", ("C", "97"));
    tw.assert_binding("X = 97, char_code(C, X).", ("C", "a"));
    tw.assert_binding("X = 12, atom_number(A, X).", ("A", "12"));
    tw.assert_binding("X = 12, number_string(X, S).", ("S", "\"12\""));
    tw.assert_true("X = abc, Y = \"ABC\", upcase_string(X, Y).");
    tw.assert_true("X = \"ABC\", Y = abc, downcase_atom(X, Y).");
}

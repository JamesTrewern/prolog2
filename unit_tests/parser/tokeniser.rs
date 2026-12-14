use super::{tokenise, ParserError};

#[test]
fn single_line_comments() {
    let file = "\n%simple predicate\np(x,y):-%The head\nq(x),%body 1\nr(y).%body 2".to_string();

    let tokens = tokenise(file).unwrap();

    assert_eq!(
        tokens,
        [
            "\n", "\n", "p", "(", "x", ",", "y", ")", ":-", "\n", "q", "(", "x", ")", ",", "\n",
            "r", "(", "y", ")", "."
        ]
    );
}

#[test]
fn multi_line_comments() {
    let file = "/* This is a\nmutli\nline\ncomment */\np(x,y):-q(x,y).".to_string();

    let tokens = tokenise(file).unwrap();

    assert_eq!(
        tokens,
        [
            "\n", "\n", "\n", "\n", "p", "(", "x", ",", "y", ")", ":-", "q", "(", "x", ",", "y",
            ")", "."
        ]
    )
}

#[test]
fn unclosed_multi_line_comments() {
    let file = "p(x,y):-q(x,y)
        /* a comment
        on two lines
        fact(a,b)."
        .to_string();

    match tokenise(file) {
        Ok(tokens) => panic!("Should have thrown error\nTokens: {tokens:?}"),
        Err(e) => assert!(matches!(e, ParserError::UnclosedComment)),
    }
}

#[test]
fn unclosed_strings() {
    let file = "\"a string".to_string();

    match tokenise(file) {
        Ok(tokens) => panic!("Should have thrown error\nTokens: {tokens:?}"),
        Err(e) => assert!(matches!(
            e,
            ParserError::UnclosedStringLiteral { delimiter: '"' }
        )),
    }

    let file = "'a string".to_string();

    match tokenise(file) {
        Ok(tokens) => panic!("Should have thrown error\nTokens: {tokens:?}"),
        Err(e) => assert!(matches!(
            e,
            ParserError::UnclosedStringLiteral { delimiter: '\'' }
        )),
    }
}

#[test]
fn string_tokenisation() {
    assert_eq!(tokenise("\"a.b\'/c\"").unwrap(), ["\"a.b'/c\""]);
    assert_eq!(tokenise("'a.b\"/c'").unwrap(), ["'a.b\"/c'"]);

    assert_eq!(
        tokenise("p(\"a.b\'/c\").").unwrap(),
        ["p", "(", "\"a.b'/c\"", ")", "."]
    );
}

#[test]
fn string_escape_characters() {
    assert_eq!(tokenise("\"a\\\"b\"").unwrap(), ["\"a\"b\""]);

    assert_eq!(tokenise("'a\\'b'").unwrap(), ["'a'b'"]);

    assert_eq!(tokenise("\" \\n \\t \\\\ \"").unwrap(), ["\" \n \t \\ \""]);
}

#[test]
fn float_tokenisation() {
    assert_eq!(tokenise("123.123").unwrap(), ["123.123"]);
    assert_eq!(tokenise("123.123.123").unwrap(), ["123.123", ".", "123"]);
    assert_eq!(tokenise("123 . 123").unwrap(), ["123", ".", "123"]);
}

#[test]
fn negative_number_tokenisation() {
    assert_eq!(tokenise("-123 - 123").unwrap(), ["-123", "-", "123"]);
    assert_eq!(tokenise("-123.123").unwrap(), ["-123.123"]);
    assert_eq!(tokenise("- 123.123").unwrap(), ["-", "123.123"]);
    assert_eq!(tokenise("-123 . 123").unwrap(), ["-123", ".", "123"]);
}

#[test]
fn list_tokenisation() {
    assert_eq!(
        tokenise("[123,abc, VAR]").unwrap(),
        ["[", "123", ",", "abc", ",", "VAR", "]"]
    );
    assert_eq!(
        tokenise("[123,abc, VAR|T]").unwrap(),
        ["[", "123", ",", "abc", ",", "VAR", "|", "T", "]"]
    );
    assert_eq!(
        tokenise("[123,abc, VAR | T]").unwrap(),
        ["[", "123", ",", "abc", ",", "VAR", "|", "T", "]"]
    );
}

#[test]
fn empty_list_token() {
    assert_eq!(tokenise("[]").unwrap(), ["[]"]);
    assert_eq!(tokenise("[ ]").unwrap(), ["[]"]);
    assert_eq!(tokenise("[\n]").unwrap(), ["[]", "\n"]);
    assert_eq!(tokenise("[\n\n]").unwrap(), ["[]", "\n", "\n"]);
    assert_eq!(tokenise("[\t]").unwrap(), ["[]"]);
    assert_eq!(tokenise("[  \n\t\n ]").unwrap(), ["[]", "\n", "\n"]);
}

#[test]
fn empty_set_token() {
    assert_eq!(tokenise("{}").unwrap(), ["{}"]);
    assert_eq!(tokenise("{ }").unwrap(), ["{}"]);
    assert_eq!(tokenise("{\n}").unwrap(), ["{}", "\n"]);
    assert_eq!(tokenise("{\n\n}").unwrap(), ["{}", "\n", "\n"]);
    assert_eq!(tokenise("{\t}").unwrap(), ["{}"]);
    assert_eq!(tokenise("{  \n\t\n }").unwrap(), ["{}", "\n", "\n"]);
}

#[test]
fn known_symbol_formation() {
    assert_eq!(tokenise(":-").unwrap(), [":-"]);
    assert_eq!(tokenise(": -").unwrap(), [":", "-"]);

    assert_eq!(tokenise("==").unwrap(), ["=="]);
    assert_eq!(tokenise("= =").unwrap(), ["=", "="]);

    assert_eq!(tokenise("=\\=").unwrap(), ["=\\="]);
    assert_eq!(tokenise("= \\ =").unwrap(), ["=", "\\", "="]);

    assert_eq!(tokenise("\\=").unwrap(), ["\\="]);
    assert_eq!(tokenise("\\ =").unwrap(), ["\\", "="]);

    assert_eq!(tokenise("=:=").unwrap(), ["=:="]);
    assert_eq!(tokenise("=  : =").unwrap(), ["=", ":", "="]);

    assert_eq!(tokenise("**").unwrap(), ["**"]);
    assert_eq!(tokenise("* *").unwrap(), ["*", "*",]);

    assert_eq!(tokenise("=<").unwrap(), ["=<"]);
    assert_eq!(tokenise("= <").unwrap(), ["=", "<",]);

    assert_eq!(tokenise(">=").unwrap(), [">="]);
    assert_eq!(tokenise("> =").unwrap(), [">", "=",]);
}

#[test]
fn tokenise_multiple_clauses() {
    let text = " p(a,[b,c|[\t]]).
        p(X,Y):- Q(X,Y), {Q}.
        :- [\"file/name\"], test.
        "
    .to_string();

    assert_eq!(
        tokenise(text).unwrap(),
        [
            "p",
            "(",
            "a",
            ",",
            "[",
            "b",
            ",",
            "c",
            "|",
            "[]",
            "]",
            ")",
            ".",
            "\n",
            "p",
            "(",
            "X",
            ",",
            "Y",
            ")",
            ":-",
            "Q",
            "(",
            "X",
            ",",
            "Y",
            ")",
            ",",
            "{",
            "Q",
            "}",
            ".",
            "\n",
            ":-",
            "[",
            "\"file/name\"",
            "]",
            ",",
            "test",
            ".",
            "\n"
        ]
    );
}

// ── source that ends early ────────────────────────────────────────────

#[test]
fn empty_source_has_no_tokens() {
    assert!(tokenise("").unwrap().is_empty());
    assert!(tokenise("   ").unwrap().is_empty());
    assert!(tokenise("% only a comment").unwrap().is_empty());
}

#[test]
fn source_may_end_in_a_slash() {
    assert_eq!(tokenise("a /").unwrap(), ["a", "/"]);
    assert_eq!(tokenise("/").unwrap(), ["/"]);
}

#[test]
fn source_may_end_in_an_opening_bracket() {
    assert_eq!(tokenise("p([ ").unwrap(), ["p", "(", "["]);
    assert_eq!(tokenise("p({\n").unwrap(), ["p", "(", "{", "\n"]);
    assert_eq!(tokenise("p( ").unwrap(), ["p", "("]);
}

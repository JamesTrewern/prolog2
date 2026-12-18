//! [`ParserError`]: the syntax errors the three parser stages report.
//!
//! The tokeniser, the tree builder and the loader each construct it, and
//! `crate::Error::Parser` carries it to the caller. `AtLine` wraps another
//! variant with the line it was found on.

use std::fmt;

/// A syntax error in Prolog source, from the tokeniser, the tree builder
/// or the loader.
#[derive(Debug)]
pub enum ParserError {
    // --- Lexer ---
    UnclosedStringLiteral {
        delimiter: char,
    },
    UnclosedComment,
    InvalidEscapeSequence,
    // --- Parser: token-level ---
    /// Expected a specific token; `got: None` means EOF was reached instead.
    Expected {
        expected: String,
        got: Option<String>,
    },
    UnexpectedToken {
        token: String,
    },
    UnexpectedEof,
    // --- Parser: structural ---
    MalformedSet,
    /// Covers malformed existential-quantification syntax in meta-rules/meta-facts.
    MalformedMetaRule {
        detail: String,
    },
    /// A clause names more variables than there are argument registers.
    TooManyVariables {
        count: usize,
    },
    // --- Location wrapper ---
    /// Wraps any other variant with the source line number.
    AtLine {
        line: usize,
        cause: Box<ParserError>,
    },
}

impl fmt::Display for ParserError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnclosedStringLiteral { delimiter } => {
                write!(f, "unexpected end of file, missing closing `{delimiter}`")
            }
            Self::UnclosedComment => write!(f, "unclosed multi-line comment"),
            Self::InvalidEscapeSequence => write!(f, "invalid escape sequence"),
            Self::Expected {
                expected,
                got: Some(got),
            } => write!(f, "expected `{expected}`, got `{got}`"),
            Self::Expected {
                expected,
                got: None,
            } => write!(f, "expected `{expected}`, got end of file"),
            Self::UnexpectedToken { token } => write!(f, "unexpected token `{token}`"),
            Self::UnexpectedEof => write!(f, "unexpected end of file"),
            Self::MalformedSet => write!(f, "incorrectly formatted set"),
            Self::MalformedMetaRule { detail } => write!(f, "malformed meta-rule: {detail}"),
            Self::TooManyVariables { count } => write!(
                f,
                "a clause may not contain more than {} variables, found {count}",
                crate::program::MAX_ARG_COUNT
            ),
            Self::AtLine { line, cause } => write!(f, "line {line}: {cause}"),
        }
    }
}

impl std::error::Error for ParserError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::AtLine { cause, .. } => Some(cause),
            _ => None,
        }
    }
}

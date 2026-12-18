//! Prolog source parsing.
//!
//! Converts Prolog source text into compiled heap terms via three stages:
//! tokenisation ([`tokeniser`](crate::parser::tokeniser)), syntax tree
//! construction ([`build_tree`](crate::parser::build_tree)), and heap encoding
//! ([`load_tree`](crate::parser::load_tree)).

mod build_tree;
mod load_tree;
mod symmetry;
mod term;
mod tokeniser;

pub(crate) use build_tree::TokenStream;
pub(crate) use load_tree::{build_clause, load_tree, Namespaces};
pub(crate) use tokeniser::tokenise;

// What the test helpers build a clause from source with.
#[cfg(test)]
pub(crate) use build_tree::TreeClause;
#[cfg(test)]
pub(crate) use load_tree::{extract_meta_rule_vars, extract_var_names_from_set};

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

//! Prolog source parsing.
//!
//! Converts Prolog source text into compiled heap terms via three stages:
//! tokenisation ([`tokeniser`](crate::parser::tokeniser)), syntax tree
//! construction ([`build_tree`](crate::parser::build_tree)), and heap encoding
//! ([`load_tree`](crate::parser::load_tree)).

mod build_tree;
mod error;
mod load_tree;
mod symmetry;
mod term;
mod tokeniser;

pub use error::ParserError;

pub(crate) use build_tree::TokenStream;
pub(crate) use load_tree::{build_clause, load_tree, Namespaces};
pub(crate) use tokeniser::tokenise;

// What the test helpers build a clause from source with.
#[cfg(test)]
pub(crate) use build_tree::TreeClause;
#[cfg(test)]
pub(crate) use load_tree::{extract_meta_rule_vars, extract_var_names_from_set};

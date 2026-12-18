//! Syntax tree construction: [`TokenStream`] parses tokens into `Term`s and
//! [`TreeClause`]s.
//!
//! [`TokenStream::parse_all`] reads a whole source text, a clause at a time,
//! and [`TokenStream::parse_goals`] reads a query. Infix operators are resolved
//! by precedence in [`TokenStream::parse_expression`]. `load_tree` takes the
//! result and encodes it.

use super::term::{
    CompoundKind::*,
    Term::{self, *},
};
use super::ParserError;

const INFIX_ORDER: &[&[&str]] = &[
    &[":"],
    &["**"],
    &["*", "/"],
    &["+", "-"],
    &[
        "==", "=\\=", "\\=", "=:=", "=~=", "is", ">", ">=", "<", "=<", "=", "=..",
    ],
];

/// One parsed clause, as [`TokenStream::parse_clause`] gives it and
/// [`load_tree`](super::load_tree::load_tree) encodes it.
#[derive(Debug, PartialEq, Clone)]
pub(crate) enum TreeClause {
    Fact(Term),
    Rule(Vec<Term>),
    MetaRule(Vec<Term>),
    MetaFact(Term, Term), // head and set of existentially quantified variables
}

/// A cursor over the tokens of one source text, with the line it is on
/// for error messages.
pub(crate) struct TokenStream {
    tokens: Vec<String>,
    idx: usize,
    line: usize,
}

impl TokenStream {
    pub(crate) fn new(tokens: Vec<String>) -> Self {
        TokenStream {
            tokens,
            idx: 0,
            line: 0,
        }
    }

    pub(super) fn next(&mut self) -> Option<&str> {
        loop {
            if self.idx == self.tokens.len() {
                return None;
            }
            match self.tokens[self.idx].as_str() {
                "\n" => {
                    self.idx += 1;
                    self.line += 1
                }
                token => {
                    self.idx += 1;
                    return Some(token);
                }
            }
        }
    }

    pub(super) fn peek(&self) -> Option<&str> {
        let mut idx = self.idx;
        loop {
            if idx == self.tokens.len() {
                return None;
            }
            match self.tokens[idx].as_str() {
                "\n" => {
                    idx += 1;
                }
                token => {
                    return Some(token);
                }
            }
        }
    }
}

/// A meta variable declaration: `P`, or `P:namespace`.
fn is_meta_var(term: &Term) -> bool {
    match term {
        Variable(_) => true,
        Compound(Func, terms) => {
            matches!(&terms[..], [Constant(op), Variable(_), Constant(_)] if op == ":")
        }
        _ => false,
    }
}

fn is_operator(token: &str) -> bool {
    INFIX_ORDER.iter().any(|group| group.contains(&token))
}

fn infix_order(operator: &str) -> usize {
    INFIX_ORDER
        .iter()
        .position(|ops| ops.contains(&operator))
        .unwrap()
}

fn resolve_infix(term_stack: &mut Vec<Term>, op_stack: &mut Vec<String>, max_precedence: usize) {
    while let Some(p) = op_stack.last().map(|operator| infix_order(operator)) {
        if p > max_precedence {
            break;
        }
        let op = Constant(op_stack.pop().unwrap());
        let right = term_stack.pop().unwrap();
        let left = term_stack.pop().unwrap();
        term_stack.push(Compound(Func, vec![op, left, right]));
    }
}

impl TokenStream {
    fn expect(&mut self, value: &str) -> Result<(), ParserError> {
        match self.next() {
            Some(token) if token == value => Ok(()),
            Some(token) => Err(ParserError::Expected {
                expected: value.into(),
                got: Some(token.into()),
            }),
            None => Err(ParserError::Expected {
                expected: value.into(),
                got: None,
            }),
        }
    }

    fn consume_args(&mut self) -> Result<Vec<Term>, ParserError> {
        let mut args = Vec::new();
        loop {
            args.push(self.parse_expression()?);
            match self.peek() {
                Some(")" | "|" | "]" | "}") => return Ok(args), // TODO: end consuming args based on certain conditions, don't accept all end tokens
                Some(",") => {
                    self.next();
                }
                Some(token) => {
                    return Err(ParserError::UnexpectedToken {
                        token: token.to_string(),
                    })
                }
                None => return Err(ParserError::UnexpectedEof),
            }
        }
    }

    pub(super) fn parse_term(&mut self) -> Result<Term, ParserError> {
        match self.peek().ok_or(ParserError::UnexpectedEof)? {
            "{" => {
                self.next();
                let args = self.consume_args()?;
                if self.next() == Some("}") {
                    Ok(Compound(Set, args))
                } else {
                    Err(ParserError::MalformedSet)
                }
            }
            "[" => {
                self.next();
                let head = self.consume_args()?;
                match self.next().ok_or(ParserError::UnexpectedEof)? {
                    "|" => {
                        let tail = Box::new(self.parse_expression()?);
                        self.expect("]")?;
                        Ok(List(head, tail))
                    }
                    "]" => Ok(List(head, Box::new(EmptyList))),
                    token => Err(ParserError::UnexpectedToken {
                        token: token.to_string(),
                    }),
                }
            }
            "[]" => {
                self.next();
                Ok(EmptyList)
            }
            "{}" => {
                self.next();
                Ok(EmptySet)
            }
            "()" => {
                self.next();
                Ok(Compound(Tup, vec![]))
            }
            "(" => {
                // Grouped expression or tuple
                self.next();
                let mut args = self.consume_args()?;
                self.expect(")")?;
                if args.len() == 1 {
                    Ok(args.pop().unwrap())
                } else {
                    Ok(Compound(Tup, args))
                }
            }
            token if is_operator(token) => {
                // Handle prefix operators (unary minus, unary plus)
                let op = self.next().unwrap().to_string();
                let operand = self.parse_term()?;
                Ok(Compound(Func, vec![Constant(op), operand]))
            }
            token => {
                let token = token.to_string();
                match Term::parse_unit(self.next().unwrap()) {
                    Some(functor @ (Constant(_) | Variable(_))) => {
                        if self.peek() == Some("(") {
                            self.next();
                            let mut args = self.consume_args()?;
                            args.insert(0, functor);
                            self.expect(")")?;
                            Ok(Compound(Func, args))
                        } else {
                            Ok(functor)
                        }
                    }
                    Some(unit) => Ok(unit),
                    None => Err(ParserError::UnexpectedToken {
                        token: token.to_string(),
                    }),
                }
            }
        }
    }

    pub(super) fn parse_expression(&mut self) -> Result<Term, ParserError> {
        let mut op_stack = Vec::<String>::new();
        let mut term_stack = Vec::<Term>::new();
        loop {
            //Consume a term
            if self.peek() == Some("(") {
                //Grouped Expression with brackets or tuple
                self.next();
                let mut args = self.consume_args()?;
                self.expect(")")?;
                if args.len() == 1 {
                    term_stack.push(args.pop().unwrap());
                } else {
                    term_stack.push(Compound(Tup, args));
                }
            } else {
                term_stack.push(self.parse_term()?);
            }

            //Is next token an operator
            match self.peek() {
                Some(operator) if is_operator(operator) => {
                    resolve_infix(&mut term_stack, &mut op_stack, infix_order(operator));
                    op_stack.push(operator.into());
                    self.next();
                }
                _ => break,
            }
        }

        resolve_infix(&mut term_stack, &mut op_stack, INFIX_ORDER.len());
        term_stack.pop().ok_or(ParserError::UnexpectedEof)
    }

    fn parse_body_literals(&mut self) -> Result<Vec<Term>, ParserError> {
        let mut body = Vec::new();
        loop {
            body.push(self.parse_expression()?);
            match self.next() {
                Some(",") => continue,
                Some(".") => break,
                Some(token) => {
                    return Err(ParserError::Expected {
                        expected: "',' or '.'".into(),
                        got: Some(token.to_string()),
                    })
                }
                None => return Err(ParserError::UnexpectedEof),
            }
        }
        Ok(body)
    }

    pub(crate) fn parse_clause(&mut self) -> Result<Option<TreeClause>, ParserError> {
        match self.peek() {
            None => Ok(None),
            Some(_) => {
                let mut literals = vec![self.parse_expression()?];
                match self.next() {
                    Some(":-") => {
                        literals.append(&mut self.parse_body_literals()?);
                        let len = literals.len();
                        let meta_rule = match literals.last() {
                            // Case 1: ...{P,Q,R}. — all constrained
                            Some(Compound(Set, eq_vars)) => {
                                if eq_vars.iter().any(|eq_var| !is_meta_var(eq_var)) {
                                    return Err(ParserError::MalformedMetaRule { detail: format!("incorrectly formatted existentially quantified variables: {:?}", eq_vars) });
                                }
                                true
                            }
                            // Case 2 or 3: last is [Q1,Q2] — unconstrained vars list
                            Some(List(vars, tail)) if matches!(tail.as_ref(), EmptyList) => {
                                if vars.iter().any(|v| !is_meta_var(v)) {
                                    return Err(ParserError::MalformedMetaRule { detail: format!("unconstrained variable list should only contain variables, got {:?}", vars) });
                                }
                                // Case 2: ...{P},[Q1,Q2]. — check if second-to-last is a constrained set
                                if len >= 2 {
                                    if let Compound(Set, eq_vars) = &literals[len - 2] {
                                        if eq_vars.iter().any(|eq_var| !is_meta_var(eq_var)) {
                                            return Err(ParserError::MalformedMetaRule { detail: format!("incorrectly formatted existentially quantified variables: {:?}", eq_vars) });
                                        }
                                    }
                                }
                                // Case 3: ...[Q1,Q2]. — no constrained set, just unconstrained list
                                true
                            }
                            _ => false,
                        };
                        if meta_rule {
                            Ok(Some(TreeClause::MetaRule(literals)))
                        } else {
                            Ok(Some(TreeClause::Rule(literals)))
                        }
                    }
                    Some(",") => {
                        // Could be a MetaFact: Head, {EQVars}.
                        let meta_data = self.parse_expression()?;
                        if let Compound(Set, eq_vars) = &meta_data {
                            if eq_vars.iter().any(|eq_var| !is_meta_var(eq_var)) {
                                return Err(ParserError::MalformedMetaRule { detail: format!("incorrectly formatted existentially quantified variables: {:?}", eq_vars) });
                            }
                            self.expect(".")?;
                            Ok(Some(TreeClause::MetaFact(
                                literals.pop().unwrap(),
                                meta_data,
                            )))
                        } else {
                            Err(ParserError::MalformedMetaRule { detail: format!("expected set of existentially quantified variables after comma in meta-fact, got {:?}", meta_data) })
                        }
                    }
                    Some(".") => Ok(Some(TreeClause::Fact(literals[0].clone()))),
                    Some(token) => Err(ParserError::Expected {
                        expected: "'.' or ',' or ':-'".into(),
                        got: Some(token.to_string()),
                    }),
                    None => Err(ParserError::UnexpectedEof),
                }
            }
        }
    }

    pub(crate) fn parse_goals(&mut self) -> Result<Vec<Term>, ParserError> {
        let mut literals = vec![self.parse_expression()?];
        loop {
            match self.next() {
                Some(",") => literals.push(self.parse_expression()?),
                Some(".") => break,
                Some(token) => {
                    return Err(ParserError::UnexpectedToken {
                        token: token.to_string(),
                    })
                }
                None => return Err(ParserError::UnexpectedEof),
            }
        }

        Ok(literals)
    }

    pub(crate) fn parse_all(&mut self) -> Result<Vec<TreeClause>, ParserError> {
        let mut clauses = Vec::<TreeClause>::new();
        loop {
            match self.parse_clause() {
                Ok(Some(clause)) => clauses.push(clause),
                Ok(None) => return Ok(clauses),
                Err(msg) => {
                    return Err(ParserError::AtLine {
                        line: self.line,
                        cause: Box::new(msg),
                    })
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "../../unit_tests/parser/build_tree.rs"]
mod tests;

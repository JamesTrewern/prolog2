//! Running an [`App`]: queries, the interactive loop and parallel learning.
//!
//! [`App::run`] is what the binary calls. With examples and a `parallel` block
//! it learns by top set construction ([`App::run_parallel`]); with examples
//! alone it runs them as one query; with none it starts the interactive loop.
//! [`App::query_session`] gives a [`QuerySession`], an iterator of
//! [`Solution`]s, for use as a library. Each query runs an `sld::Proof` over a
//! fresh `QueryHeap`.

use super::AppState;
use crate::term_utils::*;
use std::{process::ExitCode, sync::Arc};

use console::Term;
use rustyline::error::ReadlineError;

use super::builder::App;
use crate::bindings::VarBind::*;
use crate::{
    heap::{Heap, QueryHeap},
    parallel_generalise::ParallelGeneraliser,
    parser::{build_clause, tokenise, TokenStream},
    sld::Proof,
    top_set::learn,
    Error, Result,
};

impl App {
    /// Runs a Prolog query and prints each solution to stdout interactively.
    ///
    /// After each solution the user is prompted to press `;` or Space to
    /// search for the next solution, or Enter/`.` to stop. When
    /// [`App::auto`] is `true` the engine finds all solutions without
    /// prompting.
    ///
    /// Output format per solution:
    /// ```text
    /// TRUE
    /// VarName = value
    /// ```
    /// Followed by `FALSE` once the search space is exhausted or the user
    /// stops early.
    ///
    /// For programmatic access to solutions without any I/O, use
    /// [`App::query_session`] instead.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Parser`] if `query` contains a syntax error.
    pub fn start_query(&self, query: impl AsRef<str>) -> Result<()> {
        let mut session = self.query_session(query)?;
        loop {
            if let Some(solution) = session.next() {
                println!("TRUE");
                for (name, value) in &solution.bindings {
                    println!("{name} = {value}");
                }
                if !solution.hypothesis.is_empty() {
                    println!("{}", solution.hypothesis);
                }
                if !continue_proof(self.auto) {
                    break;
                }
            } else {
                println!("FALSE");
                break;
            }
        }
        Ok(())
    }

    /// Opens a [`QuerySession`] for a Prolog query string.
    ///
    /// Unlike [`App::start_query`], this method performs no I/O. Solutions are
    /// retrieved by calling [`Iterator::next`] on it (or by iterating,
    /// since [`QuerySession`] implements [`Iterator`]).
    ///
    /// The session borrows `self` for its lifetime, so the engine cannot be
    /// mutated while a session is open.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Parser`] if `query` contains a syntax error.
    pub fn query_session(&self, query: impl AsRef<str>) -> Result<QuerySession<'_>> {
        let query = query.as_ref();
        let literals = TokenStream::new(tokenise(query)?).parse_goals()?;

        let mut query_heap = QueryHeap::new(&self.prog_heap);
        let goals = build_clause(literals, None, &mut query_heap, true, &self.symbols);
        let mut vars = Vec::new();
        for literal in goals.iter() {
            vars.extend(
                query_heap
                    .term_vars(*literal, false)
                    .iter()
                    // Every variable in a parsed query was named as it was
                    // read, so the heap has a name for each.
                    .map(|&var_id| {
                        (
                            self.symbols
                                .var_symbol(var_id, query_heap.id())
                                .expect("a parsed query variable is always named")
                                .into(),
                            var_id,
                        )
                    }),
            );
        }
        let proof = Proof::new(&query_heap, &goals);
        Ok(QuerySession {
            heap: query_heap,
            proof,
            vars,
            state: self.state(),
        })
    }

    /// Opens a [`QuerySession`] built from the training examples set on this
    /// engine.
    ///
    /// Positive examples become goals; negative examples are wrapped in
    /// `not(...)`. This is a convenience wrapper around [`App::query_session`]
    /// using [`Examples::to_query`](super::Examples::to_query).
    ///
    /// # Errors
    ///
    /// Returns [`Error::Query`] if no examples have been set, or
    /// [`Error::Parser`] if the generated query string is malformed.
    pub fn query_session_from_examples(&self) -> Result<QuerySession<'_>> {
        self.query_session(
            self.examples
                .as_ref()
                .map(|examples| examples.to_query())
                .ok_or(Error::Query("No examples in app state".into()))?,
        )
    }

    /// High-level entry point — runs the engine and returns an exit code.
    ///
    /// Behaviour depends on the engine state:
    ///
    /// - **No examples set** — starts the interactive REPL ([`App::main_loop`]).
    /// - **Examples set, no parallel settings** — runs
    ///   [`App::start_query`] on the examples and exits.
    /// - **Examples set, parallel settings present** — runs
    ///   [`App::run_parallel`] and prints the hypotheses learned.
    pub fn run(mut self) -> ExitCode {
        match &self.examples {
            Some(examples) => match self.parallel {
                Some(_) => self.run_parallel().map_or_else(
                    |e| {
                        eprintln!("error: {e}");
                        ExitCode::FAILURE
                    },
                    |_| ExitCode::SUCCESS,
                ),
                None => self.start_query(examples.to_query()).map_or_else(
                    |e| {
                        eprintln!("{e}");
                        ExitCode::FAILURE
                    },
                    |_| ExitCode::SUCCESS,
                ),
            },
            None => self.main_loop(),
        }
    }

    /// Learns from the configured examples by top set construction and
    /// reduction, generalising from every positive example in parallel
    /// (detailed in the [README](https://github.com/JamesTrewern/prolog2/tree/master/README.md)),
    /// printing its progress and returning each hypothesis found
    /// as Prolog source, or `None` if no valid hypothesis was found.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Query`] if no examples are set, [`Error::Example`]
    /// if an example is not a ground literal, or [`Error::Setting`] if
    /// `max_clause` is more than top set construction supports.
    pub fn run_parallel(&mut self) -> Result<Option<Vec<String>>> {
        let Some(examples) = self.examples.clone() else {
            return Err(Error::Query("No examples in app state".into()));
        };
        learn::<ParallelGeneraliser>(
            examples,
            AppState::new(&self.program, &self.symbols, self.resolution),
            &mut self.prog_heap,
            self.parallel.unwrap_or_default(),
        )
    }

    /// Runs the interactive read-eval-print loop.
    ///
    /// Presents a `?- ` prompt and accepts Prolog queries terminated by a
    /// `.` at the end of a line. Multi-line queries are supported; a `|  `
    /// continuation prompt is shown until one is read.
    ///
    /// Input history is persisted to `~/.prolog2_history` across sessions.
    /// Arrow keys provide cursor movement (left/right) and history navigation
    /// (up/down). Press Ctrl+C or Ctrl+D to exit.
    pub fn main_loop(&self) -> ExitCode {
        let mut rl = rustyline::DefaultEditor::new().expect("Failed to initialise line editor");

        let history_path = home::home_dir().map(|p| p.join(".prolog2_history"));
        if let Some(path) = &history_path {
            let _ = rl.load_history(path); // silently ignore if file doesn't exist yet
        }

        let mut buffer = String::new();
        loop {
            let prompt = if buffer.is_empty() { "?- " } else { "|  " };
            match rl.readline(prompt) {
                Ok(line) => {
                    buffer.push_str(&line);
                    buffer.push('\n');
                    if query_complete(&buffer) {
                        // Store the full query in history, collapsing newlines for readability
                        let entry = buffer.trim().replace('\n', " ");
                        let _ = rl.add_history_entry(&entry);
                        match self.start_query(&buffer) {
                            Ok(_) => {}
                            Err(error) => println!("{error}"),
                        }
                        buffer.clear();
                    }
                }
                Err(ReadlineError::Interrupted) => {
                    // Ctrl+C — quit the REPL
                    break;
                }
                Err(ReadlineError::Eof) => {
                    // Ctrl+D — quit the REPL
                    break;
                }
                Err(error) => {
                    println!("error: {error}");
                    break;
                }
            }
        }

        if let Some(path) = &history_path {
            let _ = rl.save_history(path);
        }

        ExitCode::SUCCESS
    }
}

/// Whether the lines read so far end a query: the last ends with a `.`, so
/// one inside a number or a string on an earlier line does not.
fn query_complete(buffer: &str) -> bool {
    buffer.trim_end().ends_with('.')
}

fn continue_proof(auto: bool) -> bool {
    if auto {
        return true;
    }
    let term = Term::stderr();
    loop {
        if let Some(more) = key_continues(term.read_key_raw()) {
            return more;
        }
    }
}

/// Whether a key asks for another solution, or `None` if it asks nothing.
/// With no key to read, as when not run from a terminal, the answer is no.
fn key_continues(key: std::io::Result<console::Key>) -> Option<bool> {
    match key {
        Ok(console::Key::Char(' ' | ';') | console::Key::Tab) => Some(true),
        Ok(console::Key::Enter | console::Key::Backspace | console::Key::Char('.')) | Err(_) => {
            Some(false)
        }
        Ok(_) => None,
    }
}

/// An active proof-search session for a single Prolog query.
///
/// Created by [`App::query_session`] or [`App::query_session_from_examples`].
/// Borrows the engine for its lifetime.
///
/// Solutions are retrieved one at a time by iterating it.
/// `QuerySession` also implements [`Iterator`]`<Item = `[`Solution`]`>`, so it
/// can be used directly in `for` loops or with iterator adaptors.
///
/// Backtracking state is kept between calls, so each `next` resumes the
/// proof search from where it left off.
pub struct QuerySession<'a> {
    heap: QueryHeap<'a>,
    proof: Proof<'a>,
    vars: Vec<(Arc<str>, usize)>, // (variable name, var id)
    state: AppState<'a>,
}

/// A single solution returned by [`QuerySession`].
#[derive(Debug)]
pub struct Solution {
    /// Variable bindings as `(name, display_string)` pairs, in the order the
    /// variables appear in the query.
    pub bindings: Vec<(Arc<str>, String)>,
    /// Any clauses learned by this proof,
    /// rendered as a Prolog source string. Empty if no hypothesis was formed.
    pub hypothesis: String,
}

impl<'a> Iterator for QuerySession<'a> {
    type Item = Solution;

    fn next(&mut self) -> Option<Self::Item> {
        if self.proof.prove(&mut self.heap, self.state) {
            let bindings = self
                .vars
                .iter()
                .map(|(name, var_id)| {
                    (
                        name.clone(),
                        match self.heap.var_deref(*var_id) {
                            VarId(var_id) => self.heap.var_string(var_id, self.state.symbols),
                            Addr(addr) => self.heap.term_string(addr, self.state.symbols),
                        },
                    )
                })
                .collect();
            let hypothesis = if !self.proof.hypothesis.is_empty() {
                let clause_strings = self.proof.hypothesis.clause_strings(
                    &mut self.heap,
                    self.state.program,
                    self.state.symbols,
                );
                hypothesis_text(&clause_strings)
            } else {
                String::new()
            };
            Some(Solution {
                bindings,
                hypothesis,
            })
        } else {
            None
        }
    }
}

/// A learned hypothesis as text, a clause to a line.
///
/// A predicate invented by the proof is still an unbound variable and would
/// print as `Ref_<id>`, so each is named `pred_1`, `pred_2`, ... in the order
/// they first appear. Only a variable in functor position, directly before
/// a `(`, is a predicate.
fn hypothesis_text(clauses: &[String]) -> String {
    let is_name = |c: char| c.is_alphanumeric() || c == '_';
    let mut invented: Vec<&str> = Vec::new();
    let mut text = String::new();
    for clause in clauses {
        let mut rest = clause.as_str();
        while let Some(first) = rest.chars().next() {
            // Either a whole name or a single other character.
            let end = match is_name(first) {
                true => rest.find(|c| !is_name(c)).unwrap_or(rest.len()),
                false => first.len_utf8(),
            };
            let (word, after) = rest.split_at(end);
            let variable_predicate = after.starts_with('(')
                && word
                    .strip_prefix(UNNAMED_VAR_PREFIX)
                    .is_some_and(|id| !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()));
            if variable_predicate {
                let number = invented
                    .iter()
                    .position(|seen| *seen == word)
                    .unwrap_or_else(|| {
                        invented.push(word);
                        invented.len() - 1
                    });
                text.push_str(&format!("{INVENTED_PREFIX}{}", number + 1));
            } else {
                text.push_str(word);
            }
            rest = after;
        }
        text.push('\n');
    }
    text
}

#[cfg(test)]
#[path = "../../unit_tests/app/run.rs"]
mod tests;

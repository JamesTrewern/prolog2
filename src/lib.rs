#![warn(unreachable_pub)]
//! # Prolog²
//!
//! A Meta-Interpretive Learning (MIL) framework implementing native second-order
//! SLD resolution. Prolog² extends traditional Prolog with the ability to write
//! higher-order clauses without the `=...` operator, and with meta-clauses(meta-rules)
//! to learn a hypothesis from a higher order proof.
//!
//! ## Library usage
//!
//! The library has two main uses: building an engine in code and querying
//! it, and extending the engine with predicate functions written in Rust.
//!
//! ### Building an engine and sending queries
//!
//! [`app::App`] is a builder. [`App::default`](app::App::default) starts with
//! the standard predicate modules loaded, and each method adds to it: Prolog
//! source ([`load_code`](app::App::load_code),
//! [`load_file`](app::App::load_file), [`load_dir`](app::App::load_dir)),
//! body predicates for learning
//! ([`add_body_predicates`](app::App::add_body_predicates)), and settings
//! ([`resolution`](app::App::resolution), [`parallel`](app::App::parallel)).
//! The same can be read from a JSON config file with
//! [`App::from_config_json`](app::App::from_config_json).
//!
//! [`App::query_session`](app::App::query_session) then proves a query,
//! returning an iterator over its [`Solution`](app::Solution)s. Each holds
//! the variable bindings and any hypothesis learned by that proof.
//!
//! ```
//! use prolog2::app::App;
//!
//! # fn main() -> prolog2::Result<()> {
//! let app = App::default()
//!     .load_code("parent(ann, bob). parent(bob, cat).")?
//!     .resolution(|resolution| resolution.max_depth(10));
//!
//! for solution in app.query_session("parent(ann, X).")? {
//!     for (name, value) in &solution.bindings {
//!         println!("{name} = {value}");
//!     }
//! }
//! # Ok(())
//! # }
//! ```
//!
//! To learn from examples, set them with [`App::examples`](app::App::examples)
//! (file paths or lists of literals, see [`Examples`]) and either query them
//! with [`App::query_session_from_examples`](app::App::query_session_from_examples)
//! or run the parallel learner with
//! [`App::run_parallel`](app::App::run_parallel).
//! [`App::run`](app::App::run) is what the binary calls: it picks between
//! those and the interactive loop from what has been set.
//!
//! ### Writing a predicate function
//!
//! The engine is extended through the **predicate module** system. A
//! [`predicate_modules::PredicateModule`] bundles Rust predicate functions
//! together with optional Prolog source code, and is registered with
//! [`App::load_module`](app::App::load_module). Examples of builtin predicate
//! functions can be found at
//! <https://github.com/JamesTrewern/prolog2/tree/master/src/predicate_modules>.
//!
//! A predicate function, `pred_fn` for short, is a Rust function with the
//! signature defined by
//! [`predicate_modules::PredicateFunction`]. It receives the current heap, the
//! hypothesis being constructed, the heap address of the goal term, the predicate
//! table, and the engine configuration. It returns a [`predicate_modules::PredReturn`]
//! indicating:
//!
//! - [`predicate_modules::PredReturn::True`] — success with no heap side-effects.
//! - [`predicate_modules::PredReturn::False`] — deterministic failure; the engine backtracks.
//! - [`predicate_modules::PredReturn::Success`] — success with a list of `(source, target)` variable
//!   bindings to apply on the heap, and an optional list of new sub-goals to resolve.
//!
//! For the common case of a simple boolean check, `bool` converts directly via
//! `Into<PredReturn>`.
//!
//! ```
//! use std::process::ExitCode;
//! use prolog2::{app::App, ResolutionConfig};
//! use prolog2::predicate_modules::{
//!     MATHS, META_PREDICATES, PredReturn, PredicateFunction, PredicateModule,
//! };
//! use prolog2::heap::QueryHeap;
//! use prolog2::program::Hypothesis;
//! use prolog2::program::PredicateTable;
//!
//! fn my_pred(
//!     heap: &mut QueryHeap,
//!     hypothesis: &Hypothesis,
//!     goal: usize,
//!     pred_table: &PredicateTable,
//!     config: ResolutionConfig,
//! ) -> PredReturn {
//!     // Custom predicate logic here
//!     true.into()
//! }
//!
//! static MY_MODULE: PredicateModule = (
//! &[("my_pred", 1, my_pred)],
//! &[]
//! );
//!
//! fn main() -> ExitCode {
//!     let app = App::default()
//!         .load_module(&MY_MODULE).expect("failed to load MY_MODULE");
//!     app.run()
//! }
//! ```
//!
//! ## Error handling
//!
//! Fallible operations return [`Result<T>`], a type alias for
//! `std::result::Result<T, `[`Error`]`>`. The [`Error`] enum covers all error
//! categories the engine can produce:
//!
//! - [`Error::IO`] — I/O errors when reading source files.
//! - [`Error::Config`] — JSON deserialisation failures for `config.json`.
//! - [`Error::Parser`] — structured parse errors from the Prolog parser; wraps a
//!   [`parser::ParserError`] which carries source-line information via its
//!   `AtLine` variant.
//! - [`Error::Query`] — a query could not be executed (e.g. bad goal syntax).
//! - [`Error::BodyPred`] — a body-predicate specification in the config is invalid.
//! - [`Error::Module`] — a predicate module could not be loaded (e.g. duplicate predicate).
//! - [`Error::Example`] — a training example is not a single literal.
//! - [`Error::NameSpace`] — a meta rule uses a namespace that does not exist,
//!   or an existing namespace was given again.

// ── inline capacities ────────────────────────────────────────────────────
//
// Each of these is the inline length of a `SmallVec` held by a struct that
// is created often enough for a heap allocation to show up in a profile.
// They are gathered here because the same literal `5` previously stood for
// four unrelated things, and because each one is a measured figure rather
// than a guess: the comments record what was measured, so a future change
// of workload can be checked against them rather than re-derived.
//
// All of them spill correctly when exceeded; the sizes are chosen to cover
// what occurs, not to impose a limit.

/// Literals in a clause -- its head plus body.
///
/// Measured over `colreg/setup_take_action`: 84% of clauses have 3, none had
/// more than 5.
pub const LITERALS_DEFAULT_SIZE: usize = 5;

/// Meta-variable bindings recorded by one `MetaSub`.
///
/// One per meta variable of the clause's template, so the count is that
/// template's second-order arity.
pub const META_SUBS_DEFAULT_SIZE: usize = 4;

/// Clauses defining one invented predicate.
///
/// Bounded in principle by `max_clause`, which the learner refuses above
/// `MAX_PRED_DEFS`.
pub const PRED_DEF_DEFAULT_SIZE: usize = 4;

/// Argument registers for one clause.
///
/// Measured over the same program: the widest clause needed 6, and the
/// boxed fallback was never taken in 15.4 million unifications.
pub const ARG_REGS_DEFAULT_SIZE: usize = 8;

/// Constrained variables of one clause.
///
/// Measured over `colreg/setup_take_action`: 388 clauses recorded
/// constraints at all, half of them none, and none more than 4. A cold path
/// -- sized for the shape of the data rather than for throughput.
pub const CONSTRAINTS_DEFAULT_SIZE: usize = 4;

/// Variables bound by one unification, to be undone on backtracking.
///
/// Measured over the same program: 84% of successful unifications bind
/// nothing at all, 99% bind at most one, and none bound more than three.
/// Four leaves a margin above that without spilling.
///
/// Deliberately *not* tuned on cycle counts. Sweeping this constant moves
/// cycles by up to 12% with the instruction count, branch misses and cache
/// misses all unchanged to within a percent -- an effect that is
/// reproducible across workloads but that no mechanism here explains, and
/// that is not monotonic in the resulting `Substitution` size. Picking the
/// fastest number would be fitting to an unexplained artefact; the figure
/// above comes from the data.
pub const BINDINGS_DEFAULT_SIZE: usize = 4;

/// The variables one unification bound, in the order they were bound.
///
/// Held inline because unification runs tens of millions of times and almost
/// always binds nothing: a `Box<[usize]>` here cost an allocation per call
/// even when empty.
pub type Bindings = smallvec::SmallVec<[usize; BINDINGS_DEFAULT_SIZE]>;

/// Application builder and configuration types.
pub mod app;
/// Heap memory management: cells, query heaps, and the symbol database.
pub mod heap;
/// Learning strategies built on top of prolog^2 engine.
///
/// Private: the strategies are reached through [`App`](app::App), not named
/// directly.
mod learners;
/// Prolog source parsing: tokenisation, syntax tree construction, and term
/// encoding.
///
/// Private: parsing is driven through [`App`](app::App), and the one type a
/// caller needs, [`ParserError`], is re-exported at the crate root.
mod parser;
/// Built-in predicate modules and the predicate module system.
pub mod predicate_modules;
/// Program representation: clauses, hypotheses, and the predicate table.
pub mod program;
/// Resolution engine: proof search, unification, and term building.
pub mod resolution;

/// Data structures that depend on nothing else in the crate: bit sets,
/// bit tables and a graph over them.
mod utils;

// Re-export commonly used types at crate root.
pub use app::{BodyPred, Config, ExampleSource, Examples, ParallelConfig, ResolutionConfig};
pub use parser::ParserError;

use std::fmt;

#[derive(Debug)]
pub enum Error {
    IO(std::io::Error),
    Config(serde_json::Error),
    Parser(ParserError),
    Query(String),
    BodyPred(String),
    Module(String),
    Example(String),
    /// An unknown namespace was used, or an existing one was given again.
    NameSpace(String),
}

pub type Result<T> = std::result::Result<T, Error>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IO(e) => write!(f, "IO error: {e}"),
            Self::Config(e) => write!(f, "config error: {e}"),
            Self::Parser(e) => write!(f, "parse error: {e}"),
            Self::Query(msg) => write!(f, "query error: {msg}"),
            Self::BodyPred(msg) => write!(f, "body predicate error: {msg}"),
            Self::Module(msg) => write!(f, "module error: {msg}"),
            Self::Example(msg) => write!(f, "example error: {msg}"),
            Self::NameSpace(msg) => write!(f, "namespace error: {msg}"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::IO(e) => Some(e),
            Self::Config(e) => Some(e),
            Self::Parser(e) => Some(e),
            _ => None,
        }
    }
}

impl From<std::io::Error> for Error {
    fn from(value: std::io::Error) -> Self {
        Error::IO(value)
    }
}

impl From<serde_json::Error> for Error {
    fn from(value: serde_json::Error) -> Self {
        Error::Config(value)
    }
}

impl From<ParserError> for Error {
    fn from(value: ParserError) -> Self {
        Error::Parser(value)
    }
}

/// Normalise a hypothesis (list of clause strings) so that functionally
/// identical hypotheses — differing only in invented predicate numbering —
/// produce the same canonical form.
///
/// Algorithm:
/// 1. Build a "skeleton" of each clause by replacing every `pred_\d+` with `pred_$`.
/// 2. Compute a sort order over clause indices using `(skeleton.len(), skeleton)`.
/// 3. Walk the original clauses in that order; assign `pred_1`, `pred_2`, …
///    to each unique `pred_\d+` token in order of first appearance.
/// 4. Apply the renaming to all clauses and return them in the sorted order.
pub(crate) fn normalise_hypothesis(clauses: &[String]) -> Vec<String> {
    if clauses.is_empty() {
        return Vec::new();
    }

    // 1. Build skeletons
    let skeletons: Vec<String> = clauses
        .iter()
        .map(|c| replace_pred_ids(c, "pred_$"))
        .collect();

    // 2. Sort indices by (skeleton length, skeleton lexicographic)
    let mut order: Vec<usize> = (0..clauses.len()).collect();
    order.sort_by(|&a, &b| {
        skeletons[a]
            .len()
            .cmp(&skeletons[b].len())
            .then_with(|| skeletons[a].cmp(&skeletons[b]))
    });

    // 3. Walk in sorted order, enumerate invented predicates by first appearance
    let mut mapping: Vec<(String, String)> = Vec::new();
    let mut counter = 1usize;
    for &idx in &order {
        for token in find_pred_tokens(&clauses[idx]) {
            if !mapping.iter().any(|(old, _)| old == &token) {
                mapping.push((token, format!("pred_{counter}")));
                counter += 1;
            }
        }
    }

    // 4. Apply renaming in sorted clause order.
    //
    // Rewritten in a single scanning pass rather than by repeated
    // `str::replace`. Sequential replacement is unsound here because the
    // names it writes are drawn from the same space as the names it is
    // still looking for: renaming `pred_5` to `pred_2` and then `pred_2` to
    // `pred_3` would rewrite the text produced by the first step. Scanning
    // once and substituting each token as it is found cannot do that, and
    // it also removes the need to order the mapping by token length to
    // avoid `pred_1` matching inside `pred_10`.
    order
        .iter()
        .map(|&idx| {
            let s = &clauses[idx];
            let bytes = s.as_bytes();
            let mut out = String::with_capacity(s.len());
            let mut i = 0;
            while i < bytes.len() {
                match invented_pred_token_end(bytes, i) {
                    Some(end) => {
                        let token = &s[i..end];
                        match mapping.iter().find(|(old, _)| old == token) {
                            Some((_, new)) => out.push_str(new),
                            None => out.push_str(token),
                        }
                        i = end;
                    }
                    None => {
                        out.push(bytes[i] as char);
                        i += 1;
                    }
                }
            }
            out
        })
        .collect()
}

/// Find the invented-predicate token starting at `i`, if there is one.
///
/// Returns the index just past the token. Two spellings count:
///
/// * `pred_\d+` — the historical form, from when invention minted a fresh
///   constant symbol for each new predicate.
/// * `Ref_\d+` **immediately followed by `(`** — what an invented predicate
///   renders as now that invention leaves it as an unbound variable. The
///   `(` requirement restricts this to functor position, because an ordinary
///   free variable sitting in an argument slot renders as `Ref_\d+` too and
///   must not be renumbered as though it were a predicate.
fn invented_pred_token_end(bytes: &[u8], i: usize) -> Option<usize> {
    let (prefix, needs_functor_position) = if bytes[i..].starts_with(b"pred_") {
        (&b"pred_"[..], false)
    } else if bytes[i..].starts_with(b"Ref_") {
        (&b"Ref_"[..], true)
    } else {
        return None;
    };

    let mut j = i + prefix.len();
    if j >= bytes.len() || !bytes[j].is_ascii_digit() {
        return None;
    }
    while j < bytes.len() && bytes[j].is_ascii_digit() {
        j += 1;
    }
    // Word boundary: `pred_1x` and `pred_1_2` are not tokens.
    if j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
        return None;
    }
    if needs_functor_position && bytes.get(j) != Some(&b'(') {
        return None;
    }
    Some(j)
}

/// Replace every invented-predicate token in `s` with `replacement`.
fn replace_pred_ids(s: &str, replacement: &str) -> String {
    let mut result = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match invented_pred_token_end(bytes, i) {
            Some(end) => {
                result.push_str(replacement);
                i = end;
            }
            None => {
                result.push(bytes[i] as char);
                i += 1;
            }
        }
    }
    result
}

/// Find all invented-predicate tokens in `s`, in order of appearance.
fn find_pred_tokens(s: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match invented_pred_token_end(bytes, i) {
            Some(end) => {
                tokens.push(s[i..end].to_string());
                i = end;
            }
            None => i += 1,
        }
    }
    tokens
}

/// Convenience: produce a canonical key string from a hypothesis for deduplication.
#[cfg(test)]
fn hypothesis_canonical_key(clauses: &[String]) -> String {
    normalise_hypothesis(clauses).join("|")
}

#[cfg(test)]
mod normalise_tests {
    use super::*;

    #[test]
    fn identical_structure_different_ids() {
        let h1 = vec![
            "in_cluster(Arg_0):-Arg_0(Arg_1),pred_42(Arg_1,Arg_2).".to_string(),
            "pred_42(Arg_0,Arg_1):-ring(Arg_0,Arg_1),aromatic(Arg_1,Arg_1).".to_string(),
        ];
        let h2 = vec![
            "in_cluster(Arg_0):-Arg_0(Arg_1),pred_99(Arg_1,Arg_2).".to_string(),
            "pred_99(Arg_0,Arg_1):-ring(Arg_0,Arg_1),aromatic(Arg_1,Arg_1).".to_string(),
        ];
        assert_eq!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
    }

    #[test]
    fn different_structure_different_keys() {
        let h1 = vec![
            "in_cluster(Arg_0):-Arg_0(Arg_1),pred_1(Arg_1,Arg_2).".to_string(),
            "pred_1(Arg_0,Arg_1):-ring(Arg_0,Arg_1).".to_string(),
        ];
        let h2 = vec![
            "in_cluster(Arg_0):-Arg_0(Arg_1),pred_1(Arg_1,Arg_2).".to_string(),
            "pred_1(Arg_0,Arg_1):-bound(Arg_0,Arg_1).".to_string(),
        ];
        assert_ne!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
    }

    #[test]
    fn multiple_invented_predicates() {
        let h1 = vec![
            "in_cluster(A):-A(M),pred_50(M,P).".to_string(),
            "pred_50(X,Z):-pred_51(X,Y),bound(Y,Z).".to_string(),
            "pred_51(X,Y):-ring(X,Y),aromatic(Y,Y).".to_string(),
        ];
        let h2 = vec![
            "in_cluster(A):-A(M),pred_7(M,P).".to_string(),
            "pred_7(X,Z):-pred_8(X,Y),bound(Y,Z).".to_string(),
            "pred_8(X,Y):-ring(X,Y),aromatic(Y,Y).".to_string(),
        ];
        assert_eq!(hypothesis_canonical_key(&h1), hypothesis_canonical_key(&h2));
    }

    #[test]
    fn pred_10_not_confused_with_pred_1() {
        let tokens = find_pred_tokens("pred_1(X):-pred_10(X,Y).");
        assert_eq!(tokens, vec!["pred_1", "pred_10"]);
    }
}

// #[cfg(test)]
// mod examples;

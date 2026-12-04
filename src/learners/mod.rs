//! Top Program Construction, parallelised.
//!
//! The stages, in the order [`parallel`] runs them:
//!
//! 1. **Generalise** (`parallel_mil`): each positive example is searched on
//!    its own thread for every sub hypothesis that proves it, and the
//!    predicates they invent are merged (`predicate_unification`).
//! 2. **Combine** (`sub_h_comb`): the sub hypotheses are profiled against
//!    the examples, filtered by the negative noise bound, searched for
//!    groups covering the positives, and the best hypotheses of those
//!    groups returned. Each is printed with its single clause predicates
//!    unfolded (`inline`).

mod inline;
mod parallel_mil;
mod predicate_unification;
mod sub_h_comb;

pub(crate) use parallel_mil::parallel;

use crate::{
    heap::ProgramHeap,
    parser::{build_clause, tokenise, TokenStream},
};

/// Compile every example onto the program heap once, returning each one's
/// goal address.
fn compile_examples(examples: &[String], heap: &mut ProgramHeap) -> Vec<usize> {
    examples
        .iter()
        .map(|example| {
            let literals = match TokenStream::new(
                // An example is the literal alone; the parser wants its `.`.
                tokenise(format!("{example}."))
                    .unwrap_or_else(|e| panic!("Example '{example}': {e}")),
            )
            .parse_goals()
            {
                Ok(literals) => literals,
                Err(e) => panic!("Example '{example}' incorrectly formatted: {e}"),
            };

            let mut vars = Vec::new();
            for literal in &literals {
                literal.extract_vars(&mut vars);
            }
            if !vars.is_empty() {
                todo!(
                    "example '{example}' contains the variable(s) {vars:?}; only ground \
                     examples can be compiled onto the shared program heap, because a \
                     variable needs a register per proof"
                );
            }

            build_clause(literals, None, heap, false)[0]
        })
        .collect()
}

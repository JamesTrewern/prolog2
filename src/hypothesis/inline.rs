//! Unfolding of the predicates a hypothesis defines with one clause.
//!
//! A learned hypothesis often names a conjunction of literals with an
//! invented predicate that is called from elsewhere:
//!
//! ```text
//! t(A,B):-pred_1(A,B).
//! pred_1(A,B):-q(A,B),r(A,B).
//! ```
//!
//! [`inline`] replaces each such call with the body it stands for and drops
//! the definition, leaving `t(A,B):-q(A,B),r(A,B).`

use crate::app::SymbolDB;
use crate::term_utils::*;
use std::collections::HashMap;

use crate::{
    heap::{Heap, Tag::*},
    hypothesis::ClauseH,
    program::{Clause, PredicateTable, SymbolArity},
};

/// `clauses` with every call to an unfoldable predicate replaced by that
/// predicate's body, and its definition removed.
///
/// A predicate is unfolded when all of these hold:
///
/// * one clause defines it, and that clause does not call it;
/// * it is not in `keep` (the predicates being learned) and the program
///   has no clauses of its own for it;
/// * its head arguments are distinct variables;
/// * another clause calls it, and its symbol appears nowhere but as the
///   predicate of a literal.
///
/// Unfolding can leave two body literals or two clauses identical; only
/// the first of each is kept. The clauses must be on `heap` with their
/// variables as `Arg` cells; new literals are built onto it. A hypothesis
/// holding a `Var` cell is returned as it is.
pub(super) fn inline(
    mut clauses: ClauseH,
    keep: &[SymbolArity],
    heap: &mut impl Heap,
    predicate_table: &PredicateTable,
    symbols: &SymbolDB,
) -> ClauseH {
    if clauses.iter().any(|clause| has_var_cell(clause, heap)) {
        return clauses;
    }

    // Each pass removes one definition, so this ends.
    while let Some(index) = unfoldable(&clauses, keep, heap, predicate_table) {
        let def = clauses.remove(index);
        let key = heap.symbol_arity(def.head());
        let head_args = head_arg_ids(def.head(), heap).expect("checked by `unfoldable`");
        for clause in clauses.iter_mut() {
            let mut next_arg = next_arg_id(clause, heap);
            let mut literals = vec![clause.head()];
            for &literal in clause.body() {
                if heap.symbol_arity(literal) != key {
                    literals.push(literal);
                    continue;
                }
                // Head variables stand for the call's arguments; any other
                // variable of the definition is new to this clause.
                let call_args = heap.str_args(literal);
                let bound: Vec<(usize, usize)> = head_args
                    .iter()
                    .copied()
                    .zip(call_args.into_iter().skip(1))
                    .collect();
                let mut fresh = HashMap::new();
                for &def_literal in def.body() {
                    literals.push(unfold(heap, def_literal, &bound, &mut fresh, &mut next_arg));
                }
            }
            *clause = Clause::new(literals, None, next_arg);
        }
    }

    for clause in clauses.iter_mut() {
        let mut literals: Vec<usize> = vec![clause.head()];
        for &literal in clause.body() {
            if !literals[1..]
                .iter()
                .any(|&kept| heap.term_equal(kept, literal))
            {
                literals.push(literal);
            }
        }
        *clause = Clause::new(literals, None, clause.max_arg);
    }
    let mut seen = Vec::new();
    clauses.retain(|clause| {
        let text = clause.to_string(heap, symbols);
        let new = !seen.contains(&text);
        seen.push(text);
        new
    });
    clauses
}

/// Index of the definition of a predicate [`inline`] may unfold.
fn unfoldable(
    clauses: &[Clause],
    keep: &[SymbolArity],
    heap: &impl Heap,
    predicate_table: &PredicateTable,
) -> Option<usize> {
    let keys: Vec<SymbolArity> = clauses
        .iter()
        .map(|clause| heap.symbol_arity(clause.head()))
        .collect();
    (0..clauses.len()).find(|&index| {
        let key = keys[index];
        let def = &clauses[index];
        let calls = |clause: &Clause| {
            clause
                .body()
                .iter()
                .any(|&literal| heap.symbol_arity(literal) == key)
        };
        keys.iter().filter(|&&other| other == key).count() == 1
            && !keep.contains(&key)
            && predicate_table.get_predicate(key).is_none()
            && !calls(def)
            && head_arg_ids(def.head(), heap).is_some()
            && clauses.iter().any(calls)
            && !clauses
                .iter()
                .any(|clause| names_symbol(clause, key.0, heap))
    })
}

/// The `Arg` ids of a head whose arguments are distinct variables.
fn head_arg_ids(head: usize, heap: &impl Heap) -> Option<Vec<usize>> {
    if heap[head].0 != Comp {
        return (heap[head].0 == Con).then(Vec::new);
    }
    let mut ids = Vec::new();
    for addr in heap.str_args(head).into_iter().skip(1) {
        match heap[addr] {
            (Arg, id) if !ids.contains(&id) => ids.push(id),
            _ => return None,
        }
    }
    Some(ids)
}

/// The cells of the term at `addr`.
fn cells(addr: usize, heap: &impl Heap) -> std::ops::Range<usize> {
    addr..addr + heap.term_len(addr)
}

fn has_var_cell(clause: &Clause, heap: &impl Heap) -> bool {
    clause
        .iter()
        .any(|&literal| cells(literal, heap).any(|addr| heap[addr].0 == Var))
}

/// Whether `symbol` appears in `clause` other than as a literal's predicate.
fn names_symbol(clause: &Clause, symbol: usize, heap: &impl Heap) -> bool {
    clause.iter().any(|&literal| {
        let predicate = match heap[literal].0 {
            Comp => literal + 1,
            _ => literal,
        };
        cells(literal, heap).any(|addr| addr != predicate && heap[addr] == (Con, symbol))
    })
}

/// The lowest `Arg` id `clause` does not use.
fn next_arg_id(clause: &Clause, heap: &impl Heap) -> usize {
    clause
        .iter()
        .flat_map(|&literal| cells(literal, heap))
        .filter_map(|addr| match heap[addr] {
            (Arg, id) => Some(id + 1),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

/// A copy of the definition's body literal at `src` for one call: each
/// variable in `bound` becomes the call argument it is paired with, and
/// every other variable the next unused `Arg` id, shared through `fresh`.
fn unfold(
    heap: &mut impl Heap,
    src: usize,
    bound: &[(usize, usize)],
    fresh: &mut HashMap<usize, usize>,
    next_arg: &mut usize,
) -> usize {
    let new_addr = heap.heap_len();
    for addr in cells(src, heap) {
        match heap[addr] {
            (Arg, id) => match bound.iter().find(|(arg_id, _)| *arg_id == id) {
                Some(&(_, call_arg)) => heap.copy_term(call_arg),
                None => {
                    let id = *fresh.entry(id).or_insert_with(|| {
                        *next_arg += 1;
                        *next_arg - 1
                    });
                    heap.heap_push((Arg, id));
                }
            },
            cell => _ = heap.heap_push(cell),
        }
    }
    new_addr
}

#[cfg(test)]
#[path = "../../unit_tests/hypothesis/inline.rs"]
mod tests;

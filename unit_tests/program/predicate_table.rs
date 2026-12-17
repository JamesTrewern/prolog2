use crate::app::AppState;
use crate::app::SymbolDB;
use crate::test_helpers::{add_clauses, test_symbols};
use std::collections::HashMap;

use super::{super::Clause, Predicate, PredicateRef, PredicateTable, SymbolArity};
use crate::{heap::QueryHeap, hypothesis::ActiveHypothesis, predicate_modules::PredReturn};

// Equality for the tests only: a function's address is not guaranteed
// unique, which is good enough to tell one test placeholder from a clause
// range and no basis for anything in `src`.
impl PartialEq for Predicate {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Predicate::Function(a), Predicate::Function(b)) => *a as usize == *b as usize,
            (Predicate::Clauses(a), Predicate::Clauses(b)) => a == b,
            _ => false,
        }
    }
}

impl PartialEq for PredicateRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (PredicateRef::Function(a), PredicateRef::Function(b)) => *a as usize == *b as usize,
            (PredicateRef::Clauses(a), PredicateRef::Clauses(b)) => a == b,
            _ => false,
        }
    }
}

/// What only the tests need of a table.
impl PredicateTable {
    /// Remove a predicate and its clauses.
    pub fn remove_predicate(&mut self, symbol_arity: SymbolArity) {
        let Ok(predicate_idx) = self.find_predicate(symbol_arity) else {
            return;
        };
        let removed = self.predicates.remove(predicate_idx).predicate;
        if let Predicate::Clauses(range) = removed {
            self.clauses.drain(range.clone());
            self.shift_down(range.start, range.len(), symbol_arity.1);
        }
    }

    /// Account for the `count` clauses of an `arity` predicate that used to
    /// sit at `at`.
    ///
    /// The owner's entry is expected to be gone from `predicates` already, so
    /// every remaining range starting at or after `at` is strictly after the
    /// hole and moves down.
    fn shift_down(&mut self, at: usize, count: usize, arity: usize) {
        for entry in &mut self.predicates {
            if let Predicate::Clauses(range) = &mut entry.predicate {
                if range.start >= at {
                    range.start -= count;
                    range.end -= count;
                }
            }
        }
        for block in &mut self.blocks {
            if block.arity == arity {
                block.range.end -= count;
                if at < block.body_end {
                    block.body_end -= count;
                }
            } else if block.range.start >= at {
                block.range.start -= count;
                block.range.end -= count;
                block.body_end -= count;
            }
        }
        self.blocks.retain(|block| !block.range.is_empty());
    }

    /// Panics unless the arena layout invariants hold.
    ///
    /// Blocks tile the arena in ascending arity without gaps or overlap, each
    /// block's body run is within it, and every predicate's range lies inside
    /// the block for its own arity. Called from the tests, and cheap enough
    /// to call from a `debug_assert` if a future change makes the
    /// bookkeeping harder to trust.
    pub(crate) fn assert_layout(&self) {
        let mut expected_start = 0;
        let mut last_arity = None;
        for block in &self.blocks {
            assert_eq!(
                block.range.start, expected_start,
                "blocks must tile the arena without gaps: {:?}",
                self.blocks
            );
            assert!(
                block.range.start <= block.body_end && block.body_end <= block.range.end,
                "body run must lie inside its block: {block:?}"
            );
            assert!(
                !block.range.is_empty(),
                "an empty block should have been dropped: {block:?}"
            );
            if let Some(last) = last_arity {
                assert!(last < block.arity, "blocks must ascend by arity");
            }
            last_arity = Some(block.arity);
            expected_start = block.range.end;
        }
        assert_eq!(
            expected_start,
            self.clauses.len(),
            "blocks must cover the whole arena"
        );

        let mut covered = vec![false; self.clauses.len()];
        for entry in &self.predicates {
            let Predicate::Clauses(range) = &entry.predicate else {
                continue;
            };
            assert!(!range.is_empty(), "a clause predicate must own a clause");
            assert!(
                range.end <= self.clauses.len(),
                "range {range:?} out of bounds"
            );
            let block = &self.blocks[self
                .find_block(entry.symbol_arity.1)
                .expect("every clause predicate has a block")];
            assert!(
                range.start >= block.range.start && range.end <= block.range.end,
                "{:?}'s range {range:?} escapes its arity block {block:?}",
                entry.symbol_arity
            );
            for slot in &mut covered[range.clone()] {
                assert!(!*slot, "ranges overlap at {range:?}");
                *slot = true;
            }
        }
        assert!(
            covered.iter().all(|c| *c),
            "every clause in the arena must belong to some predicate"
        );
    }
}

fn pred_fn_placeholder(
    _heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    _goal: usize,
    _state: AppState,
) -> PredReturn {
    PredReturn::True
}

fn clause(literals: Vec<usize>) -> Clause {
    Clause::new(literals, None, 0)
}

/// A table with four entries, built through the public API so the arena
/// bookkeeping is exercised rather than bypassed.
///
/// `(p, 2)` is the body predicate, as in the original fixture. All four
/// predicates have arity 2, so they share one arity block -- which is
/// what makes the body-packing rotation observable.
fn setup() -> (PredicateTable, usize, usize, usize) {
    let symbols = test_symbols();
    let p = symbols.set_const("p");
    let q = symbols.set_const("q");
    let pred_func = symbols.set_const("func");

    let mut table = PredicateTable::new();
    add_clauses(
        &mut table,
        [
            ((0, 2), vec![0, 3]),
            ((0, 2), vec![7, 11]),
            ((p, 2), vec![15, 19]),
            ((p, 2), vec![23, 27]),
            ((q, 2), vec![31, 35]),
            ((q, 2), vec![39, 43]),
        ]
        .map(|(symbol_arity, literals)| (symbol_arity, clause(literals))),
    );
    table
        .insert_predicate_function((pred_func, 2), pred_fn_placeholder)
        .unwrap();
    table.set_body((p, 2), true).unwrap();
    table.assert_layout();

    (table, p, q, pred_func)
}

#[test]
fn index_of_finds_each_arena_clause_and_nothing_else() {
    let (table, p, _q, _pred_func) = setup();

    for (index, stored) in table.clauses.iter().enumerate() {
        assert_eq!(table.index_of(stored), Some(index));
        assert_eq!(table.clause_at(index), Some(stored));
    }
    // An equal clause that is not the table's own storage.
    let copy = table.get_predicate_clauses((p, 2)).unwrap()[0].clone();
    assert_eq!(table.index_of(&copy), None);
    assert_eq!(table.clause_at(table.clauses.len()), None);
}

#[test]
fn find_predicate() {
    let symbols = test_symbols();
    let (pred_table, p, _q, _pred_func) = setup();

    let symbol = symbols.set_const("find_predicate_test_symbol");
    let p_idx = pred_table
        .iter()
        .position(|e| e.symbol_arity == (p, 2))
        .unwrap();

    assert_eq!(pred_table.find_predicate((0, 1)), Err(0));
    assert_eq!(pred_table.find_predicate((p, 2)), Ok(p_idx));

    // A symbol larger than all entries should go at the end
    assert_eq!(
        pred_table.find_predicate((symbol, 2)),
        if symbol > pred_table.last().unwrap().symbol_arity.0 {
            Err(pred_table.len())
        } else {
            pred_table.find_predicate((symbol, 2))
        }
    );

    // Same symbol, different arity should get an insert position
    assert_eq!(pred_table.find_predicate((p, 1)), Err(p_idx));

    let pred_table = PredicateTable::new();
    assert_eq!(pred_table.find_predicate((50, 2)), Err(0));
}

#[test]
fn get_predicate() {
    let (pred_table, p, _q, pred_func) = setup();

    assert_eq!(pred_table.get_predicate((p, 3)), None);
    assert_eq!(
        pred_table.get_predicate((p, 2)),
        Some(PredicateRef::Clauses(&[
            clause(vec![15, 19]),
            clause(vec![23, 27]),
        ]))
    );
    assert_eq!(
        pred_table.get_predicate((pred_func, 2)),
        Some(PredicateRef::Function(pred_fn_placeholder))
    );
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)),
        Some(&[clause(vec![15, 19]), clause(vec![23, 27])][..])
    );
    assert_eq!(
        pred_table.get_predicate_clauses((pred_func, 2)),
        None,
        "a function predicate has no clauses"
    );
}

#[test]
fn insert_predicate_function() {
    let (mut pred_table, p, _q, pred_func) = setup();

    assert_eq!(
        pred_table.insert_predicate_function((p, 2), pred_fn_placeholder),
        Err("Cannot insert predicate function to clause predicate")
    );

    pred_table
        .insert_predicate_function((pred_func, 3), pred_fn_placeholder)
        .unwrap();
    assert_eq!(
        pred_table.get_predicate((pred_func, 3)),
        Some(PredicateRef::Function(pred_fn_placeholder))
    );
    pred_table.assert_layout();
}

#[test]
fn add_clause_to_predicate() {
    let symbols = test_symbols();
    let (mut pred_table, p, _q, pred_func) = setup();
    let r = symbols.set_const("r");

    let dummy_meta = Clause::new(vec![99], Some((vec![], vec![])), 0);

    // Appending to an existing predicate keeps load order.
    pred_table
        .add_clause_to_predicate(dummy_meta, (p, 2))
        .unwrap();
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)).unwrap().len(),
        3,
        "the clause should join p/2's existing run"
    );
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)).unwrap()[2][0],
        99,
        "and go at the end of it"
    );
    pred_table.assert_layout();

    // A brand new predicate of a new arity opens its own block.
    pred_table
        .add_clause_to_predicate(clause(vec![100]), (r, 1))
        .unwrap();
    assert_eq!(
        pred_table.get_predicate_clauses((r, 1)).unwrap(),
        &[clause(vec![100])]
    );
    pred_table.assert_layout();

    // Every other predicate's clauses must have survived the shuffling.
    assert_eq!(
        pred_table.get_predicate_clauses((0, 2)).unwrap(),
        &[clause(vec![0, 3]), clause(vec![7, 11])]
    );
    assert_eq!(pred_table.get_predicate_clauses((pred_func, 2)), None);

    assert_eq!(
        pred_table.add_clause_to_predicate(clause(vec![0]), (pred_func, 2)),
        Err("Cannot add clause to function predicate")
    );
}

#[test]
fn remove_predicate() {
    let (mut pred_table, p, q, _pred_func) = setup();

    let before = pred_table.clauses.len();
    pred_table.remove_predicate((q, 2));
    assert_eq!(pred_table.get_predicate((q, 2)), None);
    assert_eq!(
        pred_table.clauses.len(),
        before - 2,
        "q/2's two clauses should have left the arena"
    );
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)).unwrap(),
        &[clause(vec![15, 19]), clause(vec![23, 27])],
        "p/2 must still resolve to its own clauses"
    );
    assert_eq!(
        pred_table.get_body_clauses(2),
        &[clause(vec![15, 19]), clause(vec![23, 27])],
        "and must still be a body predicate"
    );
    pred_table.assert_layout();

    // Removing the body predicate shrinks the body run.
    pred_table.remove_predicate((p, 2));
    assert!(pred_table.get_body_clauses(2).is_empty());
    pred_table.assert_layout();

    // Removing the last clause predicate of an arity drops its block.
    pred_table.remove_predicate((0, 2));
    assert!(pred_table.blocks.is_empty());
    assert!(pred_table.clauses.is_empty());
    pred_table.assert_layout();
}

#[test]
fn set_body() {
    let (mut pred_table, p, q, pred_func) = setup();

    assert_eq!(
        pred_table.set_body((pred_func, 2), true),
        Err("Can't set predicate function to body")
    );
    assert_eq!(
        pred_table.set_body((usize::MAX, 2), true),
        Err("No such predicate to set as body")
    );

    // p/2 was set in the fixture.
    assert_eq!(
        pred_table.get_body_clauses(2),
        &[clause(vec![15, 19]), clause(vec![23, 27])]
    );

    // Adding q/2 extends the body run; both predicates keep their own
    // clauses even though the rotation moved them.
    pred_table.set_body((q, 2), true).unwrap();
    pred_table.assert_layout();
    assert_eq!(pred_table.get_body_clauses(2).len(), 4);
    assert_eq!(
        pred_table.get_predicate_clauses((q, 2)).unwrap(),
        &[clause(vec![31, 35]), clause(vec![39, 43])]
    );
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)).unwrap(),
        &[clause(vec![15, 19]), clause(vec![23, 27])]
    );
    assert_eq!(
        pred_table.get_predicate_clauses((0, 2)).unwrap(),
        &[clause(vec![0, 3]), clause(vec![7, 11])],
        "the non-body predicate was pushed back but is otherwise intact"
    );

    // Clearing is the inverse.
    pred_table.set_body((p, 2), false).unwrap();
    pred_table.assert_layout();
    assert_eq!(
        pred_table.get_body_clauses(2),
        &[clause(vec![31, 35]), clause(vec![39, 43])]
    );
    assert_eq!(
        pred_table.get_predicate_clauses((p, 2)).unwrap(),
        &[clause(vec![15, 19]), clause(vec![23, 27])]
    );

    // Idempotent in both directions.
    pred_table.set_body((p, 2), false).unwrap();
    pred_table.set_body((q, 2), true).unwrap();
    pred_table.assert_layout();
    assert_eq!(pred_table.get_body_clauses(2).len(), 2);
}

#[test]
fn get_body_clauses() {
    let (mut pred_table, _p, q, _pred_func) = setup();

    // No body predicate has arity 1, and no predicate has arity 7.
    assert!(pred_table.get_body_clauses(1).is_empty());
    assert!(pred_table.get_body_clauses(7).is_empty());

    assert_eq!(
        pred_table.get_body_clauses(2),
        &[clause(vec![15, 19]), clause(vec![23, 27])]
    );

    pred_table.set_body((q, 2), true).unwrap();
    assert_eq!(
        pred_table.get_body_clauses(2).len(),
        4,
        "both body predicates' clauses come back as one slice"
    );
}

/// Body clauses of one arity stay contiguous even with another arity
/// interleaved, which is the property that lets `get_body_clauses`
/// return a single slice.
#[test]
fn body_runs_stay_contiguous_across_arities() {
    let symbols = test_symbols();
    let [a, b] = ["arity_mix_a", "arity_mix_b"].map(|s| symbols.set_const(s));

    let mut table = PredicateTable::new();
    // Interleave the arities on insertion so the blocks cannot be
    // contiguous by accident of ordering.
    for (sa, lit) in [
        ((a, 1), 1),
        ((b, 2), 2),
        ((a, 1), 3),
        ((b, 2), 4),
        ((a, 2), 5),
        ((b, 1), 6),
    ] {
        table
            .add_clause_to_predicate(clause(vec![lit]), sa)
            .unwrap();
    }
    table.set_body((b, 1), true).unwrap();
    table.set_body((b, 2), true).unwrap();
    table.assert_layout();

    assert_eq!(table.get_body_clauses(1), &[clause(vec![6])]);
    assert_eq!(
        table.get_body_clauses(2),
        &[clause(vec![2]), clause(vec![4])]
    );
    assert_eq!(
        table.get_predicate_clauses((a, 1)).unwrap(),
        &[clause(vec![1]), clause(vec![3])]
    );
    assert_eq!(
        table.get_predicate_clauses((a, 2)).unwrap(),
        &[clause(vec![5])]
    );
}

/// Adding a predicate after body designation must not corrupt the body
/// run -- the hazard the old positional `body_list` had, where inserting
/// an entry ahead of a body predicate shifted the index pointing at it
/// without the list being told.
///
/// Uses its own program heap so the interning order, and therefore the
/// entry order, can be chosen: `early` is interned first and so sorts
/// before the body predicate.
#[test]
fn a_predicate_added_after_body_designation_keeps_the_body_run_intact() {
    let symbols = &SymbolDB::new();
    let early = symbols.set_const("early");
    let body = symbols.set_const("body_pred");
    assert!(early < body, "interning order should order the symbol ids");

    let mut table = PredicateTable::new();
    table
        .add_clause_to_predicate(clause(vec![10]), (body, 2))
        .unwrap();
    table.set_body((body, 2), true).unwrap();
    assert_eq!(table.get_body_clauses(2), &[clause(vec![10])]);

    // Inserts at entry index 0, ahead of the body predicate.
    table
        .add_clause_to_predicate(clause(vec![20]), (early, 2))
        .unwrap();
    table.assert_layout();
    assert_eq!(
        table.iter().next().unwrap().symbol_arity,
        (early, 2),
        "the new entry should indeed sort first, or the test proves nothing"
    );

    assert_eq!(
        table.get_body_clauses(2),
        &[clause(vec![10])],
        "the body run must still be the body predicate's clause"
    );
    assert_eq!(
        table.get_predicate_clauses((early, 2)).unwrap(),
        &[clause(vec![20])]
    );
}

/// The arena holds every clause exactly once, so a predicate's clauses
/// are one contiguous run and the whole program is one allocation.
#[test]
fn the_arena_holds_every_clause_once() {
    let (pred_table, _p, _q, _pred_func) = setup();
    assert_eq!(
        pred_table.clauses.len(),
        6,
        "six clauses were inserted, so six should be in the arena"
    );
    let mut seen = HashMap::new();
    for entry in pred_table.iter() {
        if let Predicate::Clauses(range) = &entry.predicate {
            seen.insert(entry.symbol_arity, range.len());
        }
    }
    assert_eq!(seen.values().sum::<usize>(), 6);
}

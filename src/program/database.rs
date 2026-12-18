//! [`Program`]: The database of program clauses, and predicate entires
//! relating a symbol and arity to slice of clauses within the database
//!
//! The parser adds clauses with [`Program::add_clause_to_predicate`] and the
//! app marks body predicates with [`Program::set_body`].
//! `resolution::step::call` looks a goal's predicate up with
//! [`Program::predicate`], and takes [`Program::body_clauses`] and
//! [`Program::variable_clauses`] for a goal whose predicate is a variable. A
//! `MetaSub` names its meta clause by arena index ([`Program::clause_at`]).

use std::ops::{Deref, Range};

use crate::predicate_modules::PredicateFunction;

use super::Clause;

/// A `(symbol_id, arity)` pair identifying a predicate.
pub(crate) type SymbolArity = (usize, usize);

/// A predicate is either a built-in function or a run of clauses in the
/// table's arena.
///
/// The clause variant holds a range of [`Program::clauses`], the one vector
/// every clause of the program lives in. Callers outside the table get
/// [`PredicateRef`], which carries the resolved slice.
#[derive(Debug, Clone)]
pub(crate) enum Predicate {
    /// A Rust predicate function.
    Function(PredicateFunction),
    /// Where this predicate's clauses sit in the arena. Never empty.
    Clauses(Range<usize>),
}

/// A predicate as handed to a caller: the function, or the clauses themselves.
///
/// `Predicate` stores a range into the arena, which is useful only to the
/// table. This is the resolved form, so a caller reads
/// `PredicateRef::Clauses(clauses)` and gets a slice it can iterate.
#[derive(Debug, Clone, Copy)]
pub enum PredicateRef<'a> {
    /// A Rust predicate function.
    Function(PredicateFunction),
    /// This predicate's clauses, in source order.
    Clauses(&'a [Clause]),
}

/// Internal entry in the predicate table.
#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub struct PredicateEntry {
    symbol_arity: SymbolArity,
    predicate: Predicate,
}

/// One arity's run of the arena.
///
/// The arena is partitioned into blocks, one per arity present in the
/// program, ordered by ascending arity and tiling it without gaps -- so
/// `blocks[i].range.end == blocks[i + 1].range.start`.
///
/// Within a block, the clauses of *body* predicates are packed at the front,
/// in `range.start..body_end`, which [`Program::body_clauses`] returns as
/// one slice.
///
/// [`Program::predicates`] is sorted by `(symbol, arity)`, so the ranges
/// its entries hold are not in entry order.
#[derive(PartialEq, Eq, Debug, Clone)]
struct ArityBlock {
    arity: usize,
    /// The whole block.
    range: Range<usize>,
    /// End of the body-predicate run at the front of the block.
    /// `range.start <= body_end <= range.end`.
    body_end: usize,
}

/// The program's predicate table.
///
/// Maps `(symbol, arity)` pairs to predicates (clause runs or built-in
/// functions). Clauses live in one arena; see `Predicate` and
/// `ArityBlock`.
///
/// A predicate is a body predicate exactly when its clause range lies
/// inside the body run at the front of its arity block.
#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub struct Program {
    predicates: Vec<PredicateEntry>,
    /// Every clause in the program, laid out as described on `ArityBlock`.
    clauses: Vec<Clause>,
    /// One per arity present, ascending.
    blocks: Vec<ArityBlock>,
}

impl Default for Program {
    fn default() -> Self {
        Self::new()
    }
}

impl Program {
    pub fn new() -> Self {
        Program {
            predicates: vec![],
            clauses: vec![],
            blocks: vec![],
        }
    }

    /// The entry index for `symbol_arity`, or `Err` with the index at which
    /// one should be inserted to keep `predicates` sorted.
    fn find_predicate(&self, symbol_arity: SymbolArity) -> Result<usize, usize> {
        self.predicates
            .binary_search_by_key(&symbol_arity, |entry| entry.symbol_arity)
    }

    // ── arena bookkeeping ───────────────────────────────────────────────

    /// Index of `arity`'s block, or where one would be inserted.
    fn find_block(&self, arity: usize) -> Result<usize, usize> {
        self.blocks.binary_search_by_key(&arity, |b| b.arity)
    }

    /// `arity`'s block, creating an empty one if the arity is new.
    ///
    /// A new block is opened at the start of the next arity's block, which
    /// keeps the blocks tiling the arena without gaps.
    fn block_for(&mut self, arity: usize) -> usize {
        match self.find_block(arity) {
            Ok(i) => i,
            Err(i) => {
                let start = match self.blocks.get(i) {
                    Some(next) => next.range.start,
                    None => self.clauses.len(),
                };
                self.blocks.insert(
                    i,
                    ArityBlock {
                        arity,
                        range: start..start,
                        body_end: start,
                    },
                );
                i
            }
        }
    }

    /// Account for `count` clauses inserted at `at`, owned by `owner`.
    ///
    /// The owner's range grows by `count`; every range starting at or after
    /// `at` moves up. `at` may be both the end of `owner` and the start of
    /// the next predicate, which is why the owner is named.
    ///
    /// The owner's entry must already be in `predicates`, with an empty
    /// `at..at` range if this is its first clause.
    fn shift_up(&mut self, at: usize, count: usize, owner: SymbolArity) {
        for entry in &mut self.predicates {
            if let Predicate::Clauses(range) = &mut entry.predicate {
                if entry.symbol_arity == owner {
                    range.end += count;
                } else if range.start >= at {
                    range.start += count;
                    range.end += count;
                }
            }
        }
        for block in &mut self.blocks {
            if block.arity == owner.1 {
                block.range.end += count;
                // Only a clause landing *inside* the body run extends it.
                if at < block.body_end {
                    block.body_end += count;
                }
            } else if block.range.start >= at {
                block.range.start += count;
                block.range.end += count;
                block.body_end += count;
            }
        }
    }

    /// Set the clause range of the entry at `idx`, which must be a clause
    /// predicate.
    fn set_range(&mut self, idx: usize, range: Range<usize>) {
        self.predicates[idx].predicate = Predicate::Clauses(range);
    }

    /// The clause range of a predicate, if it has clauses.
    fn clause_range(&self, symbol_arity: SymbolArity) -> Option<Range<usize>> {
        match &self[self.find_predicate(symbol_arity).ok()?].predicate {
            Predicate::Clauses(range) => Some(range.clone()),
            Predicate::Function(_) => None,
        }
    }

    // ── insertion ───────────────────────────────────────────────────────

    //Inserts a new predicate function to the table
    pub fn insert_predicate_function(
        &mut self,
        symbol_arity: SymbolArity,
        predicate_fn: PredicateFunction,
    ) -> Result<(), &'static str> {
        match self.find_predicate(symbol_arity) {
            Ok(_) => Err("Cannot insert predicate function to clause predicate"),
            Err(insert_idx) => {
                self.predicates.insert(
                    insert_idx,
                    PredicateEntry {
                        symbol_arity,
                        predicate: Predicate::Function(predicate_fn),
                    },
                );
                Ok(())
            }
        }
    }

    /// Adds a clause to an existing entry, or creates a new entry holding it.
    ///
    /// The clause goes at the end of the predicate's run, so clauses keep the
    /// order they were loaded in. A new predicate's run opens at the end of
    /// its arity block, outside the body run; see [`Self::set_body`].
    pub fn add_clause_to_predicate(
        &mut self,
        clause: Clause,
        symbol_arity: SymbolArity,
    ) -> Result<(), &'static str> {
        let at = match self.find_predicate(symbol_arity) {
            Ok(idx) => match &self[idx].predicate {
                Predicate::Function(_) => return Err("Cannot add clause to function predicate"),
                Predicate::Clauses(range) => range.end,
            },
            Err(insert_idx) => {
                let block = self.block_for(symbol_arity.1);
                let at = self.blocks[block].range.end;
                self.predicates.insert(
                    insert_idx,
                    PredicateEntry {
                        symbol_arity,
                        predicate: Predicate::Clauses(at..at),
                    },
                );
                at
            }
        };

        self.clauses.insert(at, clause);
        self.shift_up(at, 1, symbol_arity);

        Ok(())
    }

    // ── lookup ──────────────────────────────────────────────────────────

    /// Where `clause` sits in the clause arena, or `None` if it is not one
    /// of this table's clauses. Good until the table is next changed.
    pub fn index_of(&self, clause: &Clause) -> Option<usize> {
        let offset =
            (clause as *const Clause as usize).checked_sub(self.clauses.as_ptr() as usize)?;
        let size = std::mem::size_of::<Clause>();
        (offset % size == 0 && offset / size < self.clauses.len()).then_some(offset / size)
    }

    /// The clause at an arena position from [`Self::index_of`].
    pub fn clause_at(&self, idx: usize) -> Option<&Clause> {
        self.clauses.get(idx)
    }

    //Get predicate by SymbolArity key
    pub fn predicate(&self, symbol_arity: SymbolArity) -> Option<PredicateRef<'_>> {
        Some(
            match &self[self.find_predicate(symbol_arity).ok()?].predicate {
                Predicate::Function(f) => PredicateRef::Function(*f),
                Predicate::Clauses(range) => PredicateRef::Clauses(&self.clauses[range.clone()]),
            },
        )
    }

    /// The clauses of a predicate, or `None` if it is unknown or a function.
    pub fn predicate_clauses(&self, symbol_arity: SymbolArity) -> Option<&[Clause]> {
        let range = self.clause_range(symbol_arity)?;
        Some(&self.clauses[range])
    }

    /// The meta clauses for `arity` -- those stored under the variable
    /// predicate symbol `0`.
    pub fn variable_clauses(&self, arity: usize) -> Option<&[Clause]> {
        self.predicate_clauses((0, arity))
    }

    /// Every body-predicate clause of this arity, as one slice.
    ///
    /// They are packed at the front of the arity's block; see `ArityBlock`.
    /// Empty when no body predicate has this arity.
    pub fn body_clauses(&self, arity: usize) -> &[Clause] {
        match self.find_block(arity) {
            Ok(i) => {
                let block = &self.blocks[i];
                &self.clauses[block.range.start..block.body_end]
            }
            Err(_) => &[],
        }
    }

    // ── removal and body designation ────────────────────────────────────

    /// Add or remove a predicate from the body-predicate set.
    ///
    /// Moves the predicate's clauses within its arity block: to the front of
    /// the non-body part when set, and to the end of the body part when
    /// cleared. No other block is changed.
    ///
    /// # Errors
    ///
    /// If the predicate has no clauses, or is a predicate function.
    pub fn set_body(&mut self, symbol_arity: SymbolArity, value: bool) -> Result<(), &'static str> {
        let Ok(idx) = self.find_predicate(symbol_arity) else {
            return Err("No such predicate to set as body");
        };
        let range = match &self[idx].predicate {
            Predicate::Function(_) => return Err("Can't set predicate function to body"),
            Predicate::Clauses(range) => range.clone(),
        };
        let block_idx = self
            .find_block(symbol_arity.1)
            .expect("a clause predicate always has a block for its arity");
        let body_end = self.blocks[block_idx].body_end;
        let len = range.len();

        if value {
            if range.end <= body_end {
                return Ok(()); // already a body predicate
            }
            // Move [range.start, range.end) down to body_end.
            self.clauses[body_end..range.end].rotate_right(len);
            for entry in &mut self.predicates {
                if let Predicate::Clauses(other) = &mut entry.predicate {
                    if other.start >= body_end && other.end <= range.start {
                        other.start += len;
                        other.end += len;
                    }
                }
            }
            self.set_range(idx, body_end..body_end + len);
            self.blocks[block_idx].body_end += len;
        } else {
            if range.end > body_end {
                return Ok(()); // already not a body predicate
            }
            // Move [range.start, range.end) up to the end of the body run.
            self.clauses[range.start..body_end].rotate_left(len);
            for entry in &mut self.predicates {
                if let Predicate::Clauses(other) = &mut entry.predicate {
                    if other.start >= range.end && other.end <= body_end {
                        other.start -= len;
                        other.end -= len;
                    }
                }
            }
            self.set_range(idx, body_end - len..body_end);
            self.blocks[block_idx].body_end -= len;
        }
        Ok(())
    }
}

/// Read-only access to the entries: `len`, `iter` and indexing. Entries
/// are added only through the methods that keep the arena ranges right.
impl Deref for Program {
    type Target = Vec<PredicateEntry>;

    fn deref(&self) -> &Self::Target {
        &self.predicates
    }
}

#[cfg(test)]
#[path = "../../unit_tests/program/program.rs"]
mod tests;

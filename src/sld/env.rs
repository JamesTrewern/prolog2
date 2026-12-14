//! Goal environment for the SLD resolution proof search.
//!
//! Each [`Env`] represents a single goal on the proof stack. The [`Strategy`]
//! enum separates clause-based resolution from predicate function evaluation,
//! keeping the two execution paths explicit at the type level.
use crate::app::{AppState, SymbolDB};
use crate::bindings::{BoundVars, Substitution};
use crate::term_utils::*;
use crate::{
    heap::{Heap, HeapPoint, QueryHeap},
    hypothesis::Hypothesis,
    predicate_modules::{FnChoice, PredReturn, PredicateFunction},
    program::PredicateTable,
    resolution::{
        call, expand, expand_hypothesis, try_clause, try_hypothesis, Call, Choices, Learned,
    },
};

/// How a goal is resolved: either by unifying with clauses or by calling a
/// predicate function.
#[derive(Debug)]
pub(crate) enum Strategy<'a> {
    /// Resolution via clause unification (standard SLD + meta-interpretive learning).
    Clause {
        choices: Choices<'a>,
        /// Whether a hypothesis clause was added on the last successful try.
        new_clause: bool,
        /// Var id of the predicate variable that this env registered as an
        /// invented predicate on the last successful try, if any. Held so that
        /// [`Env::undo_try`] removes exactly the entry this env added rather
        /// than relying on the hypothesis' invented set unwinding in step with
        /// the env stack.
        invent_pred: Option<usize>,
    },
    /// Resolution via a predicate function, with optional backtrackable
    /// alternatives produced by [`PredReturn::Choices`].
    PredFn {
        function: PredicateFunction,
        /// Alternative results to try on backtracking. Each entry is a
        /// `(substitution, sub_goals)` pair, popped one at a time.
        alternatives: Vec<(FnChoice, Vec<usize>)>,
        /// Whether the predicate function has been called yet.
        called: bool,
    },
    Conjunction {
        goals: Vec<usize>,
        expanded: bool,
    },
    Unset,
}

/// A goal environment in the proof search.
///
/// Shared fields live directly on the struct; the divergent clause-vs-pred_fn
/// state lives inside [`Strategy`].
#[derive(Debug)]
pub(super) struct Env<'a> {
    pub(super) goal: usize,
    /// The variables this env's successful try bound, undone when it is
    /// retried or backtracked past.
    ///
    /// Inline rather than `Box<[usize]>`: 84% of successful unifications
    /// bind nothing and 99% bind at most one, so boxing cost an allocation
    /// per accepted clause to hold almost always nothing.
    pub(super) bound_vars: BoundVars,
    pub(super) children: usize,
    pub(super) depth: usize,
    pub(crate) got_choices: bool,
    pub(super) heap_point: HeapPoint,
    pub(super) strategy: Strategy<'a>,
}

impl<'a> Env<'a> {
    pub(super) fn new(goal: usize, depth: usize, heap_point: HeapPoint) -> Env<'a> {
        Env {
            goal,
            bound_vars: BoundVars::new(),
            children: 0,
            depth,
            got_choices: false,
            heap_point,
            // Default to an empty clause strategy; overwritten by get_choices.
            strategy: Strategy::Unset,
        }
    }

    // ── accessors for strategy-specific fields ──────────────────────────

    /// Whether the last successful clause try added a hypothesis clause.
    pub(super) fn new_clause(&self) -> bool {
        matches!(
            &self.strategy,
            Strategy::Clause {
                new_clause: true,
                ..
            }
        )
    }

    /// The predicate variable invented by the last successful clause try, if any.
    pub(super) fn invent_pred(&self) -> Option<usize> {
        match &self.strategy {
            Strategy::Clause { invent_pred, .. } => *invent_pred,
            _ => None,
        }
    }

    // ── choice gathering ────────────────────────────────────────────────

    /// Call the goal and hold what it resolves against. `protect` is
    /// `ResolutionConfig::protect_h_preds`.
    pub(super) fn get_choices<H: Hypothesis>(
        &mut self,
        heap: &mut QueryHeap,
        hypothesis: &mut H,
        predicate_table: &'a PredicateTable,
        protect: bool,
    ) {
        self.got_choices = true;
        self.heap_point = heap.heap_point();
        self.strategy = match call(heap, self.goal, hypothesis, predicate_table, protect) {
            Call::Conjunction(goals) => Strategy::Conjunction {
                goals,
                expanded: false,
            },
            Call::Function(function) => Strategy::PredFn {
                function,
                alternatives: Vec::new(),
                called: false,
            },
            Call::Clauses(choices) => Strategy::Clause {
                choices,
                new_clause: false,
                invent_pred: None,
            },
        };
    }

    // ── undo / backtrack ────────────────────────────────────────────────

    pub(super) fn undo_try<H: Hypothesis>(
        &mut self,
        hypothesis: &mut H,
        heap: &mut QueryHeap,
        symbols: &SymbolDB,
        debug: bool,
    ) -> usize {
        if debug {
            eprintln!(
                "[UNDO_TRY] goal={} addr={}",
                heap.term_string(self.goal, symbols),
                self.goal
            );
        }
        if let Strategy::Clause {
            new_clause,
            invent_pred,
            ..
        } = &mut self.strategy
        {
            if *new_clause {
                hypothesis.pop_clause();
                if debug {
                    eprintln!(
                        "[UNDO_CLAUSE|{}] {} clauses left",
                        self.depth,
                        hypothesis.len()
                    );
                }
                *new_clause = false;
                if let Some(var_id) = invent_pred.take() {
                    hypothesis.remove_invented_pred(var_id);
                }
            }
        }
        heap.unbind(&self.bound_vars);
        heap.truncate(self.heap_point);
        self.children
    }

    // ── reset on backtrack-from ─────────────────────────────────────────

    /// Reset this env when backtracking past it, so it gets fresh choices on
    /// a future visit via a different proof path.
    pub(super) fn reset(&mut self, heap: &mut QueryHeap) {
        heap.truncate(self.heap_point);
        self.got_choices = false;
        match &mut self.strategy {
            Strategy::Clause { choices, .. } => *choices = Choices::default(),
            Strategy::PredFn {
                called,
                alternatives,
                ..
            } => {
                *called = false;
                alternatives.clear();
            }
            Strategy::Conjunction { expanded, .. } => *expanded = false,
            Strategy::Unset => (),
        }
    }

    // ── try choices (dispatch) ──────────────────────────────────────────

    pub(super) fn try_choices<H: Hypothesis>(
        &mut self,
        heap: &mut QueryHeap,
        hypothesis: &mut H,
        state: AppState<'a>,
    ) -> Option<Vec<Env<'a>>> {
        let AppState {
            predicate_table,
            symbols,
            config,
        } = state;
        if self.depth > config.max_depth {
            if config.debug {
                eprintln!(
                    "[FAIL_ON_DEPTH|{}] goal={}",
                    self.depth,
                    heap.term_string(self.goal, symbols),
                );
            }
            return None;
        }

        match &self.strategy {
            Strategy::PredFn { .. } => self.try_pred_fn(heap, hypothesis, state),
            Strategy::Clause { .. } => self.try_clause(
                heap,
                hypothesis,
                predicate_table,
                symbols,
                H::LEARNS && hypothesis.len() < config.max_clause,
                config.debug,
            ),
            Strategy::Conjunction { .. } => self.try_conj(heap),
            Strategy::Unset => unreachable!("Shouldn't be able to try choices before getting them"),
        }
    }

    // ── predicate function resolution ─────────────────────────────────────

    fn try_pred_fn<H: Hypothesis>(
        &mut self,
        heap: &mut QueryHeap,
        hypothesis: &mut H,
        state: AppState,
    ) -> Option<Vec<Env<'a>>> {
        let AppState {
            symbols, config, ..
        } = state;
        let Strategy::PredFn {
            function,
            alternatives,
            called,
        } = &mut self.strategy
        else {
            unreachable!()
        };

        // First call: invoke the predicate function.
        if !*called {
            *called = true;
            match function(heap, hypothesis.learned(), self.goal, state) {
                PredReturn::True => return Some(Vec::new()),
                PredReturn::False => {
                    if config.debug {
                        println!("[FAILED] {}", heap.term_string(self.goal, symbols))
                    }
                    return None;
                }
                PredReturn::Success(bound_vars, goals) => {
                    self.bound_vars = bound_vars;
                    if goals.is_empty() {
                        return Some(Vec::new());
                    }
                    self.children = goals.len();
                    return Some(
                        goals
                            .into_iter()
                            .map(|g| Env::new(g, self.depth + 1, heap.heap_point()))
                            .collect(),
                    );
                }
                PredReturn::Choices(alts) => {
                    *alternatives = alts;
                    // The predicate may have built terms for its alternatives
                    // to bind to, and those have to outlive the undo:
                    self.heap_point = heap.heap_point();
                }
            }
        }

        // Pop the next alternative (either from initial Choices or on backtrack).
        let Strategy::PredFn { alternatives, .. } = &mut self.strategy else {
            unreachable!()
        };
        let (sub, goals) = alternatives.pop()?;
        let mut bound_vars = BoundVars::with_capacity(sub.len());
        for (var_id, binding) in sub {
            bound_vars.push(var_id);
            heap.bind(var_id, binding);
        }
        // Recorded so `undo_try` unbinds them before the next alternative is
        // tried; without this the second attempt would bind an already-bound
        // variable.
        self.bound_vars = bound_vars;
        if goals.is_empty() {
            Some(Vec::new())
        } else {
            self.children = goals.len();
            Some(
                goals
                    .into_iter()
                    .map(|g| Env::new(g, self.depth + 1, heap.heap_point()))
                    .collect(),
            )
        }
    }

    // ── clause-based resolution ─────────────────────────────────────────

    fn try_clause<H: Hypothesis>(
        &mut self,
        heap: &mut QueryHeap,
        hypothesis: &mut H,
        predicate_table: &'a PredicateTable,
        symbols: &SymbolDB,
        allow_new_clause: bool,
        debug: bool,
    ) -> Option<Vec<Env<'a>>> {
        let mut choices_tried = 0;

        // We need mutable access to strategy fields while also reading self.goal
        // and self.depth, so we destructure carefully inside the loop.
        loop {
            let Strategy::Clause {
                choices,
                new_clause: _,
                invent_pred: _,
            } = &mut self.strategy
            else {
                unreachable!()
            };

            let Some(clause) = choices.next() else {
                break;
            };

            if debug {
                eprintln!("[CALL] {}", clause.to_string(heap, symbols));
            }

            choices_tried += 1;

            if clause.meta() && !allow_new_clause {
                continue;
            }

            let Some(mut substitution) = try_clause(heap, self.goal, clause, hypothesis) else {
                continue;
            };

            if debug {
                let Strategy::Clause { choices, .. } = &self.strategy else {
                    unreachable!()
                };
                eprintln!(
                    "[MATCH|{}] {} / {}, choices_remaining={}",
                    self.depth,
                    heap.term_string(self.goal, symbols),
                    clause.to_string(heap, symbols),
                    choices.remaining()
                );
            }

            let (new_goals, learned) =
                expand(heap, self.goal, clause, &mut substitution, predicate_table);

            if let Some(Learned {
                meta_sub,
                constrained,
                invented,
            }) = learned
            {
                // If the invented predicate is already recorded, this
                // clause extends it and there is nothing for undo to remove.
                if let Some(var_id) = invented {
                    if hypothesis.add_invented_pred(heap, var_id) {
                        if let Strategy::Clause { invent_pred, .. } = &mut self.strategy {
                            *invent_pred = Some(var_id);
                        }
                        if debug {
                            eprintln!(
                                "[INVENT_PRED|{}] var={} goal={}",
                                self.depth,
                                var_id,
                                heap.term_string(self.goal, symbols)
                            );
                        }
                    }
                }

                if let Strategy::Clause { new_clause, .. } = &mut self.strategy {
                    *new_clause = true;
                }
                hypothesis.push_clause(meta_sub, constrained);
                if debug {
                    eprintln!(
                        "[ADD_CLAUSE|{}] {}\n[HYPOTHESIS]:\n{}",
                        self.depth,
                        heap.term_string(self.goal, symbols),
                        hypothesis.to_string(heap, predicate_table, symbols)
                    );
                }
            }

            return Some(self.commit(heap, substitution, new_goals, debug));
        }

        // Every program clause is spent; the hypothesis is tried last.
        if let Some(children) =
            self.try_hypothesis(heap, hypothesis, predicate_table, symbols, debug)
        {
            return Some(children);
        }

        if debug {
            eprintln!(
                "[NO_MATCH|{}] goal={} tried {} choices",
                self.depth,
                heap.term_string(self.goal, symbols),
                choices_tried,
            );
        }
        None
    }

    /// Try the hypothesis clauses this goal has left.
    ///
    /// A clause is resolved through its template -- the meta clause it
    /// instantiates, unified with the goal after its meta
    /// variables' registers are loaded with the recorded bindings, which is
    /// the same as unifying the clause those bindings stand for.
    ///
    /// The template's constraints are not applied and no clause is added:
    /// both happened when the clause was learned.
    fn try_hypothesis<H: Hypothesis>(
        &mut self,
        heap: &mut QueryHeap,
        hypothesis: &H,
        predicate_table: &'a PredicateTable,
        symbols: &SymbolDB,
        debug: bool,
    ) -> Option<Vec<Env<'a>>> {
        loop {
            let Strategy::Clause { choices, .. } = &mut self.strategy else {
                unreachable!()
            };
            let index = choices.next_hypothesis()?;
            let protect = choices.protects_hypothesis();
            debug_assert!(
                index < hypothesis.len(),
                "the hypothesis shrank below this goal's cursor: index {index} of {}. \
                 Resuming a goal is supposed to restore the hypothesis to the length \
                 it had when the goal gathered its choices.",
                hypothesis.len()
            );

            if debug {
                let template = hypothesis.template(index, predicate_table);
                eprintln!("[CALL|H{index}] {}", template.to_string(heap, symbols));
            }

            let Some((template, mut substitution)) =
                try_hypothesis(heap, self.goal, index, hypothesis, predicate_table, protect)
            else {
                continue;
            };

            if debug {
                eprintln!(
                    "[MATCH|H{index}|{}] {} / {}",
                    self.depth,
                    heap.term_string(self.goal, symbols),
                    template.to_string(heap, symbols),
                );
            }

            let new_goals = expand_hypothesis(heap, template, &mut substitution);
            return Some(self.commit(heap, substitution, new_goals, debug));
        }
    }

    /// Keep a successful try's bindings and open a child for each new goal.
    fn commit(
        &mut self,
        heap: &QueryHeap,
        substitution: Substitution,
        new_goals: Vec<usize>,
        debug: bool,
    ) -> Vec<Env<'a>> {
        self.bound_vars = substitution.bound_vars;
        self.children = new_goals.len();
        if debug {
            eprintln!("Bound vars: {:?}", self.bound_vars);
        }
        new_goals
            .into_iter()
            .map(|goal| Env::new(goal, self.depth + 1, heap.heap_point()))
            .collect()
    }

    fn try_conj(&mut self, heap: &QueryHeap) -> Option<Vec<Env<'a>>> {
        let Strategy::Conjunction { goals, expanded } = &mut self.strategy else {
            unreachable!()
        };
        if *expanded {
            None
        } else {
            *expanded = true;
            self.children = goals.len();
            Some(
                goals
                    .iter()
                    .map(|goal| Env::new(*goal, self.depth + 1, heap.heap_point()))
                    .collect(),
            )
        }
    }
}

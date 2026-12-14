//! One resolution step, as the parts a search puts together: [`call`] a goal
//! to find what it resolves against, try a clause with [`try_clause`] or
//! [`try_hypothesis`], then [`expand`] the goal into the clause's body.
//!
//! Nothing here changes the hypothesis or knows how a search backtracks.

use super::{
    build::{build, re_build_bound_arg_terms},
    choices::Choices,
    constraints::check_constraints,
    unification::{unify, unify_from},
};
use crate::term_utils::*;
use crate::{
    bindings::{ArgRegs, Substitution, VarBind::VarId, VarReg},
    heap::{Heap, QueryHeap, Tag},
    hypothesis::{Hypothesis, MetaSub},
    predicate_modules::PredicateFunction,
    program::{BitFlag64, Clause, MetaData, PredicateRef, PredicateTable},
};

/// What a goal resolves against.
#[derive(Debug)]
pub(crate) enum Call<'a> {
    /// A tuple goal: every element has to be proved. The elements are taken
    /// as they lie on the heap, so a nested tuple is a conjunction of its
    /// own when it is called. An empty tuple is true.
    Conjunction(Vec<usize>),
    /// A predicate written in Rust.
    Function(PredicateFunction),
    Clauses(Choices<'a>),
}

/// The clause a successful try of a meta clause adds to the hypothesis.
#[derive(Debug)]
pub(crate) struct Learned {
    pub(crate) meta_sub: MetaSub,
    /// Which bindings of `meta_sub` may not take the same value.
    pub(crate) constrained: BitFlag64,
    /// The predicate variable heading the clause, when the try invents it.
    pub(crate) invented: Option<usize>,
}

/// Find what `goal` resolves against.
///
/// `protect` is `ResolutionConfig::protect_h_preds`, which keeps invented
/// predicates apart from the program in both directions:
///
/// * a goal on an invented predicate is not offered body clauses, so it is
///   never bound to a background predicate;
/// * a goal on a predicate the program defines is not offered hypothesis
///   clauses headed by an invented predicate.
///
/// A goal on an unknown symbol, normally the target, always sees the whole
/// hypothesis: reusing learned clauses across examples is the point of
/// resolving it.
#[inline]
pub(crate) fn call<'a>(
    heap: &impl Heap,
    goal: usize,
    hypothesis: &impl Hypothesis,
    predicate_table: &'a PredicateTable,
    protect: bool,
) -> Call<'a> {
    match heap[goal].0 {
        Tag::Tup => return Call::Conjunction(heap.str_args(goal)),
        Tag::Comp | Tag::Con => (),
        // A number, string, list, set or unbound variable is not callable,
        // so the goal has nothing to resolve against and fails.
        _ => return Call::Clauses(Choices::default()),
    }
    let len = hypothesis.len();
    match heap.symbol_arity(goal) {
        // A variable predicate.
        (0, arity) => {
            let invented = protect
                && heap
                    .pred_var(goal)
                    .is_some_and(|var_id| hypothesis.is_invented_pred(heap, var_id));
            // The hypothesis is offered whole: the goal may be the invented
            // predicate, and its own clauses are the ones it needs.
            let choices =
                Choices::with_hypothesis(len).var_pred(predicate_table.get_variable_clauses(arity));
            Call::Clauses(if invented {
                choices
            } else {
                choices.body_preds(predicate_table.get_body_clauses(arity))
            })
        }
        (symbol, arity) => match predicate_table.get_predicate((symbol, arity)) {
            Some(PredicateRef::Function(function)) => Call::Function(function),
            Some(PredicateRef::Clauses(clauses)) => {
                let choices = if protect {
                    Choices::with_protected_hypothesis(len)
                } else {
                    Choices::with_hypothesis(len)
                };
                Call::Clauses(choices.known_pred(clauses))
            }
            // Capture of an invented predicate by the target is left to the
            // constraints of the clause that introduced them.
            None => Call::Clauses(
                Choices::with_hypothesis(len).var_pred(predicate_table.get_variable_clauses(arity)),
            ),
        },
    }
}

/// Unify `goal` with the head of a program clause, then check the
/// constraints of the clause itself, if it is a meta clause, and of the
/// hypothesis. On failure the heap is left as it was.
#[inline]
pub(crate) fn try_clause(
    heap: &mut QueryHeap,
    goal: usize,
    clause: &Clause,
    hypothesis: &impl Hypothesis,
) -> Option<Substitution> {
    let substitution = unify(heap, clause.head(), goal, clause.max_arg)?;
    let head_holds = clause
        .meta_data
        .as_ref()
        .is_none_or(|meta_data| check_head_constraints(heap, &substitution.arg_regs, meta_data));
    if head_holds {
        constraints_hold(heap, hypothesis, &substitution).then_some(substitution)
    } else {
        heap.unbind(&substitution.bound_vars);
        None
    }
}

/// As [`try_clause`], for clause `index` of the hypothesis. Also returns
/// the meta clause it instantiates, to [`expand_hypothesis`] with.
///
/// The clause is tried through that meta clause, with the registers of its
/// meta variables loaded as they were recorded. With `protect`, a clause
/// headed by an invented predicate is not tried.
#[inline]
pub(crate) fn try_hypothesis<'t>(
    heap: &mut QueryHeap,
    goal: usize,
    index: usize,
    hypothesis: &'t impl Hypothesis,
    predicate_table: &'t PredicateTable,
    protect: bool,
) -> Option<(&'t Clause, Substitution)> {
    let template = hypothesis.template(index, predicate_table);
    let threshold = template
        .meta_threshold()
        .expect("a hypothesis clause instantiates a meta clause");
    let mut substitution = Substitution::new(template.max_arg);
    // A variable in a register may have been bound since it was recorded,
    // so readers of these registers dereference.
    hypothesis.load_sub(
        index,
        &mut substitution.arg_regs[threshold..template.max_arg],
    );

    let head = template.head();
    if protect && head_is_invented(heap, hypothesis, &substitution, head) {
        return None;
    }
    let substitution = unify_from(heap, substitution, head, goal)?;
    constraints_hold(heap, hypothesis, &substitution).then_some((template, substitution))
}

/// Build the goals that replace `goal` after [`try_clause`] succeeded with
/// `clause`. A meta clause also gives the clause to add to the hypothesis.
#[inline]
pub(crate) fn expand(
    heap: &mut QueryHeap,
    goal: usize,
    clause: &Clause,
    substitution: &mut Substitution,
    predicate_table: &PredicateTable,
) -> (Vec<usize>, Option<Learned>) {
    let goals = body_goals(heap, clause, substitution);
    let learned = clause
        .meta()
        .then(|| learned(heap, goal, clause, substitution, predicate_table));
    (goals, learned)
}

/// Build the goals that replace a goal after [`try_hypothesis`] succeeded
/// with `template`. Nothing is learned: that happened when the clause was.
#[inline]
pub(crate) fn expand_hypothesis(
    heap: &mut QueryHeap,
    template: &Clause,
    substitution: &mut Substitution,
) -> Vec<usize> {
    body_goals(heap, template, substitution)
}

/// Whether the constraints of a meta clause hold among the meta variables
/// of its head, once the head is unified.
///
/// Meta variables are numbered in order of first appearance, so those of
/// the head come first and are the only ones bound yet. Those only in the
/// body are checked with the hypothesis, once the clause is in it.
fn check_head_constraints(heap: &QueryHeap, arg_regs: &ArgRegs, meta_data: &MetaData) -> bool {
    let meta_regs = &arg_regs[meta_data.meta_var_threshold..];
    let in_head = meta_regs
        .iter()
        .rposition(VarReg::bound)
        .map_or(0, |last| last + 1);
    check_constraints(heap, &meta_regs[..in_head], meta_data.constrained_meta_vars)
}

/// Whether the hypothesis' constraints hold under a unification; if not,
/// its bindings are undone.
fn constraints_hold(
    heap: &mut QueryHeap,
    hypothesis: &impl Hypothesis,
    substitution: &Substitution,
) -> bool {
    let hold = hypothesis.constraints_hold(heap);
    if !hold {
        heap.unbind(&substitution.bound_vars);
    }
    hold
}

/// A goal for each body literal of a unified clause.
fn body_goals(
    heap: &mut QueryHeap,
    clause: &Clause,
    substitution: &mut Substitution,
) -> Vec<usize> {
    re_build_bound_arg_terms(heap, substitution);
    clause
        .body()
        .iter()
        .map(|&literal| build(heap, substitution, None, literal))
        .collect()
}

/// The hypothesis clause made by resolving `goal` with the meta clause
/// `clause`, once its body is built.
fn learned(
    heap: &QueryHeap,
    goal: usize,
    clause: &Clause,
    substitution: &Substitution,
    predicate_table: &PredicateTable,
) -> Learned {
    let meta_data = clause
        .meta_data
        .as_ref()
        .expect("only a meta clause adds to the hypothesis");
    let threshold = meta_data.meta_var_threshold;
    // Unifying the head and building the body bind every meta variable.
    debug_assert!(
        substitution.arg_regs[threshold..clause.max_arg]
            .iter()
            .all(VarReg::bound),
        "a meta variable of the matched clause was left unbound"
    );
    let clause_idx = predicate_table
        .index_of(clause)
        .expect("a meta clause being instantiated is in the predicate table");

    // A variable head resolving a variable goal has unified the two
    // predicate variables, so the goal's now heads the new clause. It is
    // left unbound and named as an invented predicate.
    let invented = (heap.symbol_arity(clause.head()).0 == 0 && heap.symbol_arity(goal).0 == 0)
        .then(|| heap.pred_var(goal))
        .flatten();

    Learned {
        meta_sub: MetaSub::from_arg_regs(
            &substitution.arg_regs,
            clause_idx,
            threshold,
            clause.max_arg,
        ),
        constrained: meta_data.constrained_meta_vars,
        invented,
    }
}

/// Whether the clause a loaded meta clause stands for is headed by an
/// invented predicate: its head functor is a meta variable whose register
/// holds a variable that is still unbound and names one.
///
/// `head` is the template's head and `substitution` holds the hypothesis
/// clause's bindings as recorded, so the register is dereferenced here.
fn head_is_invented(
    heap: &QueryHeap,
    hypothesis: &impl Hypothesis,
    substitution: &Substitution,
    head: usize,
) -> bool {
    if heap[head].0 != Tag::Comp {
        return false;
    }
    match heap[head + 1] {
        (Tag::Arg, arg_id) => matches!(
            substitution.get_arg(arg_id),
            Some(VarId(var_id)) if matches!(
                heap.var_deref(var_id),
                VarId(rep) if hypothesis.is_invented_pred(heap, rep)
            )
        ),
        _ => false,
    }
}

#[cfg(test)]
#[path = "../../unit_tests/resolution/step.rs"]
mod tests;

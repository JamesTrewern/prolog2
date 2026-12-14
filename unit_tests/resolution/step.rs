use super::head_is_invented;
use crate::bindings::{
    Substitution,
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::test_helpers::test_symbols;
use crate::{
    heap::{
        test_prog, Heap, QueryHeap,
        Tag::{Arg, Comp, Con},
    },
    hypothesis::ActiveHypothesis,
};

/// A template head `P(X)` with `P` at arg 1, and two query variables.
fn template_head(heap: &mut QueryHeap) -> usize {
    heap.cells = vec![(Comp, 2), (Arg, 1), (Arg, 0)];
    heap.var_regs = vec![VarReg::UNBOUND, VarReg::UNBOUND];
    0
}

#[test]
fn a_head_bound_to_an_invented_predicate_variable_is_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(0));
    assert!(head_is_invented(&heap, &hypothesis, &substitution, head));

    // Another variable, not invented.
    substitution.set_arg(1, VarId(1));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_head_register_recorded_before_its_variable_was_bound_is_dereferenced() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);
    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(1));

    // Variable 1 now stands for the invented predicate.
    heap.var_regs[1] = VarId(0).into();
    assert!(head_is_invented(&heap, &hypothesis, &substitution, head));

    // Bound to a constant since, the predicate is no longer invented.
    let p = test_symbols().set_const("step_tests_p");
    let p_addr = heap.heap_push((Con, p));
    heap.var_regs[0] = Addr(p_addr).into();
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_head_bound_to_a_constant_is_not_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let head = template_head(&mut heap);
    let p = test_symbols().set_const("step_tests_p");
    let p_addr = heap.heap_push((Con, p));
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, Addr(p_addr));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, head));
}

#[test]
fn a_constant_headed_template_is_not_invented() {
    let mut heap = QueryHeap::new(test_prog(), None);
    let p = test_symbols().set_const("step_tests_p");
    heap.cells = vec![(Comp, 2), (Con, p), (Arg, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let mut hypothesis = ActiveHypothesis::default();
    hypothesis.add_invented_pred(&heap, 0);

    let mut substitution = Substitution::new(2);
    substitution.set_arg(1, VarId(0));
    assert!(!head_is_invented(&heap, &hypothesis, &substitution, 0));
}

/// A small program for the step functions: facts, a rule, a predicate
/// function (`==/2`, from the standard modules), one meta clause, and
/// `q/1` and `r/1` as body predicates. `t` is left undefined.
mod fixture {
    pub(super) use crate::{
        app::App,
        heap::{Heap, QueryHeap, Tag},
        hypothesis::ActiveHypothesis,
        parser::{build_clause, tokenise, TokenStream},
        program::Clause,
        resolution::step::{
            call, expand, expand_hypothesis, try_clause, try_hypothesis, Call, Learned,
        },
        term_utils::*,
    };

    pub(super) const META: &str = "P(X):-Q(X).";

    pub(super) fn app() -> App {
        App::default()
            .load_code(
                "q(a). q(b). r(c). s(a,a). same(X,X). \
                 g(X):- q(X), r(X). \
                 P(X):- Q(X), {P,Q}.",
            )
            .expect("test program should load")
            .add_body_predicates(["q/1", "r/1"])
            .expect("body predicates should load")
    }

    /// Build `query` onto the query heap, one goal per literal.
    pub(super) fn goals(app: &App, heap: &mut QueryHeap, query: &str) -> Vec<usize> {
        let literals = TokenStream::new(tokenise(query).expect("query should tokenise"))
            .parse_goals()
            .expect("query should parse");
        build_clause(literals, None, heap, true, &app.symbols).to_vec()
    }

    pub(super) fn goal(app: &App, heap: &mut QueryHeap, query: &str) -> usize {
        goals(app, heap, query)[0]
    }

    /// The id of the query variable in the cell at `addr`.
    pub(super) fn var_at(heap: &QueryHeap, addr: usize) -> usize {
        match heap[addr] {
            (Tag::Var, var_id) => var_id,
            cell => panic!("expected a variable at {addr}, found {cell:?}"),
        }
    }

    /// The program clauses of `name/arity`.
    pub(super) fn clauses<'a>(app: &'a App, name: &str, arity: usize) -> &'a [Clause] {
        app.predicate_table
            .get_predicate_clauses((app.symbols.set_const(name), arity))
            .expect("predicate should be in the test program")
    }

    /// The one meta clause of the test program.
    pub(super) fn meta_clause(app: &App) -> &Clause {
        &app.predicate_table
            .get_variable_clauses(1)
            .expect("the test program has a meta clause")[0]
    }

    /// Resolve `goal` with the meta clause and add what is learned to
    /// `hypothesis`, as a search would. Returns the new goals.
    pub(super) fn learn(
        app: &App,
        heap: &mut QueryHeap,
        hypothesis: &mut ActiveHypothesis,
        goal: usize,
    ) -> Vec<usize> {
        let meta = meta_clause(app);
        let mut substitution =
            try_clause(heap, goal, meta, &*hypothesis).expect("the meta clause should match");
        let (new_goals, learned) =
            expand(heap, goal, meta, &mut substitution, &app.predicate_table);
        let Learned {
            meta_sub,
            constrained,
            invented,
        } = learned.expect("a meta clause learns a clause");
        if let Some(var_id) = invented {
            hypothesis.add_invented_pred(heap, var_id);
        }
        hypothesis.push_clause(meta_sub, constrained);
        new_goals
    }
}

/// One case per row of the gathering table in the Choices design note.
mod call_tests {
    use super::fixture::*;

    /// What a goal was offered: its program clauses as sorted text, how
    /// much of the hypothesis, and whether that is protected.
    fn offered(app: &App, heap: &QueryHeap, call: Call) -> (Vec<String>, usize, bool) {
        let Call::Clauses(mut choices) = call else {
            panic!("expected clause choices, got {call:?}");
        };
        let protected = choices.protects_hypothesis();
        let mut program = Vec::new();
        while let Some(clause) = choices.next() {
            program.push(clause.to_string(heap, &app.symbols));
        }
        program.sort();
        let mut hypothesis = 0;
        while choices.next_hypothesis().is_some() {
            hypothesis += 1;
        }
        (program, hypothesis, protected)
    }

    fn strings(clauses: &[&str]) -> Vec<String> {
        clauses.iter().map(|clause| clause.to_string()).collect()
    }

    #[test]
    fn a_tuple_goal_is_a_conjunction_of_its_elements() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "(q(a),r(c)).");

        let call = call(
            &heap,
            goal,
            &ActiveHypothesis::default(),
            &app.predicate_table,
            true,
        );
        let Call::Conjunction(elements) = call else {
            panic!("expected a conjunction, got {call:?}");
        };
        let elements: Vec<String> = elements
            .iter()
            .map(|&element| heap.term_string(element, &app.symbols))
            .collect();
        assert_eq!(elements, strings(&["q(a)", "r(c)"]));
    }

    #[test]
    fn a_predicate_function_goal_is_a_function() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "a == a.");

        let call = call(
            &heap,
            goal,
            &ActiveHypothesis::default(),
            &app.predicate_table,
            true,
        );
        assert!(matches!(call, Call::Function(_)), "got {call:?}");
    }

    #[test]
    fn a_known_constant_gets_its_own_clauses_and_the_hypothesis() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let target = goal(&app, &mut heap, "t(a).");
        learn(&app, &mut heap, &mut hypothesis, target);
        let goal = goal(&app, &mut heap, "q(a).");

        for protect in [true, false] {
            let call = call(&heap, goal, &hypothesis, &app.predicate_table, protect);
            assert_eq!(
                offered(&app, &heap, call),
                (strings(&["q(a).", "q(b)."]), 1, protect),
                "no meta or body clauses; the hypothesis is protected only when asked"
            );
        }
    }

    #[test]
    fn an_unknown_constant_gets_meta_clauses_and_the_whole_hypothesis() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let target = goal(&app, &mut heap, "t(a).");
        learn(&app, &mut heap, &mut hypothesis, target);
        let goal = goal(&app, &mut heap, "t(b).");

        let call = call(&heap, goal, &hypothesis, &app.predicate_table, true);
        assert_eq!(
            offered(&app, &heap, call),
            (strings(&[META]), 1, false),
            "never protected: the target reuses what was learned"
        );
    }

    #[test]
    fn a_variable_gets_body_and_meta_clauses_and_the_whole_hypothesis() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "P(a).");

        let call = call(
            &heap,
            goal,
            &ActiveHypothesis::default(),
            &app.predicate_table,
            true,
        );
        assert_eq!(
            offered(&app, &heap, call),
            (strings(&[META, "q(a).", "q(b).", "r(c)."]), 0, false)
        );
    }

    #[test]
    fn an_invented_predicate_is_not_offered_body_clauses_when_protected() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let goal = goal(&app, &mut heap, "P(a).");
        // Learning from a variable goal invents its predicate.
        learn(&app, &mut heap, &mut hypothesis, goal);

        let protected = call(&heap, goal, &hypothesis, &app.predicate_table, true);
        assert_eq!(
            offered(&app, &heap, protected),
            (strings(&[META]), 1, false),
            "the hypothesis is still offered whole"
        );

        let unprotected = call(&heap, goal, &hypothesis, &app.predicate_table, false);
        assert_eq!(
            offered(&app, &heap, unprotected),
            (strings(&[META, "q(a).", "q(b).", "r(c)."]), 1, false)
        );
    }
}

mod try_tests {
    use super::fixture::*;
    use crate::bindings::VarBind::VarId;

    #[test]
    fn a_matching_clause_gives_the_variables_it_bound() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "r(X).");
        let var_id = var_at(&heap, goal + 2);

        let substitution = try_clause(
            &mut heap,
            goal,
            &clauses(&app, "r", 1)[0],
            &ActiveHypothesis::default(),
        )
        .expect("r(X) unifies with r(c)");

        assert_eq!(&substitution.bound_vars[..], &[var_id]);
        assert_eq!(heap.term_string(goal, &app.symbols), "r(c)");
    }

    #[test]
    fn a_failed_unification_leaves_the_heap_as_it_was() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        // X is bound to `a` before the second argument fails.
        let goal = goal(&app, &mut heap, "s(X,b).");
        let var_id = var_at(&heap, goal + 2);

        let result = try_clause(
            &mut heap,
            goal,
            &clauses(&app, "s", 2)[0],
            &ActiveHypothesis::default(),
        );

        assert!(result.is_none());
        assert_eq!(heap.var_deref(var_id), VarId(var_id), "X is unbound again");
    }

    /// `t(X):-Q(X)` is in the hypothesis with `Q` open. Binding `Q` to `t`
    /// breaks `{P,Q}`, whichever clause does the binding.
    #[test]
    fn a_unification_that_breaks_a_hypothesis_constraint_is_undone() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let target = goal(&app, &mut heap, "t(a).");
        let body_goal = learn(&app, &mut heap, &mut hypothesis, target)[0];
        let q_var = heap.pred_var(body_goal).expect("the body goal is Q(a)");

        // same(Q, t), sharing the body goal's predicate variable.
        let goal = goal(&app, &mut heap, "same(Y,t).");
        let y_var = var_at(&heap, goal + 2);
        heap.bind(y_var, VarId(q_var));
        let same = &clauses(&app, "same", 2)[0];

        assert!(try_clause(&mut heap, goal, same, &hypothesis).is_none());
        assert_eq!(heap.var_deref(q_var), VarId(q_var), "Q is unbound again");

        assert!(
            try_clause(&mut heap, goal, same, &ActiveHypothesis::default()).is_some(),
            "without the hypothesis nothing forbids it"
        );
    }

    #[test]
    fn a_hypothesis_clause_is_tried_through_its_meta_clause() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let target = goal(&app, &mut heap, "t(a).");
        let body_goal = learn(&app, &mut heap, &mut hypothesis, target)[0];
        // Make the learned clause t(X):-q(X).
        let q_fact = &clauses(&app, "q", 1)[0];
        try_clause(&mut heap, body_goal, q_fact, &hypothesis).expect("Q(a) unifies with q(a)");

        let goal = goal(&app, &mut heap, "t(b).");
        let (template, mut substitution) =
            try_hypothesis(&mut heap, goal, 0, &hypothesis, &app.predicate_table, true)
                .expect("t(b) unifies with the head of t(X):-q(X)");
        assert!(std::ptr::eq(template, meta_clause(&app)));

        let new_goals = expand_hypothesis(&mut heap, template, &mut substitution);
        let new_goals: Vec<String> = new_goals
            .iter()
            .map(|&new_goal| heap.term_string(new_goal, &app.symbols))
            .collect();
        assert_eq!(new_goals, ["q(b)"]);
    }

    #[test]
    fn a_hypothesis_clause_that_does_not_match_fails() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let target = goal(&app, &mut heap, "t(a).");
        learn(&app, &mut heap, &mut hypothesis, target);

        let goal = goal(&app, &mut heap, "s(a,a).");
        assert!(
            try_hypothesis(&mut heap, goal, 0, &hypothesis, &app.predicate_table, true).is_none()
        );
    }

    #[test]
    fn a_clause_headed_by_an_invented_predicate_is_skipped_when_protected() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut hypothesis = ActiveHypothesis::default();
        let invented = goal(&app, &mut heap, "P(a).");
        learn(&app, &mut heap, &mut hypothesis, invented);

        let goal = goal(&app, &mut heap, "q(a).");
        assert!(
            try_hypothesis(&mut heap, goal, 0, &hypothesis, &app.predicate_table, true).is_none()
        );
        assert!(
            try_hypothesis(&mut heap, goal, 0, &hypothesis, &app.predicate_table, false).is_some(),
            "unprotected, q(a) binds the invented predicate to q"
        );
    }
}

mod expand_tests {
    use super::fixture::*;

    fn strings(app: &App, heap: &QueryHeap, goals: &[usize]) -> Vec<String> {
        goals
            .iter()
            .map(|&goal| heap.term_string(goal, &app.symbols))
            .collect()
    }

    #[test]
    fn a_program_clause_gives_its_body_and_learns_nothing() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "g(a).");
        let rule = &clauses(&app, "g", 1)[0];
        let hypothesis = ActiveHypothesis::default();

        let mut substitution =
            try_clause(&mut heap, goal, rule, &hypothesis).expect("g(a) unifies with g(X)");
        let (new_goals, learned) = expand(
            &mut heap,
            goal,
            rule,
            &mut substitution,
            &app.predicate_table,
        );

        assert_eq!(strings(&app, &heap, &new_goals), ["q(a)", "r(a)"]);
        assert!(learned.is_none());
    }

    #[test]
    fn a_fact_gives_no_goals() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "q(a).");
        let fact = clauses(&app, "q", 1)
            .iter()
            .find(|fact| fact.to_string(&heap, &app.symbols) == "q(a).")
            .expect("q(a) is in the test program");
        let hypothesis = ActiveHypothesis::default();

        let mut substitution =
            try_clause(&mut heap, goal, fact, &hypothesis).expect("q(a) unifies with q(a)");
        let (new_goals, learned) = expand(
            &mut heap,
            goal,
            fact,
            &mut substitution,
            &app.predicate_table,
        );

        assert!(new_goals.is_empty());
        assert!(learned.is_none());
    }

    #[test]
    fn a_meta_clause_gives_its_body_and_the_clause_learned() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "t(a).");
        let meta = meta_clause(&app);
        let hypothesis = ActiveHypothesis::default();

        let mut substitution =
            try_clause(&mut heap, goal, meta, &hypothesis).expect("t(a) unifies with P(X)");
        let (new_goals, learned) = expand(
            &mut heap,
            goal,
            meta,
            &mut substitution,
            &app.predicate_table,
        );
        let learned = learned.expect("a meta clause learns a clause");

        assert_eq!(new_goals.len(), 1);
        let q_var = heap
            .pred_var(new_goals[0])
            .expect("the body goal has a variable predicate");
        assert_eq!(heap.term_string(new_goals[0] + 2, &app.symbols), "a");

        assert_eq!(
            app.predicate_table.index_of(meta),
            Some(learned.meta_sub.clause_idx)
        );
        assert_eq!(
            Some(learned.constrained),
            meta.constrained_meta_vars(),
            "the meta clause's own flags"
        );
        // P and Q, in whichever order the clause numbers them.
        let mut bindings: Vec<String> = learned
            .meta_sub
            .bindings
            .iter()
            .map(|reg| format!("{:?}", reg.get_bind()))
            .collect();
        bindings.sort();
        assert_eq!(bindings.len(), 2);
        assert!(
            bindings.contains(&format!(
                "{:?}",
                Some(crate::bindings::VarBind::VarId(q_var))
            )),
            "Q is the fresh variable of the body goal, got {bindings:?}"
        );
        assert_eq!(learned.invented, None, "t is a constant");
    }

    #[test]
    fn a_meta_clause_resolving_a_variable_goal_invents_its_predicate() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "P(a).");
        let p_var = heap.pred_var(goal).expect("P is a variable");
        let meta = meta_clause(&app);
        let hypothesis = ActiveHypothesis::default();

        let mut substitution =
            try_clause(&mut heap, goal, meta, &hypothesis).expect("P(a) unifies with P(X)");
        let (_, learned) = expand(
            &mut heap,
            goal,
            meta,
            &mut substitution,
            &app.predicate_table,
        );

        assert_eq!(learned.expect("a meta clause learns").invented, Some(p_var));
    }
}

/// A meta clause is checked against its own constraints when its head is
/// matched, over the meta variables the head binds.
mod head_constraint_tests {
    use super::fixture::*;

    /// `{P,A,B}`: no two of `P`, `A` and `B` may be equal.
    fn try_meta_fact(query: &str) -> bool {
        let app = App::default()
            .load_code("P(A,B), {P,A,B}.")
            .expect("test program should load");
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, query);
        let meta_fact = &app
            .predicate_table
            .get_variable_clauses(2)
            .expect("the test program has a meta fact")[0];
        try_clause(&mut heap, goal, meta_fact, &ActiveHypothesis::default()).is_some()
    }

    #[test]
    fn head_match_breaks_meta_clause_constraints() {
        assert!(!try_meta_fact("p(a,a)."), "A and B may not be equal");
        assert!(!try_meta_fact("p(p,b)."), "P and A may not be equal");
    }

    #[test]
    fn head_match_keeps_meta_clause_constraints() {
        assert!(try_meta_fact("p(a,b)."));
    }

    /// `X` and `Y` are bound to the same variable, which is as equal as
    /// two constants.
    #[test]
    fn head_match_sharing_a_variable_breaks_meta_clause_constraints() {
        assert!(!try_meta_fact("p(X,X)."));
    }

    /// `Q` is only in the body of `P(X):- Q(X), {P,Q}`, so it is unbound
    /// when the head is checked and is left to the hypothesis' check.
    #[test]
    fn a_body_only_meta_variable_is_not_checked_at_the_head() {
        let app = app();
        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let goal = goal(&app, &mut heap, "t(a).");
        let hypothesis = ActiveHypothesis::default();
        assert!(try_clause(&mut heap, goal, meta_clause(&app), &hypothesis).is_some());
    }
}

use crate::app::App;

fn app_with(code: &str) -> App {
    App::default()
        .load_code(code)
        .expect("test program should load")
        .auto(true)
}

/// A tuple goal is a conjunction. This used to reach a `todo!()` in
/// `Env::get_tup_goals` and panic, and tuples are ordinary parser output,
/// so any query containing one brought the engine down.
#[test]
fn tuple_goal_proves_each_element() {
    let app = app_with("a. b.");

    assert_eq!(
        app.query_session("(a,b).")
            .expect("query should parse")
            .count(),
        1,
        "both elements hold, so the conjunction has one solution"
    );
    assert_eq!(
        app.query_session("(a,c).")
            .expect("query should parse")
            .count(),
        0,
        "c is not provable, so the conjunction fails"
    );
}

/// Nested tuples are left on the heap rather than flattened, so the inner
/// one becomes a conjunction of its own when the search reaches it.
#[test]
fn nested_tuple_goal_proves_each_element() {
    let app = app_with("a. b. c.");

    assert_eq!(
        app.query_session("(a,(b,c)).")
            .expect("query should parse")
            .count(),
        1
    );
    assert_eq!(
        app.query_session("(a,(b,d)).")
            .expect("query should parse")
            .count(),
        0
    );
}

/// A tuple goal binds variables like any other conjunction, and the
/// bindings have to agree across the elements.
#[test]
fn tuple_goal_shares_bindings_between_elements() {
    let app = app_with("p(1). p(2). q(2). q(3).");

    let solutions: Vec<String> = app
        .query_session("(p(X),q(X)).")
        .expect("query should parse")
        .map(|solution| format!("{:?}", solution))
        .collect();

    assert_eq!(
        solutions.len(),
        1,
        "only X=2 satisfies both sides, got {solutions:?}"
    );
    assert!(
        solutions[0].contains('2'),
        "expected X=2, got {solutions:?}"
    );
}

mod learning_switch_tests {
    use super::super::Proof;
    use crate::{app::App, heap::QueryHeap, hypothesis::ActiveHypothesis, parser::_build_clause};

    /// A goal that is only provable by learning: `t(a)` has no clause, but
    /// the meta rule `P(X):-Q(X)` can invent one over the fact `q(a)`.
    fn app() -> App {
        App::default()
            .load_code("q(a). P(X):- Q(X), {P,Q}.")
            .expect("test program should load")
            .add_body_predicates(["q/1"])
            .expect("body predicate should load")
    }

    #[test]
    fn a_learning_proof_invents_a_clause_and_a_non_learning_one_does_not() {
        let mut app = app();
        let goal = _build_clause(&mut app.prog_heap, "t(a).", &app.symbols)[0];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut learning = Proof::new(&heap, &[goal]);
        assert!(
            learning.prove(
                &mut heap,
                &app.predicate_table,
                &app.symbols,
                app.resolution
            ),
            "t(a) should be provable by inventing t(X):-q(X)"
        );
        assert_eq!(
            learning.hypothesis.len(),
            1,
            "the proof should have added exactly the one clause it needed"
        );

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        // Borrowed, so read only.
        let empty = ActiveHypothesis::default();
        let mut testing = Proof::with_hypothesis(&heap, &[goal], &empty);
        assert!(
            !testing.prove(
                &mut heap,
                &app.predicate_table,
                &app.symbols,
                app.resolution
            ),
            "with learning off there is no clause for t/1, so the goal must fail -- \
             this is what the six test-proof call sites rely on"
        );
        assert!(testing.hypothesis.is_empty());
    }

    /// The switch is on the proof, not the config: `max_clause` still has
    /// room, and it is only `learning` that makes the difference above.
    #[test]
    fn max_clause_is_not_what_disables_learning() {
        let app = app();
        assert!(
            app.resolution.max_clause > 0,
            "the fixture must leave room to learn, or the test above proves nothing"
        );
    }
}

/// A hypothesis clause is resolved from its `MetaSub` against the meta
/// clause it instantiates, not from the clause that was built for it.
mod hypothesis_resolution_tests {
    use super::super::Proof;
    use crate::{
        app::App,
        heap::QueryHeap,
        hypothesis::{OwnedPackedH, PackedH, PackedMetaSubGroups},
        parser::_build_clause,
    };

    /// `t/1` has no clauses, so a goal on it is provable only by learning
    /// one from `P(X):-Q(X)` or by a clause already in the hypothesis.
    fn app(max_clause: usize) -> App {
        let mut app = App::default()
            .load_code("q(a). q(b). r(c). P(X):- Q(X), {P,Q}.")
            .expect("test program should load")
            .add_body_predicates(["q/1", "r/1"])
            .expect("body predicates should load");
        app.resolution.max_clause = max_clause;
        app
    }

    fn goal(app: &mut App, src: &str) -> usize {
        _build_clause(&mut app.prog_heap, src, &app.symbols)[0]
    }

    #[test]
    fn a_learned_clause_resolves_a_later_goal() {
        // One clause allowed, so `t(b)` cannot learn its own and has to be
        // proved by the `t(X):-q(X)` learned for `t(a)`.
        let mut app = app(1);
        let goals = [goal(&mut app, "t(a)."), goal(&mut app, "t(b).")];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut proof = Proof::new(&heap, &goals);

        assert!(proof.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));
        assert_eq!(proof.hypothesis.len(), 1);
    }

    #[test]
    fn a_learned_clause_does_not_resolve_a_goal_it_does_not_cover() {
        // `t(c)` needs `t(X):-r(X)`, a second clause; `t(X):-q(X)` must not
        // match it.
        let mut app = app(1);
        let goals = [goal(&mut app, "t(a)."), goal(&mut app, "t(c).")];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut proof = Proof::new(&heap, &goals);

        assert!(!proof.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));
    }

    #[test]
    fn backtracking_past_a_hypothesis_match_tries_the_next_clause() {
        // Two clauses allowed. The proof first learns `t(X):-q(X)`, which
        // matches the head of `t(c)` but fails in its body, so the search
        // must go on to learn `t(X):-r(X)`.
        let mut app = app(2);
        let goals = [goal(&mut app, "t(a)."), goal(&mut app, "t(c).")];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut proof = Proof::new(&heap, &goals);

        assert!(proof.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));
        assert_eq!(proof.hypothesis.len(), 2);
    }

    #[test]
    fn a_borrowed_hypothesis_resolves_goals_without_learning() {
        let mut app = app(1);
        let learn = goal(&mut app, "t(a).");
        let cases = [
            (goal(&mut app, "t(b)."), true),
            (goal(&mut app, "t(c)."), false),
            (goal(&mut app, "u(a)."), false),
        ];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut learning = Proof::new(&heap, &[learn]);
        assert!(learning.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));
        let hypothesis = learning.hypothesis.clone();

        for (goal, expected) in cases {
            let mut proof = Proof::with_hypothesis(&heap, &[goal], &hypothesis);
            assert_eq!(
                proof.prove(
                    &mut heap,
                    &app.predicate_table,
                    &app.symbols,
                    app.resolution
                ),
                expected
            );
            assert_eq!(
                proof.hypothesis.len(),
                1,
                "a borrowed hypothesis is not added to"
            );
            proof.undo_all(&mut heap);
        }
    }

    #[test]
    fn printing_a_hypothesis_builds_its_clause_and_restores_the_heap() {
        let mut app = app(1);
        let learn = goal(&mut app, "t(a).");

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut proof = Proof::new(&heap, &[learn]);
        assert!(proof.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));

        let before = (heap.cells.clone(), heap.var_regs.clone());
        let printed = proof
            .hypothesis
            .to_string(&mut heap, &app.predicate_table, &app.symbols);
        assert_eq!(before, (heap.cells.clone(), heap.var_regs.clone()));

        assert_eq!(printed.lines().count(), 1);
        assert!(
            printed.starts_with("t(") && printed.contains("q("),
            "{printed}"
        );
    }

    #[test]
    fn test_meta_subs_resolve_as_the_hypothesis_they_were_packed_from() {
        let mut app = app(1);
        let learn = goal(&mut app, "t(a).");
        let cases = [
            (goal(&mut app, "t(b)."), true),
            (goal(&mut app, "t(c)."), false),
            (goal(&mut app, "u(a)."), false),
        ];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut learning = Proof::new(&heap, &[learn]);
        assert!(learning.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));

        let mut packed = PackedMetaSubGroups::default();
        packed.push(learning.hypothesis.meta_subs.iter());
        let group = packed.get(0);
        let meta_subs: OwnedPackedH<'_> = group.iter().collect();
        assert_eq!(meta_subs.len(), 1);

        for (goal, expected) in cases {
            let mut proof = Proof::with_hypothesis(&heap, &[goal], meta_subs.as_slice());
            assert_eq!(
                proof.prove(
                    &mut heap,
                    &app.predicate_table,
                    &app.symbols,
                    app.resolution
                ),
                expected
            );
            proof.undo_all(&mut heap);
        }

        // Without them the goal has nothing to resolve against.
        let none: &PackedH<'_> = &[];
        let mut bare = Proof::with_hypothesis(&heap, &[cases[0].0], none);
        assert!(!bare.prove(
            &mut heap,
            &app.predicate_table,
            &app.symbols,
            app.resolution
        ));
    }
}

/// A proof that leaves a meta constant unbound is not a solution.
mod unbound_meta_constant_tests {
    use super::super::Proof;
    use crate::{app::App, heap::QueryHeap, parser::_build_clause};

    /// `eq(Z,A)` holds with `Z` and `A` left as one unbound variable.
    const UNBOUND: &str = "P(X):- eq(Z,A), r(X), {P,A}.";
    /// `s(X,A)` binds `A` to `k`.
    const BOUND: &str = "P(X):- s(X,A), r(X), {P,A}.";

    fn prove(meta_rules: &[&str]) -> Option<String> {
        let code = format!("eq(X,X). r(a). s(a,k). {}", meta_rules.join(" "));
        let mut app = App::default()
            .load_code(&code)
            .expect("test program should load");
        app.resolution.max_clause = 1;
        let goal = _build_clause(&mut app.prog_heap, "t(a).", &app.symbols)[0];

        let mut heap = QueryHeap::new(&app.prog_heap, None);
        let mut proof = Proof::new(&heap, &[goal]);
        proof
            .prove(
                &mut heap,
                &app.predicate_table,
                &app.symbols,
                app.resolution,
            )
            .then(|| {
                proof
                    .hypothesis
                    .to_string(&mut heap, &app.predicate_table, &app.symbols)
            })
    }

    #[test]
    fn a_proof_leaving_one_unbound_is_rejected() {
        assert_eq!(prove(&[UNBOUND]), None);
    }

    #[test]
    fn a_proof_binding_it_is_kept() {
        let hypothesis = prove(&[BOUND]).expect("the constant is bound");
        assert!(
            hypothesis.contains("s(") && hypothesis.contains('k'),
            "{hypothesis}"
        );
    }

    /// Rejection backtracks into the same search, so a later proof is found.
    #[test]
    fn the_search_goes_on_after_a_rejection() {
        let hypothesis = prove(&[BOUND, UNBOUND]).expect("the second meta rule gives a proof");
        assert!(hypothesis.contains("s("), "{hypothesis}");
    }
}

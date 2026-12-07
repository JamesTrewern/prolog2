//! Helpers shared by the tests of `hypothesis_combination`.

/// A small program with sub hypotheses of one meta rule.
pub(super) mod fixture {
    use crate::{
        heap::{Heap, ProgramHeap, Tag::Con, VarReg},
        hypothesis::{MetaSub, PackedMetaSubGroups},
        hypothesis_combination::{predicate_unification::PredDefTable, SearchCtx},
        learners::compile_examples,
        parser::_build_clause,
        program::PredicateTable,
        ParallelConfig, ResolutionConfig,
    };

    /// `max_clause` is left at the default: the proofs these tests drive do
    /// not learn, so the hypothesis size limit never comes into it.
    fn config() -> ResolutionConfig {
        ResolutionConfig {
            max_depth: 10,
            debug: false,
            protect_h_preds: false,
            ..ResolutionConfig::default()
        }
    }

    /// A program of background facts and the meta rule `P(X):-Q(X)`, plus
    /// sub hypotheses of its instances.
    pub(in crate::hypothesis_combination) struct Fixture {
        pub(in crate::hypothesis_combination) prog_heap: ProgramHeap,
        pub(in crate::hypothesis_combination) predicate_table: PredicateTable,
        pub(in crate::hypothesis_combination) hypotheses: PackedMetaSubGroups,
        pub(in crate::hypothesis_combination) pdt: PredDefTable,
        pub(in crate::hypothesis_combination) neg_goals: Vec<usize>,
    }

    /// Sub hypothesis `i` is the clause `head(X):-body(X)` for
    /// `clauses[i] = (head, body)`.
    pub(in crate::hypothesis_combination) fn fixture(
        clauses: &[(&str, &str)],
        negatives: &[&str],
    ) -> Fixture {
        let hypotheses: Vec<Vec<(&str, &str)>> = clauses.iter().map(|&c| vec![c]).collect();
        fixture_with_facts(&["bad(c).", "good(d)."], &hypotheses, negatives)
    }

    /// As [`fixture`], over the background `facts` given, and with any
    /// number of clauses to a sub hypothesis.
    pub(in crate::hypothesis_combination) fn fixture_with_facts(
        facts: &[&str],
        clauses: &[Vec<(&str, &str)>],
        negatives: &[&str],
    ) -> Fixture {
        let mut prog_heap = ProgramHeap::new();
        let mut predicate_table = PredicateTable::new();
        for src in ["P(X):-Q(X),{P,Q}."].iter().chain(facts) {
            let clause = _build_clause(&mut prog_heap, src);
            let symbol_arity = prog_heap.symbol_arity(clause.head());
            predicate_table
                .add_clause_to_predicate(clause, symbol_arity)
                .unwrap();
        }
        let rule = predicate_table.get_variable_clauses(1).unwrap();
        let clause_idx = predicate_table.index_of(&rule[0]).unwrap();

        let mut hypotheses = PackedMetaSubGroups::default();
        for hypothesis in clauses {
            let meta_subs: Vec<MetaSub> = hypothesis
                .iter()
                .map(|(head, body)| {
                    let subs = [head, body].map(|name| {
                        let symbol = prog_heap.symbols().set_const(*name);
                        VarReg::from_addr(prog_heap.heap_push((Con, symbol)))
                    });
                    MetaSub {
                        clause_idx,
                        subs: subs.into_iter().collect(),
                    }
                })
                .collect();
            hypotheses.push(&meta_subs);
        }

        let negatives: Vec<String> = negatives.iter().map(|goal| goal.to_string()).collect();
        let neg_goals = compile_examples(&negatives, &mut prog_heap);
        Fixture {
            prog_heap,
            predicate_table,
            hypotheses,
            pdt: PredDefTable::default(),
            neg_goals,
        }
    }

    impl Fixture {
        pub(in crate::hypothesis_combination) fn ctx(
            &self,
            parallel: ParallelConfig,
        ) -> SearchCtx<'_> {
            SearchCtx::new(
                &self.prog_heap,
                &self.predicate_table,
                &self.hypotheses,
                &self.pdt,
                config(),
                parallel,
            )
        }
    }
}

/// Sub hypotheses over a fixed table of facts, profiled for real.
pub(super) mod toy_model {
    use super::fixture::{fixture_with_facts, Fixture};
    use crate::{
        hypothesis_combination::coverage::{build_profiles, specialise, HProfile},
        learners::compile_examples,
        ParallelConfig,
    };

    pub(in crate::hypothesis_combination) const FACTS: &[&str] = &[
        "a(p1).", "a(p2).", "b(p2).", "b(p3).", "b(n1).", "c(p3).", "c(n1).", "c(n2).", "d(p4).",
        "d(n1).", "e(p4).", "e(n2).", "f(p4).", "f(n1).", "f(n2).", "f(n3).", "g(p4).", "g(n1).",
        "g(n2).", "h(p4).", "h(n1).", "h(n3).", "i(p2).", "k(p3).", "k(n1).", "m(p1).", "m(p2).",
        "m(p3).", "m(n2).",
    ];
    pub(in crate::hypothesis_combination) const BASE: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
    pub(in crate::hypothesis_combination) const POSITIVES: [&str; 5] =
        ["t(p1)", "t(p2)", "t(p3)", "t(p4)", "t(p5)"];
    pub(in crate::hypothesis_combination) const NEGATIVES: [&str; 3] = ["t(n1)", "t(n2)", "t(n3)"];

    /// Sub hypotheses proved for real: those entailing no negative as
    /// `kept`, the others as `rest`.
    pub(in crate::hypothesis_combination) struct Model {
        pub(in crate::hypothesis_combination) fixture: Fixture,
        pub(in crate::hypothesis_combination) pos_goals: Vec<usize>,
        pub(in crate::hypothesis_combination) kept: Vec<HProfile>,
        pub(in crate::hypothesis_combination) rest: Vec<HProfile>,
    }

    /// One hypothesis `t(X):-body(X)` per body.
    pub(in crate::hypothesis_combination) fn single(
        bodies: &[&'static str],
    ) -> Vec<Vec<(&'static str, &'static str)>> {
        bodies.iter().map(|&body| vec![("t", body)]).collect()
    }

    pub(in crate::hypothesis_combination) fn model(hypotheses: &[Vec<(&str, &str)>]) -> Model {
        let mut fixture = fixture_with_facts(FACTS, hypotheses, &NEGATIVES);
        let positives: Vec<String> = POSITIVES.iter().map(|goal| goal.to_string()).collect();
        let pos_goals = compile_examples(&positives, &mut fixture.prog_heap);

        let ctx = fixture.ctx(ParallelConfig::default());
        let (kept, rest) = specialise(
            build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses"),
            0,
        );
        Model {
            fixture,
            pos_goals,
            kept,
            rest,
        }
    }
}

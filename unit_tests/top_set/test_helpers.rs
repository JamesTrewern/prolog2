//! Helpers shared by the tests of `top_set`.

/// A small program with sub hypotheses of one meta rule.
pub(super) mod fixture {
    use crate::app::{AppState, SymbolDB};
    use crate::bindings::VarReg;
    use crate::{
        heap::{Heap, ProgramHeap, Tag::Con},
        hypothesis::{MetaSub, PackedMetaSubGroups},
        program::Program,
        term_utils::*,
        test_helpers::parse_clause,
        top_set::pipeline::compile_examples,
        top_set::{pipeline::SearchCtx, predicate_unification::PredDefTable},
        ParallelConfig, ResolutionConfig,
    };

    /// `max_clause` is left at the default: the proofs these tests drive do
    /// not learn, so the hypothesis size limit never comes into it.
    fn config() -> ResolutionConfig {
        ResolutionConfig {
            max_depth: 10,
            debug: false,
            protect_inv_preds: false,
            ..ResolutionConfig::default()
        }
    }

    /// A program of background facts and the meta rule `P(X):-Q(X)`, plus
    /// sub hypotheses of its instances.
    pub(in crate::top_set) struct Fixture {
        pub(in crate::top_set) prog_heap: ProgramHeap,
        pub(in crate::top_set) program: Program,
        pub(in crate::top_set) symbols: crate::app::SymbolDB,
        pub(in crate::top_set) hypotheses: PackedMetaSubGroups,
        pub(in crate::top_set) pdt: PredDefTable,
        pub(in crate::top_set) neg_goals: Vec<usize>,
    }

    /// Sub hypothesis `i` is the clause `head(X):-body(X)` for
    /// `clauses[i] = (head, body)`.
    pub(in crate::top_set) fn fixture(clauses: &[(&str, &str)], negatives: &[&str]) -> Fixture {
        let hypotheses: Vec<Vec<(&str, &str)>> = clauses.iter().map(|&c| vec![c]).collect();
        fixture_with_facts(&["bad(c).", "good(d)."], &hypotheses, negatives)
    }

    /// As [`fixture`], over the background `facts` given, and with any
    /// number of clauses to a sub hypothesis.
    pub(in crate::top_set) fn fixture_with_facts(
        facts: &[&str],
        clauses: &[Vec<(&str, &str)>],
        negatives: &[&str],
    ) -> Fixture {
        let mut prog_heap = ProgramHeap::new();
        let symbol_db = SymbolDB::new();
        let symbols = &symbol_db;
        let mut program = Program::new();
        for src in ["P(X):-Q(X),{P,Q}."].iter().chain(facts) {
            let clause = parse_clause(&mut prog_heap, src, symbols);
            let symbol_arity = prog_heap.symbol_arity(clause.head());
            program
                .add_clause_to_predicate(clause, symbol_arity)
                .unwrap();
        }
        let rule = program.variable_clauses(1).unwrap();
        let clause_idx = program.index_of(&rule[0]).unwrap();

        let mut hypotheses = PackedMetaSubGroups::default();
        for hypothesis in clauses {
            let meta_subs: Vec<MetaSub> = hypothesis
                .iter()
                .map(|(head, body)| {
                    let bindings = [head, body].map(|name| {
                        let symbol = symbols.insert_const(*name);
                        VarReg::from_addr(prog_heap.heap_push((Con, symbol)))
                    });
                    MetaSub {
                        clause_idx,
                        bindings: bindings.into_iter().collect(),
                    }
                })
                .collect();
            hypotheses.push(&meta_subs);
        }

        let negatives: Vec<String> = negatives.iter().map(|goal| goal.to_string()).collect();
        let neg_goals = compile_examples(&negatives, &mut prog_heap, symbols).unwrap();
        Fixture {
            prog_heap,
            program,
            symbols: symbol_db,
            hypotheses,
            pdt: PredDefTable::default(),
            neg_goals,
        }
    }

    impl Fixture {
        pub(in crate::top_set) fn ctx(&self, parallel: ParallelConfig) -> SearchCtx<'_> {
            SearchCtx::new(
                &self.prog_heap,
                AppState::new(&self.program, &self.symbols, config()),
                &self.hypotheses,
                &self.pdt,
                parallel,
            )
        }
    }
}

/// A toy learning problem: sub hypotheses over a fixed table of facts,
/// profiled for real.
///
/// Target `t/1`, positives `t(p1)`..`t(p5)`, negatives `t(n1)`..`t(n3)`,
/// and sub hypotheses of clauses `head(X):-body(X)` over background
/// predicates that each hold of the examples listed:
///
/// | body | positives | negatives  |
/// |------|-----------|------------|
/// | a    | p1, p2    |            |
/// | b    | p2, p3    | n1         |
/// | c    | p3        | n1, n2     |
/// | d    | p4        | n1         |
/// | e    | p4        | n2         |
/// | f    | p4        | n1, n2, n3 |
/// | g    | p4        | n1, n2     |
/// | h    | p4        | n1, n3     |
/// | i    | p2        |            |
/// | k    | p3        | n1         |
/// | m    | p1, p2, p3| n2         |
///
/// With one hypothesis `t(X):-body(X)` for each of `a`..`f` ([`BASE`]):
/// `p1` and `p2` are covered cleanly, `p3` only with `n1` (and `b` needs
/// nothing more), `p4` only with a negative but no one negative in
/// particular, and nothing covers `p5`.
pub(super) mod toy_model {
    use super::fixture::{fixture_with_facts, Fixture};
    use crate::{
        top_set::coverage::{build_profiles, specialise, HProfile},
        top_set::pipeline::compile_examples,
        ParallelConfig,
    };

    pub(in crate::top_set) const FACTS: &[&str] = &[
        "a(p1).", "a(p2).", "b(p2).", "b(p3).", "b(n1).", "c(p3).", "c(n1).", "c(n2).", "d(p4).",
        "d(n1).", "e(p4).", "e(n2).", "f(p4).", "f(n1).", "f(n2).", "f(n3).", "g(p4).", "g(n1).",
        "g(n2).", "h(p4).", "h(n1).", "h(n3).", "i(p2).", "k(p3).", "k(n1).", "m(p1).", "m(p2).",
        "m(p3).", "m(n2).",
    ];
    pub(in crate::top_set) const BASE: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
    pub(in crate::top_set) const POSITIVES: [&str; 5] =
        ["t(p1)", "t(p2)", "t(p3)", "t(p4)", "t(p5)"];
    pub(in crate::top_set) const NEGATIVES: [&str; 3] = ["t(n1)", "t(n2)", "t(n3)"];

    /// Sub hypotheses proved for real: those entailing no negative as
    /// `top_set`, the others as `over_general`.
    pub(in crate::top_set) struct Model {
        pub(in crate::top_set) fixture: Fixture,
        pub(in crate::top_set) pos_goals: Vec<usize>,
        pub(in crate::top_set) top_set: Vec<HProfile>,
        pub(in crate::top_set) over_general: Vec<HProfile>,
    }

    /// One hypothesis `t(X):-body(X)` per body.
    pub(in crate::top_set) fn single(
        bodies: &[&'static str],
    ) -> Vec<Vec<(&'static str, &'static str)>> {
        bodies.iter().map(|&body| vec![("t", body)]).collect()
    }

    pub(in crate::top_set) fn model(hypotheses: &[Vec<(&str, &str)>]) -> Model {
        let mut fixture = fixture_with_facts(FACTS, hypotheses, &NEGATIVES);
        let positives: Vec<String> = POSITIVES.iter().map(|goal| goal.to_string()).collect();
        let pos_goals =
            compile_examples(&positives, &mut fixture.prog_heap, &fixture.symbols).unwrap();

        let ctx = fixture.ctx(ParallelConfig::default());
        let (top_set, over_general) = specialise(
            build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses"),
            0,
        );
        Model {
            fixture,
            pos_goals,
            top_set,
            over_general,
        }
    }
}

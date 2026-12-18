use super::{
    report_positive, DefUse, Definitions, ExampleHypotheses, LiteralUse, NoiseReport,
    NoisyPositive, Profiled,
};
use crate::utils::BitFlag;
use crate::{
    top_set::{
        coverage::HProfile,
        noise::tolerance::noisy_positives,
        test_helpers::toy_model::{model, single, Model, BASE},
    },
    ParallelConfig,
};

/// Index of `t(p3)` and `t(p4)` in `POSITIVES`.
const P3: usize = 2;
const P4: usize = 3;

fn model_of(bodies: &[&'static str]) -> Model {
    model(&single(bodies))
}

impl Model {
    fn profiled(&self) -> Profiled<'_> {
        Profiled {
            top_set: &self.top_set,
            over_general: &self.over_general,
            pos_goals: &self.pos_goals,
            neg_goals: &self.fixture.neg_goals,
            ctx: self.fixture.ctx(ParallelConfig::default()),
        }
    }

    /// The positives only entailed together with negatives.
    fn noisy(&self) -> Vec<NoisyPositive> {
        noisy_positives(self.profiled()).0
    }

    fn examples(&self, pos: usize) -> ExampleHypotheses {
        let noisy = self.noisy();
        let positive = noisy.iter().find(|n| n.pos == pos).unwrap();
        ExampleHypotheses::find(
            positive,
            &self.top_set,
            &self.over_general,
            &self.pos_goals,
            self.fixture.ctx(ParallelConfig::default()),
        )
    }

    /// Every noisy positive reported on.
    fn report(&self) -> NoiseReport {
        let noisy = self.noisy();
        let mut report = NoiseReport::new(format!(
            "{} positive example(s) are only entailed together with a negative",
            noisy.len()
        ));
        for positive in &noisy {
            report_positive(&mut report, positive, self.profiled());
        }
        report
    }
}

#[test]
fn the_model_profiles_as_tabled() {
    let model = model(&single(&BASE));
    let coverage = |profiles: &[HProfile]| -> Vec<(u32, Vec<usize>, Vec<usize>)> {
        profiles
            .iter()
            .map(|profile| {
                (
                    profile.h,
                    profile.pos_coverage.indices(),
                    profile.neg_coverage.indices(),
                )
            })
            .collect()
    };
    assert_eq!(coverage(&model.top_set), vec![(0, vec![0, 1], vec![])]);
    assert_eq!(
        coverage(&model.over_general),
        vec![
            (1, vec![1, 2], vec![0]),
            (2, vec![2], vec![0, 1]),
            (3, vec![3], vec![0]),
            (4, vec![3], vec![1]),
            (5, vec![3], vec![0, 1, 2]),
        ]
    );
}

#[test]
fn cleanly_covered_and_uncovered_positives_are_not_noisy() {
    let positives: Vec<usize> = model(&single(&BASE))
        .noisy()
        .iter()
        .map(|n| n.pos)
        .collect();
    // Not p1 or p2 (`a` is clean, though `b` also covers p2), and not
    // p5, which nothing covers.
    assert_eq!(positives, vec![P3, P4]);
}

#[test]
fn a_hypothesis_entailing_only_the_shared_negatives_makes_them_minimal() {
    let noisy = model(&single(&BASE)).noisy();
    let p3 = &noisy[0];

    assert_eq!(p3.covering, 2);
    assert_eq!(p3.shared, 0b001);
    assert_eq!(p3.fewest, 1);
    assert!(p3.shared_is_minimal());
    assert_eq!(p3.smallest[0].1, 1, "only `b`");
}

#[test]
fn covers_sharing_no_negative_report_their_smallest_sets() {
    let noisy = model(&single(&BASE)).noisy();
    let p4 = &noisy[1];

    assert_eq!(p4.covering, 3);
    assert_eq!(p4.shared, 0);
    assert!(!p4.shared_is_minimal());
    assert_eq!(p4.fewest, 1);
    assert_eq!(p4.smallest, vec![(0b001, 1), (0b010, 1)]);
}

#[test]
fn shared_negatives_are_not_minimal_when_every_cover_entails_more() {
    // `g` entails n1 and n2, `h` entails n1 and n3: both covers of p4
    // entail n1, but neither entails n1 alone.
    let noisy = model(&single(&["a", "g", "h"])).noisy();
    let p4 = &noisy[0];

    assert_eq!(p4.pos, P4);
    assert_eq!(p4.shared, 0b001);
    assert!(!p4.shared_is_minimal());
    assert_eq!(p4.fewest, 2);
    let smallest: Vec<u128> = p4.smallest.iter().map(|(set, _)| *set).collect();
    assert_eq!(smallest, vec![0b011, 0b101]);
}

/// [`BASE`] and more, for the examples of `p3`:
///
/// | h | clauses                | positives | negatives |
/// |---|------------------------|-----------|-----------|
/// | 0 | t:-a                   | p1, p2    |           |
/// | 1 | t:-b                   | p2, p3    | n1        |
/// | 2 | t:-c                   | p3        | n1, n2    |
/// | 3 | t:-k                   | p3        | n1        |
/// | 4 | t:-i                   | p2        |           |
/// | 5 | t:-i, u:-b, u:-k       | p2        |           |
///
/// Hypothesis 5 is 4 with clauses that prove no example, there to use
/// `b` and `k` outside the covers of `p3`.
fn extended() -> Vec<Vec<(&'static str, &'static str)>> {
    let mut hypotheses = single(&["a", "b", "c", "k", "i"]);
    hypotheses.push(vec![("t", "i"), ("u", "b"), ("u", "k")]);
    hypotheses
}

#[test]
fn a_cover_with_a_literal_of_its_own_is_the_first_example() {
    let model = model(&extended());
    let lone = model.examples(P3).lone;

    // `c` is used by nothing but hypothesis 2, which so comes before 3
    // though 3 entails fewer negatives. 1 entails another positive too.
    let picked: Vec<(u32, Vec<String>)> = lone
        .iter()
        .map(|lone| (lone.h, lone.unique.clone()))
        .collect();
    assert_eq!(picked, vec![(2, vec!["c(A)".to_string()]), (3, vec![])]);
}

#[test]
fn without_a_literal_of_their_own_the_smallest_coverage_comes_first() {
    // No `c` hypothesis, and `b` and `k` are used by hypothesis 4.
    let mut hypotheses = single(&["a", "b", "k", "i"]);
    hypotheses.push(vec![("t", "i"), ("u", "b"), ("u", "k")]);
    let model = model(&hypotheses);

    let picked: Vec<(u32, Vec<usize>)> = model
        .examples(P3)
        .lone
        .iter()
        .map(|lone| (lone.h, lone.pos_coverage.indices()))
        .collect();
    assert_eq!(picked, vec![(2, vec![2]), (1, vec![1, 2])]);
}

#[test]
fn a_pair_covers_the_same_other_positives_and_prefers_shared_literals() {
    let model = model(&extended());
    let pairs = model.examples(P3).pairs;

    // Only hypothesis 1 covers another positive, p2. Hypotheses 4 and 5
    // cover just p2 cleanly (0 covers p1 as well), and 5 shares `b(A)`.
    let pair = &pairs[0];
    assert_eq!((pair.with, pair.without), (1, 5));
    assert_eq!(pair.others.indices(), vec![1]);
    assert_eq!(pair.without_coverage.indices(), vec![1]);
    assert_eq!(pair.neg_coverage.indices(), vec![0]);
    assert_eq!(pair.shared, vec!["b(A)"]);
    assert!(pair.only_with.is_empty());
    assert_eq!(pair.only_without, vec!["i(A)", "k(A)", "u(A)"]);
}

#[test]
fn a_second_pair_differs_from_the_first() {
    let model = model(&extended());
    let pairs = model.examples(P3).pairs;

    // The same cover and positives again, there being no others, but
    // not the same shared literals: hypothesis 4 shares none.
    assert_eq!(pairs.len(), 2);
    assert_eq!((pairs[1].with, pairs[1].without), (1, 4));
    assert!(pairs[1].shared.is_empty());
    assert_eq!(pairs[1].only_with, vec!["b(A)"]);
    assert_eq!(pairs[1].only_without, vec!["i(A)"]);
}

#[test]
fn a_pair_differing_in_positives_and_literals_beats_a_nearer_repeat() {
    // `m` covers p1 and p2 besides p3, `b` just p2. `a` matches `m`
    // exactly, and `i` matches `b` exactly; a further `a` hypothesis
    // sharing `b(A)` would be as near to `m` as the first pair.
    let mut hypotheses = single(&["m", "b", "a", "i"]);
    hypotheses.push(vec![("t", "a"), ("u", "m")]);
    let model = model(&hypotheses);
    let pairs: Vec<(u32, u32, Vec<String>)> = model
        .examples(P3)
        .pairs
        .iter()
        .map(|pair| (pair.with, pair.without, pair.shared.clone()))
        .collect();

    // First the pair sharing `m(A)`; then, rather than `m` with the
    // plain `a` hypothesis (the same positives again), `b` with `i`.
    assert_eq!(
        pairs,
        vec![(0, 4, vec!["m(A)".to_string()]), (1, 3, vec![])]
    );
}

#[test]
fn a_pair_need_not_share_a_literal() {
    let model = model(&single(&["a", "b", "c", "k", "i"]));
    let pairs = model.examples(P3).pairs;

    assert_eq!(pairs.len(), 1);
    assert_eq!((pairs[0].with, pairs[0].without), (1, 4));
    assert!(pairs[0].shared.is_empty());
}

#[test]
fn without_an_exact_match_the_nearest_clean_coverage_is_paired() {
    // `m` covers p1 and p2 besides p3. `i` covers p2 alone.
    let model = model(&single(&["m", "i"]));
    let pairs = model.examples(P3).pairs;
    assert_eq!((pairs[0].with, pairs[0].without), (0, 1));
    assert_eq!(pairs[0].others.indices(), vec![0, 1]);
    assert_eq!(pairs[0].without_coverage.indices(), vec![1]);

    // With `a` there is an exact match for `m`. For `b`, which covers
    // p2 besides p3, `i` is exact and `a` covers p1 too.
    let model = model_of(&["m", "i", "a", "b"]);
    let pairs: Vec<(u32, u32)> = model
        .examples(P3)
        .pairs
        .iter()
        .map(|pair| (pair.with, pair.without))
        .collect();
    assert_eq!(pairs, vec![(0, 2), (3, 1)]);

    // Missing a positive is further off than covering one more.
    let model = model_of(&["a", "b"]);
    let pairs = model.examples(P3).pairs;
    assert_eq!((pairs[0].with, pairs[0].without), (1, 0));
    assert_eq!(pairs[0].without_coverage.indices(), vec![0, 1]);
}

#[test]
fn no_pair_for_covers_entailing_no_other_positive() {
    let model = model(&single(&BASE));
    assert!(model.examples(P4).pairs.is_empty());
}

#[test]
fn a_literal_reads_the_same_in_any_clause() {
    // `b(A)` is a body literal of `t` in one hypothesis and of `u` in
    // the other.
    let model = model(&extended());
    assert_eq!(model.examples(P3).pairs[0].shared, vec!["b(A)"]);
}

#[test]
fn definitions_are_ranked_by_who_calls_them() {
    // Definition:            0   1   2   3   4
    let in_covers = [10, 10, 0, 4, 0];
    let in_clean = [0, 50, 90, 2, 0];
    let ranked = Definitions::rank(&in_covers, &in_clean, 10, 100);
    let defs = |uses: &[DefUse]| -> Vec<u32> { uses.iter().map(|d| d.def).collect() };

    // 0 is called by no clean hypothesis; 3 by fewer than 1 is.
    assert_eq!(defs(&ranked.noisy), vec![0, 3]);
    // 2 is called by no cover; then 3, by fewer covers than 1 is.
    assert_eq!(defs(&ranked.clean), vec![2, 3]);
    // 1 is called by all the covers and half the clean hypotheses;
    // 3 by 4 in 10 and 2 in 100. 4 is called by nothing and is nowhere.
    assert_eq!(defs(&ranked.common), vec![1, 3]);
    assert_eq!(
        ranked.common[0],
        DefUse {
            def: 1,
            in_covers: 10,
            in_clean: 50
        }
    );
}

#[test]
fn a_model_without_invented_predicates_has_no_definitions_to_show() {
    let definitions = model(&single(&BASE)).examples(P3).definitions;
    assert_eq!((definitions.n_covers, definitions.n_clean), (2, 1));
    assert!(definitions.noisy.is_empty());
    assert!(definitions.clean.is_empty());
    assert!(definitions.common.is_empty());
}

#[test]
fn the_greedy_cover_with_a_noisy_positive_adds_its_least_noisy_covers() {
    let model = model(&single(&BASE));

    // Only `a` is within the bound; `b` entails just the minimal
    // negative of p3. p4 is in neither cover, being noisy itself.
    let greedy = model.examples(P3).greedy;
    assert_eq!(greedy.without, vec![0]);
    assert!(greedy.without_neg.indices().is_empty());
    assert_eq!(greedy.with, vec![0, 1]);
    assert_eq!(greedy.with_neg.indices(), vec![0]);

    // p4 has two smallest negative sets, from `d` and `e`: either
    // will do, and `c` and `f` are not used.
    let greedy = model.examples(P4).greedy;
    assert_eq!(greedy.without, vec![0]);
    assert_eq!(greedy.with, vec![0, 3]);
    assert_eq!(greedy.with_neg.indices(), vec![0]);
}

#[test]
fn boundary_literals_are_the_most_lopsided() {
    // The covers of p3 are `b`, `c` and `k`; the clean hypotheses are
    // 0 (`a`), 4 (`i`) and 5 (`i`, with `u:-b` and `u:-k`).
    let model = model(&extended());
    let examples = model.examples(P3);
    let boundary = &examples.boundary;
    assert_eq!((boundary.n_covers, boundary.n_clean), (3, 3));

    let literals = |uses: &[LiteralUse]| -> Vec<(String, u32, u32)> {
        uses.iter()
            .map(|u| (u.literal.clone(), u.in_covers, u.in_clean))
            .collect()
    };
    // `b(A)` and `k(A)` are in one of each, so on neither side.
    assert_eq!(literals(&boundary.noisy), vec![("c(A)".to_string(), 1, 0)]);
    assert_eq!(
        literals(&boundary.clean),
        vec![
            ("i(A)".to_string(), 0, 2),
            ("a(A)".to_string(), 0, 1),
            ("u(A)".to_string(), 0, 1)
        ]
    );
    // `b` covers p2 as well, `c` and `k` do not.
    assert!(examples.always_with.indices().is_empty());
}

#[test]
fn positives_every_cover_entails_are_found() {
    // `m` is the one cover of p3, and covers p1 and p2 too.
    let model = model(&single(&["m", "i"]));
    assert_eq!(model.examples(P3).always_with.indices(), vec![0, 1]);
}

#[test]
fn the_report_as_text() {
    let report = model(&extended()).report().text();
    let (section, sub_section) = (&"=".repeat(80)[..], &"-".repeat(80)[..]);
    let expected = [
        "1 positive example(s) are only entailed together with a negative",
        section,
        section,
        "Noisy positive (entailed by 3 hypotheses)",
        "\tt(p3)",
        "Minimal negatives (entailed alone by 2 hypotheses)",
        "\tt(n1)",
        section,
        "Predicate definitions",
        sub_section,
        "Least used by hypotheses entailing no negative",
        "No such invented predicate",
        sub_section,
        "Least used by hypotheses entailing the noisy positive",
        "No such invented predicate",
        sub_section,
        "Most used by both",
        "No such invented predicate",
        section,
        "Unique properties",
        sub_section,
        "Hypothesis",
        "\tt(A):-c(A).",
        "Literals only hypotheses entailing the noisy positive have",
        "\tc(A)",
        "Negatives entailed",
        "\tt(n1)",
        "\tt(n2)",
        sub_section,
        "Hypothesis",
        "\tt(A):-k(A).",
        "Entails the minimal negatives",
        section,
        "Comparisons",
        sub_section,
        "Hypothesis entailing the noisy positive",
        "\tt(A):-b(A).",
        "Other positives entailed",
        "\tt(p2)",
        "Entails the minimal negatives",
        "Nearest hypothesis without it, entailing no negative",
        "\tt(A):-i(A).",
        "\tu(A):-b(A).",
        "\tu(A):-k(A).",
        "Positives entailed by both",
        "\tt(p2)",
        "Literals both have",
        "\tb(A)",
        "Literals only the hypothesis without it has",
        "\ti(A)",
        "\tk(A)",
        "\tu(A)",
        sub_section,
        "Hypothesis entailing the noisy positive",
        "\tt(A):-b(A).",
        "Other positives entailed",
        "\tt(p2)",
        "Entails the minimal negatives",
        "Nearest hypothesis without it, entailing no negative",
        "\tt(A):-i(A).",
        "Positives entailed by both",
        "\tt(p2)",
        "Literals only the hypothesis entailing it has",
        "\tb(A)",
        "Literals only the hypothesis without it has",
        "\ti(A)",
        section,
        "Greedy hypothesis",
        sub_section,
        "Without the noisy positive (1 sub hypothesis)",
        "\tt(A):-a(A).",
        "Entails no negative",
        sub_section,
        "With the noisy positive, adding hypotheses entailing the minimal negatives (2 sub hypotheses)",
        "\tt(A):-a(A).",
        "\tt(A):-b(A).",
        "Entails the minimal negatives",
        section,
        "Conclusions",
        "No hypothesis tells the noisy positive from 1 negative: every hypothesis entailing it entails that negative too. Either an example is mislabelled, or the background knowledge and/or meta-rules lack what is needed to form a hypothesis separating them.",
        "Literals most particular to hypotheses entailing the noisy positive",
        "\tc(A) (in 1 of 3 entailing it, 0 of 3 entailing no negative)",
        "Literals most particular to hypotheses entailing no negative",
        "\ti(A) (in 0 of 3 entailing it, 2 of 3 entailing no negative)",
        "\ta(A) (in 0 of 3 entailing it, 1 of 3 entailing no negative)",
        "\tu(A) (in 0 of 3 entailing it, 1 of 3 entailing no negative)",
        "A greedy cover of the other positives takes 1 sub hypothesis and entails 0 negatives; with the noisy positive it takes 2 sub hypotheses and entails 1 negative.",
    ];
    assert_eq!(report, expected.join("\n") + "\n");
}

#[test]
fn the_report_as_markdown() {
    let report = model(&extended()).report();
    let expected = [
        "# Noise report",
        "",
        "1 positive example(s) are only entailed together with a negative",
        "",
        "## `t(p3)`",
        "",
        "**Noisy positive (entailed by 3 hypotheses)**",
        "",
        "- `t(p3)`",
        "",
        "**Minimal negatives (entailed alone by 2 hypotheses)**",
        "",
        "- `t(n1)`",
        "",
        "### Predicate definitions",
        "",
        "---",
        "",
        "Least used by hypotheses entailing no negative",
        "",
        "No such invented predicate",
        "",
        "---",
        "",
        "Least used by hypotheses entailing the noisy positive",
        "",
        "No such invented predicate",
        "",
        "---",
        "",
        "Most used by both",
        "",
        "No such invented predicate",
        "",
        "### Unique properties",
        "",
        "---",
        "",
        "**Hypothesis**",
        "",
        "- `t(A):-c(A).`",
        "",
        "**Literals only hypotheses entailing the noisy positive have**",
        "",
        "- `c(A)`",
        "",
        "**Negatives entailed**",
        "",
        "- `t(n1)`",
        "- `t(n2)`",
        "",
        "---",
        "",
        "**Hypothesis**",
        "",
        "- `t(A):-k(A).`",
        "",
        "Entails the minimal negatives",
        "",
        "### Comparisons",
        "",
        "---",
        "",
        "**Hypothesis entailing the noisy positive**",
        "",
        "- `t(A):-b(A).`",
        "",
        "**Other positives entailed**",
        "",
        "- `t(p2)`",
        "",
        "Entails the minimal negatives",
        "",
        "**Nearest hypothesis without it, entailing no negative**",
        "",
        "- `t(A):-i(A).`",
        "- `u(A):-b(A).`",
        "- `u(A):-k(A).`",
        "",
        "**Positives entailed by both**",
        "",
        "- `t(p2)`",
        "",
        "**Literals both have**",
        "",
        "- `b(A)`",
        "",
        "**Literals only the hypothesis without it has**",
        "",
        "- `i(A)`",
        "- `k(A)`",
        "- `u(A)`",
        "",
        "---",
        "",
        "**Hypothesis entailing the noisy positive**",
        "",
        "- `t(A):-b(A).`",
        "",
        "**Other positives entailed**",
        "",
        "- `t(p2)`",
        "",
        "Entails the minimal negatives",
        "",
        "**Nearest hypothesis without it, entailing no negative**",
        "",
        "- `t(A):-i(A).`",
        "",
        "**Positives entailed by both**",
        "",
        "- `t(p2)`",
        "",
        "**Literals only the hypothesis entailing it has**",
        "",
        "- `b(A)`",
        "",
        "**Literals only the hypothesis without it has**",
        "",
        "- `i(A)`",
        "",
        "### Greedy hypothesis",
        "",
        "---",
        "",
        "**Without the noisy positive (1 sub hypothesis)**",
        "",
        "- `t(A):-a(A).`",
        "",
        "Entails no negative",
        "",
        "---",
        "",
        "**With the noisy positive, adding hypotheses entailing the minimal negatives (2 sub hypotheses)**",
        "",
        "- `t(A):-a(A).`",
        "- `t(A):-b(A).`",
        "",
        "Entails the minimal negatives",
        "",
        "### Conclusions",
        "",
        "No hypothesis tells the noisy positive from 1 negative: every hypothesis entailing it entails that negative too. Either an example is mislabelled, or the background knowledge and/or meta-rules lack what is needed to form a hypothesis separating them.",
        "",
        "**Literals most particular to hypotheses entailing the noisy positive**",
        "",
        "- `c(A) (in 1 of 3 entailing it, 0 of 3 entailing no negative)`",
        "",
        "**Literals most particular to hypotheses entailing no negative**",
        "",
        "- `i(A) (in 0 of 3 entailing it, 2 of 3 entailing no negative)`",
        "- `a(A) (in 0 of 3 entailing it, 1 of 3 entailing no negative)`",
        "- `u(A) (in 0 of 3 entailing it, 1 of 3 entailing no negative)`",
        "",
        "A greedy cover of the other positives takes 1 sub hypothesis and entails 0 negatives; with the noisy positive it takes 2 sub hypotheses and entails 1 negative.",
    ];
    assert_eq!(report.markdown(), expected.join("\n") + "\n\n");
}

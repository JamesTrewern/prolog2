use super::{uncovered, uncovered_report};
use crate::{
    hypothesis_combination::{
        coverage::{within, Profiled},
        test_helpers::toy_model::{model, single, Model, BASE},
    },
    utils::BitFlag,
    ParallelConfig,
};

/// The model's profiles split at `neg_noise`.
fn split(model: Model, neg_noise: usize) -> Model {
    let all = model.kept.into_iter().chain(model.rest);
    let mut all: Vec<_> = all.collect();
    all.sort_by_key(|profile| profile.h);
    let (kept, rest) = within(all, neg_noise);
    Model {
        kept,
        rest,
        ..model
    }
}

fn profiled(model: &Model, neg_noise: usize) -> Profiled<'_> {
    let parallel = ParallelConfig {
        neg_noise,
        ..ParallelConfig::default()
    };
    Profiled {
        kept: &model.kept,
        rest: &model.rest,
        pos_goals: &model.pos_goals,
        neg_goals: &model.fixture.neg_goals,
        ctx: model.fixture.ctx(parallel),
    }
}

#[test]
fn positives_entailed_only_over_the_bound_are_uncovered() {
    // `a` covers p1 and p2 with no negative. p3 and p4 come with at
    // least one negative, and nothing covers p5.
    let model = split(model(&single(&BASE)), 0);
    assert_eq!(uncovered(profiled(&model, 0)).indices(), vec![2, 3, 4]);
}

#[test]
fn a_wider_bound_leaves_fewer_uncovered() {
    // `b` covers p3 and `d` covers p4, each with the one negative n1.
    let model = split(model(&single(&BASE)), 1);
    assert_eq!(uncovered(profiled(&model, 1)).indices(), vec![4]);
}

#[test]
fn the_report_is_on_each_uncovered_positive() {
    let model = split(model(&single(&BASE)), 0);
    let text = uncovered_report(profiled(&model, 0)).text();
    assert!(text.starts_with(
        "3 positive example(s) are entailed by no hypothesis entailing no negative\n\
         No hypothesis entails\n\
         \tt(p5)\n"
    ));
    assert!(text.contains("Noisy positive (entailed by 2 hypotheses)\n\tt(p3)\n"));
    assert!(text.contains("Noisy positive (entailed by 3 hypotheses)\n\tt(p4)\n"));
}

/// The report does not depend on how wide the profiles' sets are.
#[test]
fn the_report_is_the_same_at_every_width() {
    use crate::hypothesis_combination::coverage::{ExampleSet, HProfile};

    fn narrowed<B: ExampleSet>(profiles: &[HProfile]) -> Vec<HProfile<B>> {
        profiles
            .iter()
            .map(|profile| HProfile {
                h: profile.h,
                n_clauses: profile.n_clauses,
                n_literals: profile.n_literals,
                coverage: B::from_indices(profile.coverage.iter()),
                neg_coverage: B::from_indices(profile.neg_coverage.iter()),
            })
            .collect()
    }
    fn text<B: ExampleSet>(model: &Model) -> String {
        let (kept, rest) = (narrowed::<B>(&model.kept), narrowed::<B>(&model.rest));
        uncovered_report(Profiled {
            kept: &kept,
            rest: &rest,
            pos_goals: &model.pos_goals,
            neg_goals: &model.fixture.neg_goals,
            ctx: model.fixture.ctx(ParallelConfig::default()),
        })
        .text()
    }

    let model = split(model(&single(&BASE)), 0);
    let expected = uncovered_report(profiled(&model, 0)).text();
    assert_eq!(text::<u8>(&model), expected);
    assert_eq!(text::<u64>(&model), expected);
    assert_eq!(text::<[u128; 8]>(&model), expected);
}

#[test]
fn the_report_names_the_bound_it_is_within() {
    // Only p5 is left, which nothing entails.
    let model = split(model(&single(&BASE)), 1);
    let text = uncovered_report(profiled(&model, 1)).text();
    assert_eq!(
        text,
        "1 positive example(s) are entailed by no hypothesis entailing at most 1 negative\n\
         No hypothesis entails\n\
         \tt(p5)\n"
    );
}

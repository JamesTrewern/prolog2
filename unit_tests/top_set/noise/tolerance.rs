use super::{uncovered, uncovered_report, within_tolerance, Profiled};
use crate::{
    top_set::{
        coverage::specialise,
        test_helpers::toy_model::{model, single, Model, BASE},
    },
    utils::BitFlag,
    ParallelConfig,
};

/// The model's profiles split at `neg_noise`.
fn split(model: Model, neg_noise: usize) -> Model {
    let all = model.top_set.into_iter().chain(model.over_general);
    let mut all: Vec<_> = all.collect();
    all.sort_by_key(|profile| profile.h);
    let (top_set, over_general) = specialise(all, neg_noise);
    Model {
        top_set,
        over_general,
        ..model
    }
}

fn profiled(model: &Model, neg_noise: usize) -> Profiled<'_> {
    let parallel = ParallelConfig {
        neg_noise,
        ..ParallelConfig::default()
    };
    Profiled {
        top_set: &model.top_set,
        over_general: &model.over_general,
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

/// [`within_tolerance`] for `b` and `d` with a negative bound of one: `b`
/// covers p2 and p3 and `d` covers p4, each with n1, and nothing covers p1
/// or p5. Gives the model after, and the goals taken out if within the bound.
fn tolerated(pos_noise: usize) -> (Model, Option<Vec<usize>>) {
    let mut model = split(model(&single(&["b", "d"])), 1);
    let parallel = ParallelConfig {
        neg_noise: 1,
        pos_noise,
        ..ParallelConfig::default()
    };
    let noisy = within_tolerance(
        &mut model.top_set,
        &model.over_general,
        &mut model.pos_goals,
        &model.fixture.neg_goals,
        model.fixture.ctx(parallel),
    );
    (model, noisy.ok())
}

fn coverage(model: &Model) -> Vec<Vec<usize>> {
    let coverage = model
        .top_set
        .iter()
        .map(|profile| profile.pos_coverage.indices());
    coverage.collect()
}

#[test]
fn positives_left_as_noise_are_taken_out_of_the_examples() {
    let (before, _) = tolerated(0);
    let (after, noisy) = tolerated(2);
    assert_eq!(
        noisy.unwrap(),
        vec![before.pos_goals[0], before.pos_goals[4]]
    );
    assert_eq!(after.pos_goals, before.pos_goals[1..4]);
    // p2, p3 and p4 are now the first three positives.
    assert_eq!(coverage(&before), vec![vec![1, 2], vec![3]]);
    assert_eq!(coverage(&after), vec![vec![0, 1], vec![2]]);
}

#[test]
fn more_uncovered_positives_than_the_bound_change_nothing() {
    let (model, noisy) = tolerated(1);
    assert!(noisy.is_none());
    assert_eq!(model.pos_goals.len(), 5);
    assert_eq!(coverage(&model), vec![vec![1, 2], vec![3]]);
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
    use crate::top_set::coverage::{ExampleSet, HProfile};

    fn narrowed<B: ExampleSet>(profiles: &[HProfile]) -> Vec<HProfile<B>> {
        profiles
            .iter()
            .map(|profile| HProfile {
                h: profile.h,
                n_clauses: profile.n_clauses,
                n_literals: profile.n_literals,
                pos_coverage: B::from_indices(profile.pos_coverage.iter()),
                neg_coverage: B::from_indices(profile.neg_coverage.iter()),
            })
            .collect()
    }
    fn text<B: ExampleSet>(model: &Model) -> String {
        let (top_set, over_general) = (
            narrowed::<B>(&model.top_set),
            narrowed::<B>(&model.over_general),
        );
        uncovered_report(Profiled {
            top_set: &top_set,
            over_general: &over_general,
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

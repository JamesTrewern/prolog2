use super::{best_of_pool, Pool};
use crate::{
    learners::{
        compile_examples,
        sub_h_comb::{
            coverage::{build_profiles, HProfile},
            test_helpers::fixture::fixture,
        },
    },
    utils::BitFlag,
    ParallelConfig,
};

type Set = u8;

/// Given `good(d)` and `bad(c)`: sub hypothesis 0 proves `p(d)`, 1
/// proves `p(c)`, and 2 is of another predicate and proves neither.
const CLAUSES: [(&str, &str); 3] = [("p", "good"), ("p", "bad"), ("q", "good")];

/// The best of `groups` for the positives `positives` and the negative
/// `p(c)`: per hypothesis, its clause count, and the positives and
/// negatives it proves.
fn best(
    groups: &[Vec<usize>],
    positives: &[&str],
    dropped: &[usize],
    parallel: ParallelConfig,
) -> Vec<(u8, Vec<usize>, Vec<usize>)> {
    let mut fixture = fixture(&CLAUSES, &["p(c)"]);
    let positives: Vec<String> = positives.iter().map(|goal| goal.to_string()).collect();
    let pos_goals = compile_examples(&positives, &mut fixture.prog_heap);
    let ctx = fixture.ctx(parallel);
    let profiles: Vec<HProfile<Set>> =
        build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses");

    let Pool {
        hypotheses, best, ..
    } = best_of_pool(
        groups,
        &profiles,
        &pos_goals,
        &fixture.neg_goals,
        Set::from_indices(dropped.iter().copied()),
        ctx,
    );
    best.iter()
        .map(|profile| {
            // The count is of the clauses the hypothesis holds.
            assert_eq!(
                hypotheses.get(profile.h as usize).len(),
                profile.n_clauses as usize
            );
            (
                profile.n_clauses,
                profile.coverage.indices(),
                profile.neg_coverage.indices(),
            )
        })
        .collect()
}

fn with(neg_noise: usize, reduce: bool) -> ParallelConfig {
    ParallelConfig {
        neg_noise,
        reduce,
        ..ParallelConfig::default()
    }
}

#[test]
fn the_smaller_hypothesis_comes_first() {
    // `q(X):-good(X)` adds nothing but is not taken out unasked.
    let groups = [vec![0, 2], vec![0]];
    assert_eq!(
        best(&groups, &["p(d)"], &[], with(0, false)),
        vec![(1, vec![0], vec![]), (2, vec![0], vec![])]
    );
}

#[test]
fn reduction_leaves_one_of_two_groups_that_come_to_the_same() {
    let groups = [vec![0, 2], vec![0]];
    assert_eq!(
        best(&groups, &["p(d)"], &[], with(0, true)),
        vec![(1, vec![0], vec![])]
    );
}

#[test]
fn a_hypothesis_over_the_negative_bound_is_discarded() {
    let groups = [vec![0, 1], vec![0]];
    assert_eq!(
        best(&groups, &["p(d)"], &[], with(0, false)),
        vec![(1, vec![0], vec![])]
    );
    // Within the bound it stays, after the one proving no negative.
    assert_eq!(
        best(&groups, &["p(d)"], &[], with(1, false)),
        vec![(1, vec![0], vec![]), (2, vec![0], vec![0])]
    );
}

#[test]
fn a_hypothesis_not_proving_every_positive_is_discarded() {
    // Nothing proves `p(e)`.
    let groups = [vec![0]];
    assert!(best(&groups, &["p(d)", "p(e)"], &[], with(0, false)).is_empty());
    // Unless it is being left uncovered.
    assert_eq!(
        best(&groups, &["p(d)", "p(e)"], &[1], with(0, false)),
        vec![(1, vec![0], vec![])]
    );
    // And reduction then asks only for the positives that are wanted.
    assert_eq!(
        best(&[vec![0, 2]], &["p(d)", "p(e)"], &[1], with(0, true)),
        vec![(1, vec![0], vec![])]
    );
}

#[test]
fn no_more_than_final_h_count_are_kept() {
    let groups = [vec![0], vec![0, 2], vec![0, 1]];
    let parallel = ParallelConfig {
        final_h_count: 2,
        ..with(1, false)
    };
    assert_eq!(best(&groups, &["p(d)"], &[], parallel).len(), 2);
}

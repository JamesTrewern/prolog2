use std::collections::BTreeSet;

use super::{undominated, Group, Search, BRANCHING_FACTOR, MAX_EFFORT};
use crate::{hypothesis_combination::coverage::HProfile, utils::BitFlag};

type Set = u8;

/// Sub hypothesis `h` of one clause proving the positives `pos` and the
/// negatives `neg`.
fn profile(h: u32, pos: &[usize], neg: &[usize]) -> HProfile<Set> {
    sized(h, pos, neg, 1, 1)
}

fn sized(h: u32, pos: &[usize], neg: &[usize], n_clauses: u8, n_literals: u8) -> HProfile<Set> {
    HProfile {
        h,
        n_clauses,
        n_literals,
        coverage: Set::from_indices(pos.iter().copied()),
        neg_coverage: Set::from_indices(neg.iter().copied()),
    }
}

fn search(profiles: &[HProfile<Set>], n_pos: usize, neg_noise: usize) -> Search<'_, Set> {
    Search {
        profiles,
        n_pos,
        neg_noise,
        dropped: Set::empty(),
        per_start: 5,
        by_literals: false,
        branching: BRANCHING_FACTOR,
        max_effort: MAX_EFFORT,
    }
}

/// What a group proves, going by the bit sets.
fn proves(profiles: &[HProfile<Set>], group: &Group) -> (Set, Set) {
    group
        .iter()
        .fold((Set::empty(), Set::empty()), |(pos, neg), &i| {
            (
                pos.union(&profiles[i].coverage),
                neg.union(&profiles[i].neg_coverage),
            )
        })
}

fn as_sets(groups: &[Group]) -> Vec<BTreeSet<usize>> {
    groups
        .iter()
        .map(|group| group.iter().copied().collect())
        .collect()
}

#[test]
fn the_first_group_is_the_greedy_one() {
    // 0 covers most; of what is left 2 covers more than 1.
    let profiles = [
        profile(0, &[0, 1, 2], &[]),
        profile(1, &[3], &[]),
        profile(2, &[3, 4], &[]),
        profile(3, &[4], &[]),
    ];
    let groups = search(&profiles, 5, 0).run();
    assert_eq!(groups[0], vec![0, 2]);
}

#[test]
fn one_sub_hypothesis_covering_everything_is_a_group_alone() {
    let profiles = [profile(0, &[0, 1], &[]), profile(1, &[0], &[])];
    let groups = search(&profiles, 2, 0).run();
    assert_eq!(groups[0], vec![0]);
    // Nothing is added to a group that is already complete.
    assert!(groups.iter().all(|group| group != &vec![0, 1]));
}

/// With every candidate a choice, every cover is found, each once.
#[test]
fn no_group_is_built_twice() {
    // Any two of the three cover both positives... except 0 with 0.
    let profiles = [
        profile(0, &[0], &[]),
        profile(1, &[1], &[]),
        profile(2, &[0], &[]),
        profile(3, &[1], &[]),
    ];
    let sets = as_sets(&search(&profiles, 2, 0).run());
    let unique: BTreeSet<_> = sets.iter().cloned().collect();
    assert_eq!(sets.len(), unique.len(), "{sets:?}");
    let expected: BTreeSet<BTreeSet<usize>> = [[0, 1], [0, 3], [1, 2], [2, 3]]
        .into_iter()
        .map(BTreeSet::from)
        .collect();
    assert_eq!(unique, expected);
}

#[test]
fn a_group_stays_within_the_negative_bound() {
    // 1 finishes the cover but proves two negatives; 2 and 3 do it with
    // one between them.
    let profiles = [
        profile(0, &[0], &[]),
        profile(1, &[1, 2], &[0, 1]),
        profile(2, &[1], &[0]),
        profile(3, &[2], &[]),
    ];
    let groups = search(&profiles, 3, 1).run();
    assert!(!groups.is_empty());
    for group in &groups {
        let (pos, neg) = proves(&profiles, group);
        assert!(pos.is_full(3) && neg.count() <= 1, "{group:?}");
    }
    assert!(as_sets(&groups).contains(&BTreeSet::from([0, 2, 3])));

    // With room for both negatives the group proving one is still
    // found first, and the smaller one proving two after it.
    let groups = search(&profiles, 3, 2).run();
    assert_eq!(groups[0], vec![0, 3, 2]);
    assert!(as_sets(&groups).contains(&BTreeSet::from([0, 1])));
    // With room for none there is no cover.
    assert!(search(&profiles, 3, 0).run().is_empty());
}

/// A negative costs a share of the budget, weighed against the share of
/// the positives gained.
#[test]
fn the_score_weighs_positives_gained_against_budget_spent() {
    // Of four positives 0 covers three for one negative, 1 covers two
    // for none.
    let profiles = [
        profile(0, &[0, 1, 2], &[0]),
        profile(1, &[0, 1], &[]),
        profile(2, &[2, 3], &[]),
        profile(3, &[3], &[]),
    ];
    // One negative allowed: 3/4 - 1/1 against 2/4 - 0.
    assert_eq!(search(&profiles, 4, 1).run()[0], vec![1, 2]);
    // Four allowed: 3/4 - 1/4 ties 2/4 - 0, and the earlier is taken.
    assert_eq!(search(&profiles, 4, 4).run()[0][0], 0);
    // Eight allowed: 3/4 - 1/8 is the better.
    assert_eq!(search(&profiles, 4, 8).run()[0][0], 0);
}

#[test]
fn a_tie_goes_to_the_smaller_sub_hypothesis() {
    let profiles = [
        sized(0, &[0, 1], &[], 3, 1),
        sized(1, &[0, 1], &[], 2, 9),
        sized(2, &[0, 1], &[], 2, 4),
    ];
    assert_eq!(search(&profiles, 2, 0).run()[0], vec![1]);
    let by_literals = Search {
        by_literals: true,
        ..search(&profiles, 2, 0)
    };
    assert_eq!(by_literals.run()[0], vec![2]);
}

/// Once a starting point has given a group, it gives none bigger.
#[test]
fn nothing_bigger_than_the_first_group_is_looked_for() {
    // From 0: {0, 1} is found first; {0, 2, 3} also covers, with three.
    let profiles = [
        profile(0, &[0, 1], &[]),
        profile(1, &[2, 3], &[]),
        profile(2, &[2], &[]),
        profile(3, &[3], &[]),
    ];
    let groups = search(&profiles, 4, 0).run();
    assert_eq!(groups[0], vec![0, 1]);
    assert!(!as_sets(&groups).contains(&BTreeSet::from([0, 2, 3])));
}

#[test]
fn a_starting_point_gives_at_most_its_share_of_groups() {
    // 0 with any of the other six covers both positives.
    let mut profiles = vec![profile(0, &[0], &[])];
    profiles.extend((1..7).map(|h| profile(h, &[1], &[])));
    let capped = Search {
        per_start: 2,
        ..search(&profiles, 2, 0)
    };
    let groups = capped.run();
    let from_first = groups.iter().filter(|group| group[0] == 0).count();
    assert_eq!(from_first, 2);
}

#[test]
fn the_effort_from_a_starting_point_is_capped() {
    let mut profiles = vec![profile(0, &[0], &[])];
    profiles.extend((1..7).map(|h| profile(h, &[1], &[])));
    let capped = Search {
        max_effort: 3,
        per_start: usize::MAX,
        ..search(&profiles, 2, 0)
    };
    let from_first = capped.run().iter().filter(|group| group[0] == 0).count();
    assert_eq!(from_first, 3);
}

/// Positives being left as noise count as covered from the start.
#[test]
fn dropped_positives_need_no_cover() {
    let profiles = [profile(0, &[0, 1], &[]), profile(1, &[0], &[])];
    // Nothing covers the third positive.
    assert!(search(&profiles, 3, 0).run().is_empty());
    let dropping = Search {
        dropped: Set::from_indices([2]),
        ..search(&profiles, 3, 0)
    };
    assert_eq!(dropping.run()[0], vec![0]);
}

/// A sub hypothesis is only a choice if it adds a positive.
#[test]
fn a_member_always_adds_a_positive() {
    let profiles = [
        profile(0, &[0, 1], &[]),
        profile(1, &[1], &[]),
        profile(2, &[2], &[]),
    ];
    let groups = search(&profiles, 3, 0).run();
    assert!(as_sets(&groups).contains(&BTreeSet::from([0, 2])));
    assert!(!as_sets(&groups).contains(&BTreeSet::from([0, 1, 2])));
}

/// A stream of numbers that is the same every run.
fn numbers() -> impl Iterator<Item = usize> {
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    std::iter::repeat_with(move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize
    })
}

/// Over many small sets of sub hypotheses, where every candidate is a
/// choice so nothing is cut off: every group found is a cover within
/// the bound, none is found twice, and one is found whenever any exists.
#[test]
fn small_searches_agree_with_trying_every_group() {
    let mut numbers = numbers();
    for case in 0..300 {
        let (n_pos, n_neg) = (2 + numbers.next().unwrap() % 4, 3);
        let neg_noise = numbers.next().unwrap() % 3;
        let profiles: Vec<HProfile<Set>> = (0..7)
            .map(|h| HProfile {
                h,
                n_clauses: 1,
                n_literals: 1,
                coverage: (numbers.next().unwrap() % (1 << n_pos)) as Set,
                neg_coverage: (numbers.next().unwrap() % (1 << n_neg)) as Set,
            })
            .collect();

        let groups = search(&profiles, n_pos, neg_noise).run();
        for group in &groups {
            let (pos, neg) = proves(&profiles, group);
            assert!(pos.is_full(n_pos), "case {case}: {group:?} is no cover");
            assert!(neg.count() <= neg_noise, "case {case}: {group:?} is over");
        }
        let sets = as_sets(&groups);
        let unique: BTreeSet<_> = sets.iter().cloned().collect();
        assert_eq!(sets.len(), unique.len(), "case {case}: {sets:?}");

        // Every subset of the seven, as the bits of a number.
        let exists = (1..1usize << profiles.len()).any(|subset| {
            let group: Group = (0..profiles.len())
                .filter(|i| subset & 1 << i != 0)
                .collect();
            let (pos, neg) = proves(&profiles, &group);
            pos.is_full(n_pos) && neg.count() <= neg_noise
        });
        assert_eq!(!groups.is_empty(), exists, "case {case}");
    }
}

fn hs(profiles: &[HProfile<Set>]) -> Vec<u32> {
    profiles.iter().map(|profile| profile.h).collect()
}

#[test]
fn of_the_same_positives_the_one_with_more_negatives_goes() {
    let profiles = [
        profile(0, &[0, 1], &[0, 1]),
        profile(1, &[0, 1], &[0]),
        profile(2, &[0, 1], &[1, 2]),
    ];
    // 0 proves every negative 1 does and more. 2 proves a negative 1
    // does not, but 1 proves one that 2 does not: neither goes.
    assert_eq!(hs(&undominated(&profiles, false)), vec![1, 2]);
}

#[test]
fn fewer_positives_with_fewer_negatives_stay() {
    let profiles = [
        profile(0, &[0, 1, 2], &[0]),
        profile(1, &[0, 1], &[]),
        profile(2, &[0], &[0]),
    ];
    // 1 covers less than 0 but proves no negative. 2 covers less than
    // 0 and proves no less.
    assert_eq!(hs(&undominated(&profiles, false)), vec![0, 1]);
}

#[test]
fn of_the_same_examples_the_smallest_stay() {
    let profiles = [
        sized(0, &[0], &[], 2, 2),
        sized(1, &[0], &[], 1, 5),
        sized(2, &[0], &[], 1, 3),
    ];
    // 1 and 2 are of a size, so both stay as alternatives.
    assert_eq!(hs(&undominated(&profiles, false)), vec![1, 2]);
    assert_eq!(hs(&undominated(&profiles, true)), vec![2]);
}

/// Size only decides between sub hypotheses proving the same examples.
#[test]
fn covering_more_betters_whatever_the_size() {
    let profiles = [sized(0, &[0, 1], &[], 3, 1), sized(1, &[0], &[], 1, 1)];
    assert_eq!(hs(&undominated(&profiles, false)), vec![0]);
}

/// With no negatives proved: the rule of the earlier filter.
#[test]
fn the_filter_matches_the_earlier_one_with_no_negatives() {
    let profiles = [
        sized(0, &[0, 1, 2], &[], 2, 1),
        sized(1, &[0, 1, 2], &[], 2, 1),
        sized(2, &[0, 1, 2], &[], 3, 1),
        sized(3, &[0, 1], &[], 1, 1),
        sized(4, &[3], &[], 4, 1),
        sized(5, &[3], &[], 4, 1),
    ];
    // 2 is bigger than 0 and 1 for the same; 3 covers less than them.
    assert_eq!(hs(&undominated(&profiles, false)), vec![0, 1, 4, 5]);
}

use super::{build_profiles, specialise};
use crate::top_set::test_helpers::fixture::fixture;
use crate::utils::BitFlag;
use crate::{top_set::pipeline::compile_examples, ParallelConfig};

/// Given `good(d)` and `bad(c)`: sub hypothesis 0 proves the positive
/// `p(d)`, 1 proves the negative `p(c)`, and 2 proves neither.
const CLAUSES: [(&str, &str); 3] = [("p", "good"), ("p", "bad"), ("q", "good")];

#[test]
fn profiles_record_positive_and_negative_coverage() {
    let mut fixture = fixture(&CLAUSES, &["p(c)"]);
    let pos_goals = compile_examples(
        &["p(d)".to_string()],
        &mut fixture.prog_heap,
        &fixture.symbols,
    )
    .unwrap();
    let ctx = fixture.ctx(ParallelConfig::default());

    // Every one is profiled, then split by the negatives it proves.
    let (top_set, over_general) = specialise(
        build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses"),
        0,
    );
    let seen = |profiles: &[super::HProfile]| -> Vec<(u32, bool, bool, usize)> {
        profiles
            .iter()
            .map(|profile| {
                (
                    profile.h,
                    profile.pos_coverage.get(0),
                    profile.neg_coverage.get(0),
                    profile.pos_coverage.count(),
                )
            })
            .collect()
    };
    assert_eq!(
        seen(&top_set),
        vec![(0, true, false, 1), (2, false, false, 0)]
    );
    assert_eq!(seen(&over_general), vec![(1, false, true, 0)]);
    assert!(top_set
        .iter()
        .all(|profile| profile.n_clauses == 1 && profile.n_literals == 1));
}

/// The same sub hypotheses profiled with sets of any width prove the
/// same examples.
#[test]
fn profiles_are_the_same_at_every_width() {
    use crate::utils::BitFlag;

    /// Hypothesis, positives and negatives proved, clauses, literals.
    type Seen = (u32, Vec<usize>, Vec<usize>, u8, u8);

    fn seen<B: BitFlag + Send>() -> Vec<Seen> {
        let mut fixture = fixture(&CLAUSES, &["p(c)"]);
        let pos_goals = compile_examples(
            &["p(d)".to_string()],
            &mut fixture.prog_heap,
            &fixture.symbols,
        )
        .unwrap();
        let ctx = fixture.ctx(ParallelConfig::default());
        let all: Vec<super::HProfile<B>> =
            build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses");
        let all: Vec<_> = all
            .iter()
            .map(|profile| {
                let (pos, neg) = (
                    profile.pos_coverage.indices(),
                    profile.neg_coverage.indices(),
                );
                (profile.h, pos, neg, profile.n_clauses, profile.n_literals)
            })
            .collect();
        // Already in hypothesis order.
        all
    }

    let expected = vec![
        (0, vec![0], vec![], 1, 1),
        (1, vec![], vec![0], 1, 1),
        (2, vec![], vec![], 1, 1),
    ];
    assert_eq!(seen::<u8>(), expected);
    assert_eq!(seen::<u64>(), expected);
    assert_eq!(seen::<u128>(), expected);
    assert_eq!(seen::<[u128; 8]>(), expected);
}

#[test]
fn counts_past_255_are_held_as_255() {
    assert_eq!(super::small_count(0, "clauses"), 0);
    assert_eq!(super::small_count(255, "clauses"), 255);
    assert_eq!(super::small_count(256, "clauses"), 255);
    assert_eq!(super::small_count(100_000, "literals"), 255);
}

/// A profile is as small as its sets allow.
#[test]
fn a_profile_is_sized_by_its_sets() {
    use super::HProfile;
    use std::mem::size_of;

    assert_eq!(size_of::<HProfile<u8>>(), 8);
    assert_eq!(size_of::<HProfile<u16>>(), 12);
    assert_eq!(size_of::<HProfile<u32>>(), 16);
    assert_eq!(size_of::<HProfile<u64>>(), 24);
    assert_eq!(size_of::<HProfile<u128>>(), 48);
    assert_eq!(size_of::<HProfile<[u128; 2]>>(), 80);
    assert_eq!(size_of::<HProfile<[u128; 4]>>(), 144);
    assert_eq!(size_of::<HProfile<[u128; 8]>>(), 272);
}

#[test]
#[should_panic(expected = "9 examples are more than the 8")]
fn more_examples_than_the_width_holds_are_refused() {
    let mut fixture = fixture(&CLAUSES, &["p(c)"]);
    let positives: Vec<String> = (0..9).map(|i| format!("p(d{i})")).collect();
    let pos_goals = compile_examples(&positives, &mut fixture.prog_heap, &fixture.symbols).unwrap();
    let ctx = fixture.ctx(ParallelConfig::default());
    let _: Vec<super::HProfile<u8>> =
        build_profiles(&pos_goals, &fixture.neg_goals, ctx, "sub hypotheses");
}

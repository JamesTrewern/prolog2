use std::{collections::BTreeSet, fmt::Debug};

use super::BitFlag;

/// The set a `BitFlag` should agree with.
type Model = BTreeSet<usize>;

fn model<B: BitFlag>(flags: &B) -> Model {
    flags.iter().collect()
}

/// Indices to test with: every one a `u8` holds, and for a wider set
/// those either side of each word boundary up to its capacity.
fn indices<B: BitFlag>() -> Vec<usize> {
    let mut indices: Vec<usize> = (0..8).collect();
    for boundary in [16, 32, 64, 128, 192, 256, 512, 1024] {
        indices.extend([boundary - 1, boundary]);
    }
    indices.retain(|&index| index < B::CAPACITY);
    indices
}

/// A stream of numbers that is the same every run.
fn numbers() -> impl Iterator<Item = usize> {
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    std::iter::repeat_with(move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize
    })
}

/// Every operation of `B` against the same operation on a [`Model`],
/// over sets made by a fixed run of sets and unsets.
fn agrees_with_the_model<B: BitFlag + Debug>() {
    let indices = indices::<B>();
    let mut numbers = numbers();
    let mut pick = |n: usize| numbers.next().unwrap() % n;

    let (mut a, mut b) = (B::empty(), B::empty());
    let (mut model_a, mut model_b) = (Model::new(), Model::new());
    assert!(a.is_empty() && a.count() == 0 && a.next_set(0).is_none());

    for _ in 0..400 {
        // Change one of the two sets by one index.
        let index = indices[pick(indices.len())];
        let (flags, model_flags) = match pick(2) {
            0 => (&mut a, &mut model_a),
            _ => (&mut b, &mut model_b),
        };
        if pick(3) == 0 {
            flags.unset(index);
            model_flags.remove(&index);
        } else {
            flags.set(index);
            model_flags.insert(index);
        }

        // Reading.
        assert_eq!(model(&a), model_a);
        assert_eq!(model(&b), model_b);
        assert_eq!(a.count(), model_a.len());
        assert_eq!(a.is_empty(), model_a.is_empty());
        for &index in &indices {
            assert_eq!(a.get(index), model_a.contains(&index), "get {index}");
            assert_eq!(
                a.next_set(index),
                model_a.range(index..).next().copied(),
                "next_set {index}"
            );
        }

        // Combining, as new sets and in place.
        let set = |model: Model| B::from_indices(model);
        assert_eq!(a.union(&b), set(&model_a | &model_b));
        assert_eq!(a.intersection(&b), set(&model_a & &model_b));
        assert_eq!(a.difference(&b), set(&model_a - &model_b));
        assert_eq!(a.difference_count(&b), (&model_a - &model_b).len());
        assert_eq!(a.is_subset(&b), model_a.is_subset(&model_b));
        assert_eq!(b.is_subset(&a), model_b.is_subset(&model_a));
        let mut in_place = a;
        in_place.union_with(&b);
        in_place.difference_with(&b);
        assert_eq!(in_place, set(&model_a - &model_b));

        // Equal sets are equal however they were made.
        assert_eq!(a, set(model_a.clone()));
        assert_eq!(a == b, model_a == model_b);
    }
}

#[test]
fn every_width_agrees_with_the_model() {
    agrees_with_the_model::<u8>();
    agrees_with_the_model::<u16>();
    agrees_with_the_model::<u32>();
    agrees_with_the_model::<u64>();
    agrees_with_the_model::<u128>();
    agrees_with_the_model::<[u8; 1]>();
    agrees_with_the_model::<[u64; 3]>();
    agrees_with_the_model::<[u128; 2]>();
    agrees_with_the_model::<[u128; 8]>();
}

/// `full(n)` is the indices `0..n` and nothing else, and `is_full(n)`
/// asks for exactly those, at every `n` the set can hold.
fn full_is_the_first_n<B: BitFlag + Debug>() {
    for n in 0..=B::CAPACITY {
        let full = B::full(n);
        assert_eq!(full.count(), n, "full({n})");
        assert_eq!(model(&full), (0..n).collect::<Model>());
        assert!(full.is_full(n));
        // A set with more than the first `n` is still full of them.
        assert!(B::full(B::CAPACITY).is_full(n));
        if n > 0 {
            assert!(!B::full(n - 1).is_full(n));
            let mut missing_one = full;
            missing_one.unset(n / 2);
            assert!(!missing_one.is_full(n));
        }
    }
    // More than it can hold is never all there.
    assert!(!B::full(B::CAPACITY).is_full(B::CAPACITY + 1));
}

#[test]
fn full_is_the_first_n_at_every_width() {
    full_is_the_first_n::<u8>();
    full_is_the_first_n::<u16>();
    full_is_the_first_n::<u32>();
    full_is_the_first_n::<u64>();
    full_is_the_first_n::<u128>();
    full_is_the_first_n::<[u8; 1]>();
    full_is_the_first_n::<[u64; 3]>();
    full_is_the_first_n::<[u128; 2]>();
    full_is_the_first_n::<[u128; 8]>();
}

#[test]
fn compacting_closes_the_gaps_left_by_the_removed() {
    let set = u16::from_indices([0, 2, 3, 7, 9]);
    let removed = u16::from_indices([1, 3, 8]);
    assert_eq!(set.compacted(&removed).indices(), vec![0, 1, 5, 6]);
    assert_eq!(set.compacted(&u16::empty()), set);

    // An index moves down across words.
    let set = <[u8; 2]>::from_indices([7, 8, 15]);
    let removed = <[u8; 2]>::from_indices([0, 8]);
    assert_eq!(set.compacted(&removed).indices(), vec![6, 13]);
}

#[test]
fn a_set_holds_as_many_indices_as_it_has_bits() {
    assert_eq!(<u8 as BitFlag>::CAPACITY, 8);
    assert_eq!(<u128 as BitFlag>::CAPACITY, 128);
    assert_eq!(<[u64; 3] as BitFlag>::CAPACITY, 192);
    assert_eq!(<[u128; 8] as BitFlag>::CAPACITY, 1024);

    // The top bit is an index like any other.
    let mut flags = 0u8;
    BitFlag::set(&mut flags, 7);
    assert_eq!(flags, 0b1000_0000);
    assert_eq!(flags.next_set(0), Some(7));

    // Past the capacity nothing is in the set, and nothing is found.
    assert!(!BitFlag::get(&u8::MAX, 8));
    assert_eq!(u8::MAX.next_set(8), None);
    let mut unchanged = u8::MAX;
    unchanged.unset(8);
    assert_eq!(unchanged, u8::MAX);
}

/// An index is held in the word it falls in, lowest words first.
#[test]
fn an_array_holds_an_index_in_the_word_it_falls_in() {
    let flags = <[u64; 3]>::from_indices([0, 63, 64, 191]);
    assert_eq!(flags, [1 | 1 << 63, 1, 1 << 63]);
    assert_eq!(flags.iter().collect::<Vec<_>>(), vec![0, 63, 64, 191]);

    // One word in an array is the word.
    assert_eq!(
        <[u64; 1]>::from_indices([5, 40])[0],
        u64::from_indices([5, 40])
    );
}

#[test]
#[should_panic(expected = "index 8 is past the 8")]
fn setting_past_an_integers_capacity_panics() {
    let mut flags = 0u8;
    BitFlag::set(&mut flags, 8);
}

#[test]
#[should_panic(expected = "index 256 is past the 256")]
fn setting_past_an_arrays_capacity_panics() {
    let mut flags = [0u128; 2];
    flags.set(256);
}

#[test]
#[should_panic(expected = "9 indices are more than the 8")]
fn filling_past_the_capacity_panics() {
    let _ = <u8 as BitFlag>::full(9);
}

use super::BitTable;

/// The cells of a table, as `(row, column)`.
fn cells<T: BitTable>(table: &T) -> BTreeSet<(usize, usize)> {
    table.iter().map(|i| (i / T::SIDE, i % T::SIDE)).collect()
}

/// Whether no row and no column of `cells` has two.
fn one_a_line(cells: &BTreeSet<(usize, usize)>) -> bool {
    cells
        .iter()
        .all(|a| cells.iter().all(|b| a == b || (a.0 != b.0 && a.1 != b.1)))
}

fn table_agrees_with_its_cells<T: BitTable + Debug>() {
    assert_eq!(T::SIDE * T::SIDE, T::CAPACITY);
    let side = T::SIDE;
    for line in 0..side {
        assert_eq!(
            cells(&T::row(line)),
            (0..side).map(|column| (line, column)).collect()
        );
        assert_eq!(
            cells(&T::column(line)),
            (0..side).map(|row| (row, line)).collect()
        );
    }

    let mut numbers = numbers();
    let mut pick = |n: usize| numbers.next().unwrap() % n;
    for _ in 0..200 {
        // Two tables of a few cells each, one a line or not.
        let mut tables = [T::empty(), T::empty()];
        for table in &mut tables {
            for _ in 0..pick(side + 1) {
                table.set_cell(pick(side), pick(side));
            }
        }
        let [table, other] = tables;
        let (model, other_model) = (cells(&table), cells(&other));

        let (row, column) = (pick(side), pick(side));
        assert_eq!(table.get_cell(row, column), model.contains(&(row, column)));
        assert_eq!(
            cells(&table.transposed()),
            model.iter().map(|&(row, column)| (column, row)).collect(),
            "{table:?} transposed"
        );
        let line: BTreeSet<usize> = table.line(row).iter().collect();
        assert_eq!(
            line,
            model
                .iter()
                .filter(|cell| cell.0 == row)
                .map(|cell| cell.1)
                .collect()
        );
        let mut added = other;
        added.add_line(row, table.line(row));
        let mut added_model = other_model.clone();
        added_model.extend(line.iter().map(|&column| (row, column)));
        assert_eq!(cells(&added), added_model);
        assert_eq!(
            table.column_in(row),
            model.iter().find(|cell| cell.0 == row).map(|cell| cell.1)
        );

        let mut with_cell = model.clone();
        with_cell.insert((row, column));
        let fits = !model
            .iter()
            .any(|&cell| cell != (row, column) && (cell.0 == row || cell.1 == column));
        assert_eq!(
            table.with_cell(row, column).map(|table| cells(&table)),
            fits.then_some(with_cell),
            "{table:?} with ({row}, {column})"
        );

        // `joined` is asked of tables that are one a line themselves.
        if one_a_line(&model) && one_a_line(&other_model) {
            let union: BTreeSet<_> = model.union(&other_model).copied().collect();
            assert_eq!(
                table.joined(&other).map(|table| cells(&table)),
                one_a_line(&union).then_some(union),
                "{table:?} joined with {other:?}"
            );
        }
    }
    assert!(!T::empty().get_cell(side, 0) && !T::empty().get_cell(0, side));
}

#[test]
fn every_table_agrees_with_its_cells() {
    table_agrees_with_its_cells::<u16>();
    table_agrees_with_its_cells::<[u8; 8]>();
    table_agrees_with_its_cells::<[u16; 16]>();
}

#[test]
#[should_panic(expected = "cell (4, 0) is outside a table of side 4")]
fn setting_a_cell_outside_the_table_panics() {
    0_u16.set_cell(4, 0);
}

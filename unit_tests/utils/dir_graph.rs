use super::DirGraph;
use crate::utils::{BitFlag, BitTable};

/// Up to 4 nodes.
type DirGraph4 = DirGraph<u16>;
/// Up to 8 nodes.
type DirGraph8 = DirGraph<[u8; 8]>;
/// Up to 16 nodes.
type DirGraph16 = DirGraph<[u16; 16]>;

/// What only the tests need of a graph, and a debug printer.
impl<T: BitTable> DirGraph<T> {
    /// A graph of the edges in each row, a node a row.
    fn from_edges<const N: usize>(edge_rows: [T::Line; N]) -> Self {
        let mut graph = Self::new(N);
        for (from, row) in edge_rows.into_iter().enumerate() {
            graph.edges.add_line(from, row);
        }
        graph
    }

    /// One set of nodes per group bound together by cycles, with the edges
    /// between the groups. `None` if no node is on a cycle.
    fn cyclic_groups(&self) -> Option<(Self, Self)> {
        let groups = self.groups()?;
        let (mut members, mut edges) = (Self::new(groups.len()), Self::new(groups.len()));
        for (from, group) in groups.iter().enumerate() {
            members.edges.add_line(from, group.members);
            for (to, other) in groups.iter().enumerate() {
                if from != to && group.reach.get(other.representative) {
                    edges.add_edge(from, to);
                }
            }
        }
        Some((members, edges))
    }

    fn print_table(&self) {
        println!("{:-<1$}", "", self.size * 2 + 1);
        for from in 0..self.size {
            let row: String = (0..self.size)
                .map(|to| {
                    if self.edges.get_cell(from, to) {
                        "1|"
                    } else {
                        "0|"
                    }
                })
                .collect();
            println!("|{row}");
        }
        println!("{:-<1$}", "", self.size * 2 + 1);
    }
}

#[test]
fn cycle_groups_graph16() {
    let mut g = DirGraph16::new(4);
    g.add_edge(0, 1); // a -> b
    g.add_edge(1, 2); // b -> c
    g.add_edge(2, 3); // c -> d
    g.add_edge(3, 1); // d -> b
    let (groups, new_edges) = g.cyclic_groups().unwrap();
    assert_eq!(groups, DirGraph16::from_edges([0b0001, 0b1110])); // {a}, {b, c, d}
    assert_eq!(new_edges, DirGraph16::from_edges([0b10, 0b00]));

    let mut g = DirGraph16::new(4);
    g.add_edge(0, 2); // a -> c
    g.add_edge(1, 3); // b -> d
    g.add_edge(2, 0); // c -> a
    g.add_edge(3, 1); // d -> b
    let (groups, new_edges) = g.cyclic_groups().unwrap();
    assert_eq!(groups, DirGraph16::from_edges([0b0101, 0b1010])); // {a, c}, {b, d}
    assert_eq!(new_edges, DirGraph16::from_edges([0b00, 0b00]));

    let mut g = DirGraph16::new(4);
    g.add_edge(0, 1); // a -> b
    g.add_edge(1, 2); // b -> c
    assert_eq!(g.cyclic_groups(), None);
}

#[test]
fn group_sccs_16_across_halves() {
    let mut g = DirGraph16::new(12);
    g.add_edge(1, 9); // cycle {1, 9, 10}
    g.add_edge(9, 10);
    g.add_edge(10, 1);
    g.add_edge(3, 11); // cycle {3, 11}
    g.add_edge(11, 3);
    g.add_edge(0, 1);
    g.add_edge(10, 3);

    let (groups, new_edges) = g.cyclic_groups().unwrap();

    let ex_groups = DirGraph16::from_edges([
        1 << 0,
        1 << 1 | 1 << 9 | 1 << 10,
        1 << 2,
        1 << 3 | 1 << 11,
        1 << 4,
        1 << 5,
        1 << 6,
        1 << 7,
        1 << 8,
    ]);
    let exp_new_edges = DirGraph16::from_edges([0b1010, 0b1000, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(groups, ex_groups);
    assert_eq!(new_edges, exp_new_edges);
}

#[test]
fn graph16_matches_graph8() {
    let mut s: u64 = 0x9E3779B97F4A7C15;
    let mut rnd = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for _ in 0..10_000 {
        let n = (rnd() % 8 + 1) as usize;
        let (mut g8, mut g16) = (DirGraph8::new(n), DirGraph16::new(n));
        for from in 0..n {
            for to in 0..n {
                if rnd() % 4 == 0 {
                    g8.add_edge(from, to);
                    g16.add_edge(from, to);
                }
            }
        }
        let widen = |g: DirGraph8| DirGraph16 {
            size: g.size,
            edges: std::array::from_fn(|i| if i < 8 { g.edges[i] as u16 } else { 0 }),
        };
        let expected = g8.cyclic_groups().map(|(gr, ne)| (widen(gr), widen(ne)));
        assert_eq!(g16.cyclic_groups(), expected);
    }
}

#[test]
fn cycle_groups_graph8() {
    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= 1 << 1; // a -> b
    g.edges[1] |= 1 << 2; // b -> c
    g.edges[2] |= 1 << 3; // c -> d
    g.edges[3] |= 1 << 1; // d -> b
    let expected = DirGraph8::from_edges([0b0001, 0b1110]);
    assert_eq!(g.cyclic_groups().unwrap().0, expected); // {b, c, d}

    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= 1 << 2; // a -> c
    g.edges[1] |= 1 << 3; // b -> d
    g.edges[2] |= 1; // c -> a
    g.edges[3] |= 1 << 1; // d -> b
    let expected = DirGraph8::from_edges([0b0101, 0b1010]);
    assert_eq!(g.cyclic_groups().unwrap().0, expected); // {b, c, d}

    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= 1 << 2; // a -> c
    g.edges[1] |= 1; // b -> a
    g.edges[2] |= 1 << 3; // c -> d
    g.edges[3] |= 1; // d -> a
    let expected = DirGraph8::from_edges([0b1101, 0b0010]);
    assert_eq!(g.cyclic_groups().unwrap().0, expected); // {b, c, d}

    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= 1 << 2; // a -> c
    g.edges[1] |= 1; // b -> a
    g.edges[2] |= 1 << 3; // c -> d
    g.edges[3] |= 1; // d -> a
    let expected = DirGraph8::from_edges([0b1101, 0b0010]);
    assert_eq!(g.cyclic_groups().unwrap().0, expected); // {b, c, d}
}

#[test]
fn group_sccs_8() {
    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= (1 << 2) | (1 << 1); // a -> {b,c}
    g.edges[1] |= 1; // b -> a
    g.edges[2] |= 1 << 3; // c -> d
    g.edges[3] |= 1 << 2; // d -> c

    let Some((groups, new_edges)) = g.cyclic_groups() else {
        panic!()
    };

    new_edges.print_table();

    let ex_groups = DirGraph8::from_edges([0b0011, 0b1100]);
    let exp_new_edges = DirGraph8::from_edges([0b10, 0b00]);

    assert_eq!(groups, ex_groups); // {b, c, d}
    assert_eq!(new_edges, exp_new_edges);
}

/// The 16-node ordering must agree with the 8-node one: dependencies
/// before dependents, with each cycle collapsed into a single group.
#[test]
fn group_order_sccs_16_matches_graph8() {
    let mut g8 = DirGraph8 {
        size: 5,
        edges: [0; 8],
    };
    g8.edges[0] |= 1 << 1; // a -> b
    g8.edges[1] |= 1; // b -> a
    g8.edges[2] |= (1 << 3) | (1 << 1); // c -> d,b
    g8.edges[3] |= 1 << 2; // d -> c
    g8.edges[4] |= 1 << 3; // e -> c

    let mut g16 = DirGraph16::new(5);
    for (from, row) in g8.edges[..5].iter().enumerate() {
        for to in 0..5 {
            if row & 1 << to != 0 {
                g16.add_edge(from, to);
            }
        }
    }

    let g8_groups = g8.ordered_cyclic_groups().expect("graph has cycles");
    let g16_groups = g16.ordered_cyclic_groups().expect("graph has cycles");

    let widened: Vec<u16> = g8_groups.iter().map(|&g| g as u16).collect();
    assert_eq!(g16_groups[..], widened[..]);
    assert_eq!(g16_groups[..], [0b0011, 0b1100, 0b10000]);
}

/// A chain wider than 8 nodes, which only the 16-node graph can hold.
/// Node i depends on node i+1, so the order is the chain reversed.
#[test]
fn group_order_sccs_16_beyond_eight_nodes() {
    let mut g = DirGraph16::new(12);
    for i in 0..11 {
        g.add_edge(i, i + 1);
    }
    // Make the far end recursive so the cyclic path is the one taken.
    g.add_edge(11, 11);

    let groups = g.ordered_cyclic_groups().expect("the self edge is a cycle");
    assert_eq!(groups.len(), 12);

    let order: Vec<u32> = groups.iter().map(|g| g.trailing_zeros()).collect();
    assert_eq!(order, (0..12).rev().collect::<Vec<u32>>());
}

/// With no cycles the 16-node graph falls back to `order`, which must
/// also put dependencies first.
#[test]
fn order_16_is_dependencies_first() {
    let mut g = DirGraph16::new(10);
    for i in 0..9 {
        g.add_edge(i, i + 1);
    }

    assert!(
        g.ordered_cyclic_groups().is_none(),
        "an acyclic graph has no groups"
    );
    assert_eq!(g.order()[..10], [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
}

#[test]
fn group_order_sccs_8() {
    let mut g = DirGraph8 {
        size: 4,
        edges: [0; 8],
    };
    g.edges[0] |= (1 << 2) | (1 << 1); // a -> {b,c}
    g.edges[1] |= 1; // b -> a
    g.edges[2] |= 1 << 3; // c -> d
    g.edges[3] |= 1 << 2; // d -> c

    let Some(groups) = g.ordered_cyclic_groups() else {
        panic!()
    };
    // {c,d} depends on nothing, {a,b} depends on it, so {c,d} comes first.
    assert_eq!(groups[..], [0b1100, 0b0011]);

    let mut g = DirGraph8 {
        size: 5,
        edges: [0; 8],
    };
    g.edges[0] |= 1 << 1; // a -> b
    g.edges[1] |= 1; // b -> a
    g.edges[2] |= (1 << 3) | (1 << 1); // c -> d,b
    g.edges[3] |= 1 << 2; // d -> c
    g.edges[4] |= 1 << 3; // e -> c

    g.print_table();

    let Some(groups) = g.ordered_cyclic_groups() else {
        panic!()
    };
    // e depends on {c,d}, which depends on {a,b}: dependencies first.
    assert_eq!(groups[..], [0b0011, 0b1100, 0b10000]);
}

/// The 4-node graph against the 8-node one, on every operation.
#[test]
fn graph4_matches_graph8() {
    let mut s: u64 = 0x9E3779B97F4A7C15;
    let mut rnd = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for _ in 0..10_000 {
        let n = (rnd() % 4 + 1) as usize;
        let (mut g4, mut g8) = (DirGraph4::new(n), DirGraph8::new(n));
        for from in 0..n {
            for to in 0..n {
                if rnd() % 4 == 0 {
                    g4.add_edge(from, to);
                    g8.add_edge(from, to);
                }
            }
        }
        let rows = |g: &DirGraph4| -> Vec<u8> { (0..g.size).map(|i| g.edges.line(i)).collect() };
        assert_eq!(
            g4.cyclic_groups().map(|(gr, ne)| (rows(&gr), rows(&ne))),
            g8.cyclic_groups()
                .map(|(gr, ne)| (gr.edges[..gr.size].to_vec(), ne.edges[..ne.size].to_vec()))
        );
        assert_eq!(g4.ordered_cyclic_groups(), g8.ordered_cyclic_groups());
        assert_eq!(g4.order(), g8.order());
    }
}

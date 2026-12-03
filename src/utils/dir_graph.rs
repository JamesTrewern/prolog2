use smallvec::SmallVec;

use super::bitflag::{BitFlag, BitTable};

/// A directed graph of up to [`BitTable::SIDE`] nodes: cell `(from, to)`
/// of `edges` is an edge.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct DirGraph<T> {
    pub size: usize,
    edges: T,
}

/// Up to 4 nodes.
#[cfg(test)]
pub(crate) type DirGraph4 = DirGraph<u16>;
/// Up to 8 nodes.
#[cfg(test)]
pub(crate) type DirGraph8 = DirGraph<[u8; 8]>;
/// Up to 16 nodes.
#[cfg(test)]
pub(crate) type DirGraph16 = DirGraph<[u16; 16]>;

/// A set of nodes, or one for each of several groups of them.
pub(crate) type Nodes<T> = SmallVec<[<T as BitTable>::Line; 16]>;

impl<T: BitTable> DirGraph<T> {
    /// A graph of the edges in each row, a node a row.
    #[cfg(test)]
    fn from_edges<const N: usize>(edge_rows: [T::Line; N]) -> Self {
        let mut graph = Self::new(N);
        for (from, row) in edge_rows.into_iter().enumerate() {
            graph.edges.add_line(from, row);
        }
        graph
    }

    /// A graph of `size` nodes and no edges.
    ///
    /// # Panics
    ///
    /// If `size` is more nodes than the table has rows.
    pub(crate) fn new(size: usize) -> Self {
        assert!(size <= T::SIDE, "can't have more than {} nodes", T::SIDE);
        Self {
            size,
            edges: T::empty(),
        }
    }

    pub(crate) fn add_edge(&mut self, from: usize, to: usize) {
        self.edges.set_cell(from, to);
    }

    /// Cell `(from, to)` for every node `to` that `from` reaches by one
    /// edge or more.
    fn closure(&self) -> T {
        let mut reach = self.edges;
        for k in 0..self.size {
            let from_k = reach.line(k);
            for i in 0..self.size {
                if reach.get_cell(i, k) {
                    reach.add_line(i, from_k);
                }
            }
        }
        reach
    }

    /// The groups of nodes bound together by cycles, a node on no cycle
    /// being a group of its own, with each group's representative (its
    /// lowest node) and the nodes that one reaches. `None` if no node is on
    /// a cycle.
    fn groups(&self) -> Option<SmallVec<[Group<T>; 16]>> {
        let reach = self.closure();
        if !(0..self.size).any(|node| reach.get_cell(node, node)) {
            return None;
        }
        let reached_by = reach.transposed();

        let mut assigned = T::Line::empty();
        let mut groups = SmallVec::new();
        for node in 0..self.size {
            if assigned.get(node) {
                continue;
            }
            // Those it reaches that reach it back, and itself.
            let mut members = reach.line(node).intersection(&reached_by.line(node));
            members.set(node);
            assigned.union_with(&members);
            groups.push(Group {
                members,
                representative: node,
                reach: reach.line(node),
            });
        }
        Some(groups)
    }

    /// One set of nodes per group bound together by cycles, with the edges
    /// between the groups. `None` if no node is on a cycle.
    #[cfg(test)]
    pub(crate) fn cyclic_groups(&self) -> Option<(Self, Self)> {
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

    /// One set of nodes per group bound together by cycles, or `None` if
    /// no node is on a cycle.
    ///
    /// Fewest dependencies first, matching [`Self::order`]. Callers rely on
    /// a node appearing after everything it points at: the predicate
    /// definition table inserts definitions in this order so that a body
    /// predicate variable is already bound to a coined constant by the time
    /// the definition referring to it is inserted.
    pub(crate) fn ordered_cyclic_groups(&self) -> Option<Nodes<T>> {
        let mut groups = self.groups()?;
        let mut representatives = T::Line::empty();
        for group in &groups {
            representatives.set(group.representative);
        }
        // The groups a group reaches, other than itself.
        groups.sort_unstable_by_key(|group| {
            let mut others = group.reach.intersection(&representatives);
            others.unset(group.representative);
            others.count()
        });
        Some(groups.iter().map(|group| group.members).collect())
    }

    /// The nodes, each after every node it reaches. Only for a graph with
    /// no cycles.
    pub(crate) fn order(&self) -> SmallVec<[usize; 16]> {
        let reach = self.closure();
        let mut order: SmallVec<[usize; 16]> = (0..self.size).collect();
        order.sort_by_key(|&node| reach.line(node).count());
        order
    }

    #[cfg(test)]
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

/// Nodes bound together by cycles, or one node on none.
struct Group<T: BitTable> {
    members: T::Line,
    /// The lowest member.
    representative: usize,
    /// Every node the representative reaches, and so every member does.
    reach: T::Line,
}

#[cfg(test)]
#[path = "../../unit_tests/utils/dir_graph.rs"]
mod tests;

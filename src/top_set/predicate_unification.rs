use crate::app::SymbolDB;
use crate::term_utils::*;
use std::{
    cmp::Ordering::{self, *},
    collections::{HashMap, HashSet},
    ops::{Deref, DerefMut},
};

use smallvec::SmallVec;

use crate::bindings::{
    VarBind::{self, Addr, VarId},
    VarReg,
};
use crate::{
    heap::{Heap, QueryHeap, Tag::*},
    hypothesis::{MetaSub, MetaSubGroup, MetaSubTrait, PackedMetaSub, PackedMetaSubGroups},
    program::PredicateTable,
    utils::{BitFlag, BitTable, DirGraph},
    PRED_DEF_DEFAULT_SIZE,
};

/// Most invented predicates one sub hypothesis can define.
///
/// Set by the widest dependency graph available
/// ([`DirGraph`] over `[u16; 16]`). A hypothesis cannot invent
/// more predicates than it has clauses, so bounding `max_clause` by this
/// bounds the number of clause sets too.
pub(super) const MAX_PRED_DEFS: usize = 16;

#[derive(Debug)]
pub(crate) struct PredDef {
    /// Sorted by `clause_idx`.
    pub meta_subs: SmallVec<[MetaSub; PRED_DEF_DEFAULT_SIZE]>,
}

impl Deref for PredDef {
    type Target = [MetaSub];
    fn deref(&self) -> &Self::Target {
        &self.meta_subs
    }
}
impl DerefMut for PredDef {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.meta_subs
    }
}

impl PredDef {
    /// Take clauses to form new predicate definition (orders clauses)
    pub(super) fn new(mut meta_subs: SmallVec<[MetaSub; PRED_DEF_DEFAULT_SIZE]>) -> Self {
        meta_subs.sort_by_key(|meta_sub| meta_sub.clause_idx);
        Self { meta_subs }
    }

    /// Ground every substitution in this definition, coining a fresh constant
    /// for the predicate it defines.
    ///
    /// Only the first substitution of each `MetaSub` can need a new constant.
    /// That position is the functor of the clause head -- the predicate this
    /// definition defines -- and it is the only variable the definition itself
    /// introduces. Every other position is a body predicate, and a definition
    /// is only inserted once the definitions it depends on are already in the
    /// table (see [`Self::extract_pred_defs_from_h`], which orders them), so
    /// by now those are bound to the constants coined for *their* heads.
    ///
    /// Body positions are still rewritten from `Var` to the address they
    /// dereference to. Leaving them as variable registers would strand them:
    /// the merge loop resets its variable window after each worker result, so
    /// a stored `Var` would later read back unbound and unify with anything.
    ///
    /// An unbound body position means a definition reached the table before
    /// the one it depends on, which the debug assertion below reports rather
    /// than papering over by coining a constant for a predicate that already
    /// has one.
    pub(super) fn make_const(&mut self, heap: &mut impl Heap, symbols: &SymbolDB) {
        // Heads first, across every clause. A mutually recursive group is
        // collected into a single definition, so one clause's body predicate
        // may be the head of a *later* clause in this same definition; coining
        // clause by clause would meet that body before its head.
        for meta_sub in self.iter_mut() {
            let Some(head) = meta_sub.bindings.first_mut() else {
                continue;
            };
            if let Some(VarId(var_id)) = head.get_bind() {
                match heap.var_deref(var_id) {
                    // Already coined -- by an earlier clause of this same
                    // definition, or by unification against the table.
                    bound @ Addr(_) => *head = bound.into(),
                    VarId(var_id) => {
                        let pred_symbol = symbols.next_inv();
                        let addr = heap.heap_push((Con, pred_symbol));
                        heap.bind(var_id, Addr(addr));
                        *head = Addr(addr).into();
                    }
                }
            }
        }

        for meta_sub in self.iter_mut() {
            for var_reg in meta_sub.bindings.iter_mut().skip(1) {
                if let Some(VarId(var_id)) = var_reg.get_bind() {
                    let bound = heap.var_deref(var_id);
                    debug_assert!(
                        matches!(bound, Addr(_)),
                        "body predicate variable {var_id} is still unbound while grounding the \
                         definition that uses it: it is neither defined by this definition nor \
                         already in the table, so the two were inserted in the wrong order"
                    );
                    *var_reg = bound.into();
                }
            }
        }
    }

    /// Lift the clauses that define an invented predicate out of a
    /// hypothesis into dependency-ordered definitions, leaving the rest of
    /// the hypothesis behind in `meta_subs`.
    ///
    /// Works from the substitutions alone: each meta clause records which of
    /// its meta variables are in predicate positions, so a clause defines an
    /// invented predicate when its head predicate is still a variable, and
    /// depends on the body predicates that are. `heap` is the heap the
    /// substitutions' variables live on.
    pub(crate) fn extract_pred_defs_from_h(
        meta_subs: &mut Vec<MetaSub>,
        predicate_table: &PredicateTable,
        heap: &impl Heap,
    ) -> Vec<Self> {
        /// The predicate variable a substitution names, if it still names one.
        fn pred_var(meta_sub: &MetaSub, sub_idx: usize, heap: &impl Heap) -> Option<usize> {
            match meta_sub.bindings.get(sub_idx)?.get_bind()? {
                VarId(var_id) => match heap.var_deref(var_id) {
                    VarId(var_id) => Some(var_id),
                    Addr(_) => None,
                },
                Addr(_) => None,
            }
        }

        let mut clause_sets: Vec<SmallVec<[MetaSub; PRED_DEF_DEFAULT_SIZE]>> =
            Vec::with_capacity(meta_subs.len());
        let mut var_preds = Vec::with_capacity(meta_subs.len());
        let mut dependencies: Vec<HashSet<usize>> = Vec::with_capacity(meta_subs.len());

        for idx in (0..meta_subs.len()).rev() {
            let meta_clause = meta_subs[idx].template(predicate_table);
            let Some(var_id) = meta_clause
                .head_pred_sub_index()
                .and_then(|head_idx| pred_var(&meta_subs[idx], head_idx, heap))
            else {
                continue;
            };

            let body_var_preds = meta_clause
                .body_pred_sub_indices()
                .filter_map(|sub_idx| pred_var(&meta_subs[idx], sub_idx, heap));
            let def_index = match var_preds.iter().position(|var_pred| *var_pred == var_id) {
                Some(def_index) => def_index,
                None => {
                    var_preds.push(var_id);
                    dependencies.push(HashSet::new());
                    clause_sets.push(SmallVec::new());
                    var_preds.len() - 1
                }
            };
            dependencies[def_index].extend(body_var_preds);
            clause_sets[def_index].push(meta_subs.remove(idx));
        }

        // Each clause set is one invented predicate, so there are never more
        // of them than there are clauses in the hypothesis, and `learn`
        // refuses a `max_clause` above `MAX_PRED_DEFS`.
        let node_of = |dep: usize| {
            var_preds
                .iter()
                .position(|var_pred| *var_pred == dep)
                .expect("every body predicate variable also heads a clause set")
        };

        let groups: Vec<u64> = match clause_sets.len() {
            0..=4 => definition_groups::<u16>(&dependencies, node_of),
            5..=8 => definition_groups::<[u8; 8]>(&dependencies, node_of),
            n if n <= MAX_PRED_DEFS => definition_groups::<[u16; 16]>(&dependencies, node_of),
            n => unreachable!(
                "{n} invented predicates in one sub hypothesis exceeds the {MAX_PRED_DEFS} \
                 the dependency graph can hold; a hypothesis cannot have more invented \
                 predicates than clauses, and max_clause is checked against this limit \
                 before the search starts"
            ),
        };

        // A group is a set of mutually dependent predicates, which have to be
        // defined together; the acyclic path above hands back one singleton
        // per predicate so both cases assemble the same way.
        groups
            .into_iter()
            .map(|group| {
                let mut meta_subs: SmallVec<[MetaSub; PRED_DEF_DEFAULT_SIZE]> = SmallVec::new();
                for (i, clause_set) in clause_sets.iter_mut().enumerate() {
                    if group & 1 << i != 0 {
                        meta_subs.extend(clause_set.drain(..));
                    }
                }
                PredDef::new(meta_subs)
            })
            .collect()
    }
}

/// The clause sets to define together, as a mask of their indices each,
/// dependencies first: the mutually dependent as one group, the rest
/// singly. `dependencies` holds the predicate variables each clause set
/// calls, which `node_of` maps to the clause set they head. `T` is the
/// table the graph is held in, wide enough for a node per clause set.
fn definition_groups<T: BitTable>(
    dependencies: &[HashSet<usize>],
    node_of: impl Fn(usize) -> usize,
) -> Vec<u64> {
    let mut graph = DirGraph::<T>::new(dependencies.len());
    for (i, deps) in dependencies.iter().enumerate() {
        for &dep in deps {
            graph.add_edge(i, node_of(dep));
        }
    }
    match graph.ordered_cyclic_groups() {
        Some(groups) => groups
            .iter()
            .map(|group| group.iter().fold(0, |mask, node| mask | 1 << node))
            .collect(),
        None => graph.order().iter().map(|&node| 1 << node).collect(),
    }
}

/// What a substitution currently stands for: an address, or a variable that
/// is still unbound.
fn resolve(var_reg: VarReg, heap: &QueryHeap) -> VarBind {
    if var_reg.var() {
        heap.var_deref(var_reg.value())
    } else {
        Addr(var_reg.value())
    }
}

/// The symmetries of the meta clause at `clause_idx` of the clause arena:
/// see [`Clause::symmetries`](crate::program::Clause::symmetries).
fn symmetries(predicate_table: &PredicateTable, clause_idx: usize) -> impl Iterator<Item = &[u8]> {
    predicate_table
        .clause_at(clause_idx)
        .into_iter()
        .flat_map(|clause| clause.symmetries())
}

/// Reorder the bindings of a clause of the meta clause at `clause_idx` to
/// the least, by `key`, of its reorderings under that meta clause's
/// symmetries. Two substitutions that give the same clause with its body
/// in another order come out the same.
pub(super) fn least_reordering<T: Copy, K: Ord>(
    bindings: &mut [T],
    key: impl Fn(T) -> K,
    predicate_table: &PredicateTable,
    clause_idx: usize,
) {
    let mut written: SmallVec<[T; 8]> = SmallVec::new();
    for symmetry in symmetries(predicate_table, clause_idx) {
        if written.is_empty() {
            written.extend_from_slice(bindings);
        }
        debug_assert_eq!(symmetry.len(), written.len());
        let reordered = symmetry.iter().map(|&slot| written[slot as usize]);
        if reordered
            .clone()
            .map(&key)
            .lt(bindings.iter().copied().map(&key))
        {
            for (binding, reordered) in bindings.iter_mut().zip(reordered) {
                *binding = reordered;
            }
        }
    }
}

/// What [`PredDefLike::unify`] works from: the predicates each definition
/// defines, and for each clause of the incoming definition (row) and of
/// the stored one (column), the head bindings that make the two the same
/// clause.
///
/// A set of head bindings is a [`BitTable`] `G`. Cell `(i, j)` says that the
/// variable heading group `i` of the incoming definition's clauses is the
/// constant heading group `j` of the stored definition's. It never has two
/// cells in one row or one column: a predicate is one predicate.
struct Pairings<G> {
    /// Clauses in each definition.
    count: usize,
    /// The variable heading each group of the incoming definition's clauses.
    incoming_heads: SmallVec<[usize; 4]>,
    /// The address of the constant heading each group of the stored
    /// definition's clauses.
    stored_heads: SmallVec<[usize; 4]>,
    /// Row by row, the bindings each pairing needs. Empty for clauses that
    /// cannot be paired: a pairing always binds the incoming clause's head.
    /// [`Self::branches`] for a pairing that can be made under more than
    /// one set of bindings, which are then in `branches`.
    table: SmallVec<[G; 16]>,
    /// `(cell, bindings)` for each way of making a pairing that has several.
    /// Only a meta clause with a symmetry between body literals that name
    /// the definition's own predicates gives a pairing more than one.
    branches: SmallVec<[(u16, G); 4]>,
}

impl<G: BitTable> Pairings<G> {
    /// In a cell of the table: look in `branches`. Not a set of bindings,
    /// which has one cell a row at most.
    fn branches() -> G {
        G::full(G::CAPACITY)
    }

    /// Group the clauses of each definition by head and fill the table, or
    /// `None` if the definitions cannot unify whatever the pairing.
    fn new<S: PredDefLike + ?Sized, I: PredDefLike>(
        stored: &S,
        incoming: &I,
        predicate_table: &PredicateTable,
        heap: &QueryHeap,
    ) -> Option<Self> {
        let count = stored.clause_count();
        let mut pairings = Pairings {
            count,
            incoming_heads: SmallVec::new(),
            stored_heads: SmallVec::new(),
            table: SmallVec::from_elem(G::empty(), count * count),
            branches: SmallVec::new(),
        };

        for clause in incoming.clauses() {
            // A head already bound is not a predicate this definition
            // introduces, which insertion order rules out.
            let Some(VarId(var_id)) = clause.bindings().next().map(|head| resolve(head, heap))
            else {
                debug_assert!(
                    false,
                    "an incoming definition's head predicates are unbound"
                );
                return None;
            };
            if !pairings.incoming_heads.contains(&var_id) {
                pairings.incoming_heads.push(var_id);
            }
        }
        for clause in stored.clauses() {
            let Some(Addr(addr)) = clause.bindings().next().map(|head| resolve(head, heap)) else {
                return None;
            };
            if pairings.stored_group(addr, heap).is_none() {
                pairings.stored_heads.push(addr);
            }
        }
        // Each predicate of one is a predicate of the other.
        if pairings.incoming_heads.len() != pairings.stored_heads.len() {
            return None;
        }
        assert!(
            pairings.incoming_heads.len() <= G::SIDE && count <= u32::BITS as usize,
            "a predicate definition of more than {} predicates or {} clauses",
            G::SIDE,
            u32::BITS
        );

        for (row, clause) in incoming.clauses().enumerate() {
            let bindings: SmallVec<[VarReg; 8]> = clause.bindings().collect();
            for (column, held) in stored.clauses().enumerate() {
                if held.clause_idx() != clause.clause_idx() {
                    continue;
                }
                // The clause as written, then each reordering of its body.
                let mut ways: SmallVec<[G; 2]> = SmallVec::new();
                ways.extend(pairings.pair(held, &bindings, None, heap));
                for symmetry in symmetries(predicate_table, clause.clause_idx()) {
                    if let Some(needed) = pairings.pair(held, &bindings, Some(symmetry), heap) {
                        if !ways.contains(&needed) {
                            ways.push(needed);
                        }
                    }
                }
                let cell = row * count + column;
                match ways[..] {
                    [] => {}
                    [needed] => pairings.table[cell] = needed,
                    _ => {
                        pairings.table[cell] = Self::branches();
                        pairings
                            .branches
                            .extend(ways.into_iter().map(|needed| (cell as u16, needed)));
                    }
                }
            }
        }
        Some(pairings)
    }

    /// The group of the stored definition's clauses headed by the constant
    /// at `addr`.
    fn stored_group(&self, addr: usize, heap: &QueryHeap) -> Option<usize> {
        self.stored_heads
            .iter()
            .position(|&head| heap.term_equal(head, addr))
    }

    /// The bindings under which the clause with bindings `incoming`,
    /// reordered by `symmetry` if one is given, is the clause `stored`, or
    /// `None` if it cannot be.
    fn pair<S: MetaSubTrait + ?Sized>(
        &self,
        stored: &S,
        incoming: &[VarReg],
        symmetry: Option<&[u8]>,
        heap: &QueryHeap,
    ) -> Option<G> {
        debug_assert!(symmetry.is_none_or(|symmetry| symmetry.len() == incoming.len()));
        let mut needed = G::empty();
        for (slot, held) in stored.bindings().enumerate() {
            let binding = match symmetry {
                Some(symmetry) => incoming[symmetry[slot] as usize],
                None => incoming[slot],
            };
            match (resolve(held, heap), resolve(binding, heap)) {
                (Addr(held), Addr(addr)) if heap.term_equal(held, addr) => {}
                // A variable is one of the incoming definition's heads, so
                // it can only be one of the stored definition's.
                (Addr(held), VarId(var_id)) => {
                    let i = self
                        .incoming_heads
                        .iter()
                        .position(|&head| head == var_id)?;
                    let j = self.stored_group(held, heap)?;
                    needed = needed.with_cell(i, j)?;
                }
                _ => return None,
            }
        }
        Some(needed)
    }

    /// Give incoming clause `row`, and each after it, a stored clause not
    /// in `taken` whose bindings fit with those `chosen`. Returns the
    /// bindings chosen once every clause has one.
    fn assign(&self, row: usize, taken: u32, chosen: G) -> Option<G> {
        if row == self.count {
            return Some(chosen);
        }
        for column in 0..self.count {
            let cell = row * self.count + column;
            let needed = self.table[cell];
            if needed.is_empty() || taken & (1 << column) != 0 {
                continue;
            }
            let taken = taken | 1 << column;
            let assigned = if needed == Self::branches() {
                self.branches
                    .iter()
                    .filter(|(branch, _)| *branch as usize == cell)
                    .find_map(|&(_, needed)| self.assign_with(row, taken, chosen, needed))
            } else {
                self.assign_with(row, taken, chosen, needed)
            };
            if assigned.is_some() {
                return assigned;
            }
        }
        None
    }

    /// Add the bindings `needed` by the pairing made for `row` to those
    /// `chosen`, and go on to the rows after it.
    fn assign_with(&self, row: usize, taken: u32, chosen: G, needed: G) -> Option<G> {
        self.assign(row + 1, taken, chosen.joined(&needed)?)
    }
}

/// Find the head bindings under which `incoming` is `stored`, as a `G`, and
/// make them. See [`PredDefLike::unify`].
fn bind_heads<G, S, I>(
    stored: &S,
    incoming: &I,
    predicate_table: &PredicateTable,
    heap: &mut QueryHeap,
) -> bool
where
    G: BitTable,
    S: PredDefLike + ?Sized,
    I: PredDefLike,
{
    let Some(pairings) = Pairings::<G>::new(stored, incoming, predicate_table, heap) else {
        return false;
    };
    let Some(chosen) = pairings.assign(0, 0, G::empty()) else {
        return false;
    };
    for (i, &var_id) in pairings.incoming_heads.iter().enumerate() {
        let j = chosen.column_in(i).expect("every head is bound");
        heap.bind(var_id, Addr(pairings.stored_heads[j]));
    }
    true
}

/// A predicate definition: clauses sorted by meta clause id.
///
/// Implemented by the owned [`PredDef`] a worker sends and by the
/// [`PredDefRef`] view of one stored in a [`PredDefTable`], so the two are
/// compared without converting either.
pub(super) trait PredDefLike {
    type Sub: MetaSubTrait + ?Sized;

    fn clause_count(&self) -> usize;

    fn clause(&self, index: usize) -> &Self::Sub;

    fn clauses(&self) -> impl Iterator<Item = &Self::Sub> {
        (0..self.clause_count()).map(|index| self.clause(index))
    }

    /// Attempt to unify two clause definitions
    /// Self should be constant
    /// will update variable bindings on heap effecting other variable clause defintions waiting to unify
    ///
    /// The clauses of each definition are grouped by the predicate they
    /// define, and every clause of `other` is compared once with every
    /// clause of `self` from the same meta clause, giving a table of the
    /// head bindings each pairing needs. The definitions unify if each
    /// clause of `other` can be given a clause of `self` of its own, with
    /// the bindings used pairing each predicate of one with one predicate
    /// of the other.
    ///
    /// Two clauses are also the same clause when one is the other with its
    /// body reordered by a symmetry of their meta clause, read from
    /// `predicate_table`.
    fn unify<O: PredDefLike>(
        &self,
        other: &O,
        predicate_table: &PredicateTable,
        heap: &mut QueryHeap,
    ) -> bool {
        // TODO consider if different meta_rules might result in the same clause
        if self.signature_cmp(other) != Equal {
            return false;
        }
        // A definition has no more predicates than clauses, so the clause
        // count picks the narrowest table that holds its bindings.
        match self.clause_count() {
            0..=4 => bind_heads::<u16, _, _>(self, other, predicate_table, heap),
            5..=8 => bind_heads::<[u8; 8], _, _>(self, other, predicate_table, heap),
            _ => bind_heads::<[u16; 16], _, _>(self, other, predicate_table, heap),
        }
    }

    /// Whether two ground definitions hold the same clauses, in any order.
    #[cfg(test)]
    fn same_clauses<O: PredDefLike>(&self, other: &O, heap: &QueryHeap) -> bool {
        if self.signature_cmp(other) != Equal {
            return false;
        }
        // Equality of ground clauses is an equivalence, so taking the first
        // unused equal clause never rules out a later pairing.
        let mut used = vec![false; self.clause_count()];
        'clauses: for clause in other.clauses() {
            for (j, stored) in self.clauses().enumerate() {
                if used[j] || stored.clause_idx() != clause.clause_idx() {
                    continue;
                }
                let equal = stored.bindings().zip(clause.bindings()).all(|(x, y)| {
                    match (resolve(x, heap), resolve(y, heap)) {
                        (Addr(x), Addr(y)) => heap.term_equal(x, y),
                        _ => false,
                    }
                });
                if equal {
                    used[j] = true;
                    continue 'clauses;
                }
            }
            return false;
        }
        true
    }

    /// Per-position canonical content profile, from which
    /// [`key_from_profile`] derives the bucket keys for definitions that
    /// could unify; `None` for a definition that cannot be keyed.
    ///
    /// Two definitions [`Self::unify`] would merge are identical except for
    /// the names of the predicates they define: the incoming one has unbound
    /// variables where the table entry has its coined constants. So the
    /// profile keeps everything unification requires to match -- meta clause
    /// ids and the ground terms' addresses -- and replaces the parts
    /// allowed to differ with the [`OWN`] marker on both sides.
    ///
    /// A position resolving to one of the definition's own heads is `Own`:
    /// before grounding that is an unbound in-group variable (the head of
    /// this clause, or of a mutually recursive sibling), after grounding the
    /// constant `make_const` coined for it. Both sides of a unifiable pair
    /// classify such a position `Own`, so recursive and mutually recursive
    /// groups key like any other definition.
    ///
    /// The one disagreement left is an *already ground* reference to a
    /// constant that happens to be the candidate entry's own head: the
    /// incoming side records its address, the entry `OWN`.
    /// [`PredDefTable::insert`] covers exactly that case by probing
    /// alternate keys with those addresses flipped to `OWN`.
    ///
    /// `None` is returned only when a position resolves to an unbound
    /// variable that heads no clause of this definition -- a dependency
    /// inserted out of order, which `make_const` separately asserts against.
    /// Such a definition takes the signature-scan fallback.
    ///
    /// Ground terms are keyed by address, so equal terms must share one
    /// address: the collector interns every term it is sent, and
    /// `make_const` coins each constant once. Two equal terms at different
    /// addresses would key apart and never be compared. Like any hash,
    /// equality of keys is necessary but not sufficient for unifiability --
    /// the caller confirms with [`Self::unify`].
    fn key_profile(&self, heap: &impl Heap) -> Option<KeyProfile> {
        let resolve = |var_reg: VarReg| match var_reg.get_bind() {
            Some(VarId(var_id)) => Some(heap.var_deref(var_id)),
            Some(bound @ Addr(_)) => Some(bound),
            None => None,
        };

        // The heads this definition defines, by resolved binding. In-group
        // references resolve to the *same* binding as the head they name --
        // the same unbound variable before grounding, the same address after
        // (`make_const` rewrites them through the shared variable) -- so
        // plain equality is exact.
        let mut own: SmallVec<[VarBind; PRED_DEF_DEFAULT_SIZE]> = SmallVec::new();
        for meta_sub in self.clauses() {
            if let Some(head) = meta_sub.bindings().next() {
                own.push(resolve(head)?);
            }
        }

        let mut profile: KeyProfile = SmallVec::new();
        for meta_sub in self.clauses() {
            let mut positions: SmallVec<[usize; 4]> = SmallVec::new();
            for var_reg in meta_sub.bindings() {
                let resolved = resolve(var_reg)?;
                positions.push(match resolved {
                    _ if own.contains(&resolved) => OWN,
                    Addr(addr) => addr,
                    // Unbound, and not a head of this definition: a missing
                    // dependency.
                    VarId(_) => return None,
                });
            }
            profile.push((meta_sub.clause_idx(), positions));
        }

        Some(profile)
    }

    /// Hash of the signature [`Self::signature_cmp`] orders by: clause count and meta
    /// clause ids. Groups every definition this one could conceivably unify
    /// with, for the fallback scan in [`PredDefTable::insert`].
    fn signature_key(&self) -> u64 {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        self.clause_count().hash(&mut hasher);
        for meta_sub in self.clauses() {
            meta_sub.clause_idx().hash(&mut hasher);
        }
        hasher.finish()
    }

    /// Order by clause count, then by meta clause ids.
    fn signature_cmp<O: PredDefLike>(&self, other: &O) -> Ordering {
        match self.clause_count().cmp(&other.clause_count()) {
            Equal => {
                for (msub1, msub2) in self.clauses().zip(other.clauses()) {
                    match msub1.clause_idx().cmp(&msub2.clause_idx()) {
                        Equal => continue,
                        ordering => return ordering,
                    }
                }
                Equal
            }
            ord => ord,
        }
    }
}

impl PredDefLike for PredDef {
    type Sub = MetaSub;

    fn clause_count(&self) -> usize {
        self.meta_subs.len()
    }

    fn clause(&self, index: usize) -> &MetaSub {
        &self.meta_subs[index]
    }
}

/// A definition stored in a [`PredDefTable`], read in place.
pub(super) type PredDefRef<'a> = MetaSubGroup<'a>;

impl PredDefLike for PredDefRef<'_> {
    type Sub = PackedMetaSub;

    fn clause_count(&self) -> usize {
        self.len()
    }

    fn clause(&self, index: usize) -> &PackedMetaSub {
        self.get(index)
    }
}

/// Key of a position that resolves to one of the definition's own heads --
/// the predicate the clause defines, or an in-group reference to a mutually
/// recursive sibling. Unification is allowed to rename these, so they carry
/// no content. Every other position is keyed by its term's address.
const OWN: usize = usize::MAX;

/// `(clause_idx, position keys)` per clause, in `meta_subs` order.
pub(super) type KeyProfile = SmallVec<[(usize, SmallVec<[usize; 4]>); PRED_DEF_DEFAULT_SIZE]>;

/// Combine a [`KeyProfile`] into a bucket key, with the addresses in `flips`
/// reclassified as [`OWN`].
///
/// Clause order within a definition is free ([`PredDef::unify`] searches for
/// a pairing), so the per-clause vectors are sorted before the final combine,
/// making the key order-insensitive the same way. Sorting happens after the
/// flips are applied: the entry being probed for classified those positions
/// `OWN` before *its* sort, and the clause order has to be decided by the
/// same values on both sides.
///
/// A clause and its reordering by a symmetry of its meta clause are one
/// clause, so each clause is keyed by the least of its reorderings. That too
/// is decided after the flips.
pub(super) fn key_from_profile(
    profile: &KeyProfile,
    flips: &[usize],
    predicate_table: &PredicateTable,
) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};

    let mut clauses: KeyProfile = profile
        .iter()
        .map(|(clause_idx, positions)| {
            let mut positions: SmallVec<[usize; 4]> = positions
                .iter()
                .map(|pos| if flips.contains(pos) { OWN } else { *pos })
                .collect();
            least_reordering(&mut positions, |pos| pos, predicate_table, *clause_idx);
            (*clause_idx, positions)
        })
        .collect();
    clauses.sort_unstable();

    let mut hasher = DefaultHasher::new();
    clauses.hash(&mut hasher);
    hasher.finish()
}

#[derive(Default, Debug)]
pub(super) struct PredDefTable {
    /// Every definition, grounded, one group each.
    pred_defs: PackedMetaSubGroups,
    /// Symbol id of each constant coined to name a predicate defined here,
    /// mapped to the index of its definition; recorded as each definition
    /// is inserted.
    symbol_defs: HashMap<usize, u32>,
    /// [`PredDef::canonical_key`] of each grounded definition, mapped to its
    /// indices in `pred_defs`. Almost always a single index: two definitions
    /// share a key only on a genuine hash collision or when they differ in
    /// ways the key deliberately leaves out (set contents, the wiring of a
    /// mutually recursive group's own heads).
    buckets: HashMap<u64, SmallVec<[usize; 2]>>,
    /// [`PredDef::signature_key`] of each definition, mapped to its indices
    /// in `pred_defs`: every definition a given one could conceivably unify
    /// with, for incoming definitions `canonical_key` cannot key.
    signature_index: HashMap<u64, Vec<usize>>,
}

impl PredDefTable {
    /// Merge `pred_def` into an existing definition, or ground it and add it.
    ///
    /// A keyable definition (see [`PredDef::canonical_key`]) is matched
    /// against only the definitions in its key's bucket -- normally one or
    /// none. One that cannot be keyed (a mutually recursive group, still
    /// carrying unbound in-group references) falls back to scanning every
    /// definition with the same signature, which is what the whole table used
    /// to do for every insert.
    /// Most distinct invented-predicate constants worth enumerating flip
    /// subsets for: past this, `2^n` probes lose to one signature scan.
    const MAX_FLIPPABLE: usize = 8;

    pub(super) fn insert(
        &mut self,
        pred_def: PredDef,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
        heap: &mut QueryHeap,
    ) {
        let Some(profile) = pred_def.key_profile(heap) else {
            // Unkeyable (a dependency inserted out of order): scan everything
            // with the same signature, as the whole table once was.
            if self.unify_against(None, &pred_def, predicate_table, heap) {
                return;
            }
            self.add_def(pred_def, None, predicate_table, symbols, heap);
            return;
        };

        let primary = key_from_profile(&profile, &[], predicate_table);
        if self.unify_against(Some(primary), &pred_def, predicate_table, heap) {
            return;
        }

        // The profile keys an already ground reference to an invented
        // predicate by address, but the entry this definition should merge
        // with may have coined that very constant and so keyed the position
        // `OWN` (a recursive definition). Probe the alternate keys with each
        // subset of the referenced invented constants flipped to `OWN`;
        // `unify` confirms as always, so a wrong flip costs one empty lookup
        // and can never merge wrongly.
        let mut flippable: SmallVec<[usize; Self::MAX_FLIPPABLE]> = SmallVec::new();
        for (_, positions) in &profile {
            for &pos in positions {
                if pos == OWN || flippable.contains(&pos) {
                    continue;
                }
                if let (Con, symbol) = heap[pos] {
                    if self.symbol_defs.contains_key(&symbol) {
                        flippable.push(pos);
                    }
                }
            }
        }

        if flippable.len() <= Self::MAX_FLIPPABLE {
            for mask in 1u32..(1 << flippable.len()) {
                let flips: SmallVec<[usize; Self::MAX_FLIPPABLE]> = flippable
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, &addr)| addr)
                    .collect();
                let key = key_from_profile(&profile, &flips, predicate_table);
                if key != primary && self.unify_against(Some(key), &pred_def, predicate_table, heap)
                {
                    return;
                }
            }
        } else if self.unify_against(None, &pred_def, predicate_table, heap) {
            // Too many subsets to enumerate: the signature scan covers every
            // bucket an alternate key could have named.
            return;
        }

        self.add_def(pred_def, Some(primary), predicate_table, symbols, heap);
    }

    /// Try to unify `pred_def` onto an existing entry: the ones in `key`'s
    /// bucket, or with `None` every entry sharing its signature.
    fn unify_against(
        &self,
        key: Option<u64>,
        pred_def: &PredDef,
        predicate_table: &PredicateTable,
        heap: &mut QueryHeap,
    ) -> bool {
        let candidates: &[usize] = match key {
            Some(key) => self.buckets.get(&key).map(|b| b.as_slice()).unwrap_or(&[]),
            None => self
                .signature_index
                .get(&pred_def.signature_key())
                .map(|c| c.as_slice())
                .unwrap_or(&[]),
        };

        candidates
            .iter()
            // Pred defs from the same hypothesis are updated with bindings
            // by a successful unification.
            .any(|&i| self.get(i).unify(pred_def, predicate_table, heap))
    }

    /// Number of definitions.
    pub(super) fn len(&self) -> usize {
        self.pred_defs.len()
    }

    pub(super) fn get(&self, index: usize) -> PredDefRef<'_> {
        self.pred_defs.get(index)
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> impl ExactSizeIterator<Item = PredDefRef<'_>> {
        self.pred_defs.iter()
    }

    /// Whether `symbol` was coined to name a predicate defined here.
    pub(super) fn defines(&self, symbol: usize) -> bool {
        self.symbol_defs.contains_key(&symbol)
    }

    /// Append to `defs` the index of every definition `meta_subs` call,
    /// directly or through another definition; each once. `heap` holds the
    /// terms the substitutions address.
    pub(super) fn dependencies<'m>(
        &self,
        meta_subs: impl Iterator<Item = &'m PackedMetaSub>,
        heap: &impl Heap,
        defs: &mut SmallVec<[u32; 8]>,
    ) {
        let mut next = defs.len();
        for meta_sub in meta_subs {
            self.called_defs(meta_sub, heap, defs);
        }
        // `defs` doubles as the work list: each one found is scanned in turn.
        while next < defs.len() {
            let def = self.get(defs[next] as usize);
            for meta_sub in def.iter() {
                self.called_defs(meta_sub, heap, defs);
            }
            next += 1;
        }
    }

    /// Append the definitions of the invented predicates one clause names.
    fn called_defs(
        &self,
        meta_sub: &PackedMetaSub,
        heap: &impl Heap,
        defs: &mut SmallVec<[u32; 8]>,
    ) {
        for binding in meta_sub.bindings() {
            let Some(Addr(addr)) = binding.get_bind() else {
                continue;
            };
            let (Con, symbol) = heap[addr] else {
                continue;
            };
            if let Some(def) = self.symbol_defs.get(&symbol) {
                if !defs.contains(def) {
                    defs.push(*def);
                }
            }
        }
    }

    /// Everything needed to prove with `hypothesis`: its own clauses, then
    /// those of every definition it depends on.
    pub(super) fn test_meta_subs<'a>(
        &'a self,
        hypothesis: MetaSubGroup<'a>,
        heap: &impl Heap,
    ) -> SmallVec<[&'a PackedMetaSub; 8]> {
        self.union_meta_subs([hypothesis], heap)
    }

    /// As [`Self::test_meta_subs`], for several hypotheses taken together:
    /// a clause or definition that more than one of them has appears once.
    pub(super) fn union_meta_subs<'a>(
        &'a self,
        hypotheses: impl IntoIterator<Item = MetaSubGroup<'a>>,
        heap: &impl Heap,
    ) -> SmallVec<[&'a PackedMetaSub; 8]> {
        // Terms are interned, so equal clauses are equal word for word.
        let mut meta_subs: SmallVec<[&'a PackedMetaSub; 8]> = SmallVec::new();
        for hypothesis in hypotheses {
            for meta_sub in hypothesis.iter() {
                if !meta_subs.contains(&meta_sub) {
                    meta_subs.push(meta_sub);
                }
            }
        }

        let mut defs = SmallVec::new();
        self.dependencies(meta_subs.iter().copied(), heap, &mut defs);
        for def in defs {
            let def = self.get(def as usize);
            meta_subs.extend((0..def.len()).map(|clause| def.get(clause)));
        }
        meta_subs
    }

    fn add_def(
        &mut self,
        mut pred_def: PredDef,
        key: Option<u64>,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
        heap: &mut QueryHeap,
    ) {
        pred_def.make_const(heap, symbols);

        // Read the head constants back rather than having `make_const` report
        // them: a definition whose head was already coined -- by an earlier
        // clause of the same mutually recursive group, or by unification
        // against the table -- mints nothing, and its constant still names an
        // invented predicate.
        let index = u32::try_from(self.pred_defs.len()).expect("more than u32::MAX definitions");
        for meta_sub in &pred_def.meta_subs {
            if let Some(Addr(addr)) = meta_sub
                .bindings
                .first()
                .and_then(|binding| binding.get_bind())
            {
                if let (Con, symbol) = heap[addr] {
                    self.symbol_defs.insert(symbol, index);
                }
            }
        }

        // The primary key computed before grounding is still correct after
        // it: `make_const` only rewrites positions from variable bindings to
        // the addresses they already dereferenced to, and the positions it
        // coins constants for are exactly the ones the profile already
        // classified `Own`. A definition that could not be keyed before
        // grounding can be now, and must be, so that later references to its
        // coined constants find it by key.
        let key = key.unwrap_or_else(|| {
            let profile = pred_def
                .key_profile(heap)
                .expect("a grounded definition has no unbound positions left to block its key");
            key_from_profile(&profile, &[], predicate_table)
        });

        let index = self.pred_defs.len();
        self.buckets.entry(key).or_default().push(index);
        self.signature_index
            .entry(pred_def.signature_key())
            .or_default()
            .push(index);
        self.pred_defs.push(&pred_def.meta_subs);
    }

    /// Debug aid: print each definition as its meta clause ids and the terms
    /// substituted into them.
    ///
    /// A `PredDef` holds substitutions rather than clauses, and rebuilding the
    /// clauses would need a mutable heap and the predicate table holding the
    /// templates -- more than a print wants -- so this shows the substitution
    /// itself.
    pub(super) fn _print_defs(&self, heap: &impl Heap, symbols: &SymbolDB) {
        for (i, pred_def) in (0..self.len()).map(|i| (i, self.get(i))) {
            println!("====== Definition {i} ======");
            for msub in pred_def.iter() {
                let bindings: Vec<String> = msub
                    .bindings()
                    .map(|binding| match binding.get_bind() {
                        Some(Addr(addr)) => heap.term_string(addr, symbols),
                        Some(VarId(var_id)) => format!("Var_{var_id}"),
                        None => "UNBOUND".to_string(),
                    })
                    .collect();
                println!("meta clause {}: {}", msub.clause_idx(), bindings.join(", "));
            }
            println!("===========================");
        }
    }

    /// Extract and insert a test hypothesis's definitions.
    #[cfg(test)]
    pub(super) fn extract_pred_defs_from_h(
        &mut self,
        meta_subs: &mut SmallVec<[MetaSub; crate::HYPOTHESIS_DEFAULT_SIZE]>,
        predicate_table: &PredicateTable,
        symbols: &SymbolDB,
        heap: &mut QueryHeap,
    ) {
        for pred_def in PredDef::extract_from_test_hypothesis(meta_subs, predicate_table, heap) {
            self.insert(pred_def, predicate_table, symbols, heap);
        }
    }
}

#[cfg(test)]
impl PredDef {
    /// [`Self::extract_pred_defs_from_h`] for a hypothesis the tests built.
    ///
    /// They build their hypotheses before their predicate table, so each
    /// `MetaSub` arrives holding its meta rule's *id*; that is swapped for
    /// the arena index first.
    pub(super) fn extract_from_test_hypothesis(
        meta_subs: &mut SmallVec<[MetaSub; crate::HYPOTHESIS_DEFAULT_SIZE]>,
        predicate_table: &PredicateTable,
        heap: &impl Heap,
    ) -> Vec<Self> {
        for meta_sub in meta_subs.iter_mut() {
            let meta_clause = predicate_table
                .get_meta_clause(meta_sub.clause_idx)
                .expect("the test's meta rule is in its table");
            meta_sub.clause_idx = predicate_table.index_of(meta_clause).unwrap();
        }
        let mut rest = std::mem::take(meta_subs).into_vec();
        let pred_defs = Self::extract_pred_defs_from_h(&mut rest, predicate_table, heap);
        *meta_subs = rest.into();
        pred_defs
    }
}

#[cfg(test)]
#[path = "../../unit_tests/top_set/predicate_unification.rs"]
mod tests;

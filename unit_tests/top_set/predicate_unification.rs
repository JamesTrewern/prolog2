use crate::app::AppState;
use crate::app::SymbolDB;
use crate::bindings::{
    ArgRegs, Substitution,
    VarBind::{self, *},
    VarReg,
};
use crate::term_utils::*;
use crate::{
    heap::{Heap, ProgramHeap, QueryHeap, Tag::*},
    hypothesis::{ActiveHypothesis, MetaSub, MetaSubTrait, PackedMetaSubGroups},
    program::{Clause, PredicateTable},
    resolution::build,
    sld::Proof,
    test_helpers::{add_clauses, clause_index, parse_clause},
    top_set::predicate_unification::{resolve, PredDef, PredDefLike, PredDefTable},
    ResolutionConfig,
};
use smallvec::SmallVec;
use std::cmp::Ordering::Equal;

impl PredDef {
    /// [`Self::extract_pred_defs_from_h`] for a hypothesis the tests built.
    pub(in crate::top_set) fn extract_from_test_hypothesis(
        meta_subs: &mut SmallVec<[MetaSub; crate::HYPOTHESIS_DEFAULT_SIZE]>,
        predicate_table: &PredicateTable,
        heap: &impl Heap,
    ) -> Vec<Self> {
        let mut rest = std::mem::take(meta_subs).into_vec();
        let pred_defs = Self::extract_pred_defs_from_h(&mut rest, predicate_table, heap);
        *meta_subs = rest.into();
        pred_defs
    }
}

trait SameClauses: PredDefLike {
    /// Whether two ground definitions hold the same clauses, in any order.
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
}

impl<T: PredDefLike> SameClauses for T {}

impl PredDefTable {
    /// Extract and insert a test hypothesis's definitions.
    pub(in crate::top_set) fn extract_pred_defs_from_h(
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

    /// Debug aid: print each definition as its meta clause ids and the terms
    /// substituted into them.
    ///
    /// A `PredDef` holds substitutions rather than clauses, and rebuilding the
    /// clauses would need a mutable heap and the predicate table holding the
    /// templates -- more than a print wants -- so this shows the substitution
    /// itself.
    pub(in crate::top_set) fn _print_defs(&self, heap: &impl Heap, symbols: &SymbolDB) {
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
}

/// Intern `names` in `symbols`.
fn get_const_ids<const N: usize>(symbols: &SymbolDB, names: [&'static str; N]) -> [usize; N] {
    let mut res = [0; N];

    for i in 0..N {
        res[i] = symbols.set_const(names[i])
    }

    res
}

/// A predicate table holding `rules`.
fn table_of(prog: &ProgramHeap, rules: &[&Clause]) -> PredicateTable {
    let mut table = PredicateTable::new();
    add_clauses(
        &mut table,
        rules
            .iter()
            .map(|rule| (prog.symbol_arity(rule.head()), (*rule).clone())),
    );
    table
}

fn instantiate_meta_rule(
    heap: &mut QueryHeap,
    meta: &Clause,
    bindings: &[(usize, VarBind)],
) -> (Clause, ArgRegs) {
    let mut sub = Substitution::new(15);
    for (arg_id, binding) in bindings {
        sub.set_arg(*arg_id, *binding);
    }

    let new_clause_literals: Vec<usize> = meta
        .iter()
        .map(|literal| build(heap, &mut sub, meta.meta_threshold(), *literal))
        .collect();

    (
        Clause::new(new_clause_literals, None, meta.max_arg),
        sub.arg_regs,
    )
}

fn build_hypothesis<const N: usize, const M: usize>(
    meta_rules: [(&Clause, usize); N],
    meta_binds: [(usize, &[VarBind]); M],
    table: &PredicateTable,
    heap: &mut QueryHeap,
) -> ActiveHypothesis {
    let mut h = ActiveHypothesis::default();
    // Ensure heap has var regs
    let mut max_var_id = 0;
    for (_, binds) in &meta_binds {
        for bind in *binds {
            if let VarId(var_id) = bind {
                max_var_id = max_var_id.max(*var_id);
            }
        }
    }
    if heap.var_regs.len() <= max_var_id {
        heap.var_regs.resize(max_var_id + 1, VarReg::UNBOUND);
    }

    for (meta_idx, bindings) in meta_binds {
        let (meta_rule, reg_offset) = meta_rules[meta_idx];
        let bindings: Box<[(usize, VarBind)]> = bindings
            .iter()
            .enumerate()
            .map(|(i, bind)| (i + reg_offset, *bind))
            .collect();
        let (_, arg_regs) = instantiate_meta_rule(heap, meta_rule, &bindings);
        let meta_data = meta_rule.meta_data.as_ref().unwrap();
        h.push_clause(
            MetaSub::from_arg_regs(
                &arg_regs,
                clause_index(table, meta_rule),
                meta_data.meta_var_threshold,
                meta_rule.max_arg,
            ),
            meta_data.constrained_meta_vars,
        );
    }

    h
}

/// No two entries in the table may unify with each other.
///
/// Every entry has been through `make_const`, so all of its substitutions
/// are addresses and `unify` degenerates to a structural comparison that
/// binds nothing -- making this safe to run pairwise over a finished
/// table. A pair that does unify is a definition that should have been
/// merged into an existing entry when it was inserted, and each one that
/// escapes mints another `pred_N` and fragments every hypothesis
/// mentioning it.
fn assert_table_has_no_duplicates(pdt: &PredDefTable, heap: &mut QueryHeap) {
    for i in 0..pdt.len() {
        for j in (i + 1)..pdt.len() {
            assert!(
                !pdt.get(i).same_clauses(&pdt.get(j), heap),
                "table entries {i} and {j} are the same, so one of them is a duplicate"
            );
        }
    }
}

/// Two hypotheses inventing the same predicate under different variables
/// must collapse to a single table entry.
#[test]
fn identical_definitions_collapse_to_one_entry() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (1, &[VarId(0), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);

    assert_eq!(pdt.len(), 1, "both hypotheses invent the same predicate");
    assert_eq!(heap.var_deref(0), heap.var_deref(1));
    assert_table_has_no_duplicates(&pdt, &mut heap);
}

/// Definitions that genuinely differ must stay separate, and each must
/// get its own coined constant.
#[test]
fn differing_definitions_stay_separate() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r, s] = get_const_ids(symbols, ["p", "q", "r", "s"]);
    let [p, q, r, s] = [p, q, r, s].map(|con_id| heap.heap_push((Con, con_id)));

    // Var_0 is q-then-r, Var_1 is q-then-s: different definitions.
    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (1, &[VarId(0), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(s)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);

    assert_eq!(pdt.len(), 2);
    assert_ne!(heap.var_deref(0), heap.var_deref(1));
    assert_table_has_no_duplicates(&pdt, &mut heap);
}

/// A two-clause definition must merge regardless of the order its clauses
/// happen to be found in -- `PredDef::unify` searches for a pairing
/// rather than comparing position by position.
#[test]
fn clause_order_within_a_definition_does_not_matter() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (1, &[VarId(0), Addr(q), Addr(r)]),
            (1, &[VarId(0), Addr(r), Addr(q)]),
        ],
        &table,
        &mut heap,
    );
    // Same two clauses, discovered the other way round.
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)]),
            (1, &[VarId(1), Addr(r), Addr(q)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);

    assert_eq!(
        pdt.len(),
        1,
        "the same two clauses in the other order are the same definition"
    );
    assert_table_has_no_duplicates(&pdt, &mut heap);
}

/// The head predicate variable each definition defines, in the order the
/// definitions were returned.
fn definition_heads(defs: &[PredDef]) -> Vec<usize> {
    defs.iter()
        .map(|def| match def.meta_subs[0].bindings[0].get_bind() {
            Some(VarId(var_id)) => var_id,
            other => panic!("expected an unbound head predicate variable, got {other:?}"),
        })
        .collect()
}

/// A definition whose body names another invented predicate must be
/// inserted into the table *after* that predicate's own definition.
///
/// Until the dependency is inserted its head variable is unbound, and an
/// unbound variable unifies with anything -- so a dependent inserted first
/// can match the wrong definition in the table and bind the shared
/// variable to the wrong coined constant.
///
/// Hypothesis
///     p(X,Y):- Var_0(X,Y).      (constant head, not a definition)
///     Var_0(X,Y):- Var_1(X,Y).  (depends on Var_1)
///     Var_1(X,Y):- q(X), r(Y).
#[test]
fn dependencies_are_defined_before_their_dependents() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let defs = PredDef::extract_from_test_hypothesis(&mut h.meta_subs, &table, &heap);

    assert_eq!(
        definition_heads(&defs),
        vec![1, 0],
        "Var_1 is named in Var_0's body, so Var_1 must be defined first"
    );
}

/// The same requirement when the dependency is recursive.
///
/// Self-recursion puts a cycle in the dependency graph, which sends
/// `extract_pred_defs_from_h` down `ordered_cyclic_groups` instead of
/// `order`. The two used to sort in opposite directions, so adding a
/// single recursive clause silently reversed the insertion order.
///
/// Hypothesis
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y).
///     Var_1(X,Y):- Var_1(X,Y).
#[test]
fn a_recursive_dependency_is_still_defined_first() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta_rules = [(&meta0, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p] = get_const_ids(symbols, ["p"]);
    let [p] = [p].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(1), VarId(1)]),
        ],
        &table,
        &mut heap,
    );

    let defs = PredDef::extract_from_test_hypothesis(&mut h.meta_subs, &table, &heap);

    assert_eq!(
        definition_heads(&defs),
        vec![1, 0],
        "the recursive predicate must be defined before the one using it"
    );
}

/// A hypothesis inventing more than eight predicates, which no longer
/// falls to `todo!` but switches to the 16-node dependency graph.
///
/// A chain of nine definitions, each calling the next:
///     p(X,Y):- Var_0(X,Y).      (constant head, not a definition)
///     Var_0(X,Y):- Var_1(X,Y).
///     ...
///     Var_7(X,Y):- Var_8(X,Y).
///     Var_8(X,Y):- q(X), r(Y).
/// so the order must be the chain reversed, deepest dependency first.
#[test]
fn more_than_eight_invented_predicates_are_ordered() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)] as &[VarBind]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(1), VarId(2)]),
            (0, &[VarId(2), VarId(3)]),
            (0, &[VarId(3), VarId(4)]),
            (0, &[VarId(4), VarId(5)]),
            (0, &[VarId(5), VarId(6)]),
            (0, &[VarId(6), VarId(7)]),
            (0, &[VarId(7), VarId(8)]),
            (1, &[VarId(8), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let defs = PredDef::extract_from_test_hypothesis(&mut h.meta_subs, &table, &heap);

    assert_eq!(defs.len(), 9, "nine invented predicates, nine definitions");
    assert_eq!(
        definition_heads(&defs),
        vec![8, 7, 6, 5, 4, 3, 2, 1, 0],
        "each definition must come after the one it calls"
    );
}

/// The same, inserted, to confirm the wider graph still grounds every
/// shared variable in the right order.
#[test]
fn more_than_eight_invented_predicates_all_ground() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)] as &[VarBind]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(1), VarId(2)]),
            (0, &[VarId(2), VarId(3)]),
            (0, &[VarId(3), VarId(4)]),
            (0, &[VarId(4), VarId(5)]),
            (0, &[VarId(5), VarId(6)]),
            (0, &[VarId(6), VarId(7)]),
            (0, &[VarId(7), VarId(8)]),
            (1, &[VarId(8), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h.meta_subs, &table, symbols, &mut heap);

    assert_eq!(pdt.len(), 9);
    assert_eq!(pdt.symbol_defs.len(), 9, "one constant per definition");
    for var_id in 0..9 {
        assert!(
            matches!(heap.var_deref(var_id), Addr(_)),
            "Var_{var_id} should be bound to a coined constant"
        );
    }
    assert_table_has_no_duplicates(&pdt, &mut heap);
}

/// Inserting in that order is what grounds the shared variable: by the
/// time the dependent is inserted, the body predicate it names already
/// derefs to the constant coined for the dependency's head.
#[test]
fn inserting_in_order_grounds_the_shared_variable() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h.meta_subs, &table, symbols, &mut heap);

    // Both variables are now ground, and to *different* predicates: Var_0
    // is the caller, Var_1 the callee.
    let (Addr(var0), Addr(var1)) = (heap.var_deref(0), heap.var_deref(1)) else {
        panic!("every invented predicate should be bound to a coined constant");
    };
    assert_ne!(heap[var0], heap[var1]);

    // The body position of Var_0's definition names exactly the constant
    // coined for Var_1's head.
    let var_0_def = (0..pdt.len())
        .map(|index| pdt.get(index))
        .find(|def| matches!(def.get(0).bindings().next().unwrap().get_bind(), Some(Addr(a)) if heap[a] == heap[var0]))
        .expect("Var_0 should have a definition in the table");
    let Some(Addr(body)) = var_0_def.get(0).bindings().nth(1).unwrap().get_bind() else {
        panic!("the body predicate should be ground");
    };
    assert_eq!(heap[body], heap[var1]);
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- q(X), r(Y).
/// Hypothesis 2
///     p(X,Y):- Var_1(X,Y).
///     Var_1(X,Y):- q(X), r(Y).
#[test]
fn one_clause_pred() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (1, &[VarId(0), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();

    //Seperate out pred defs
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);

    pdt._print_defs(&heap, symbols);

    assert_eq!(heap.var_deref(0), heap.var_deref(1))
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- q(X), r(Y).
///     Var_0(X,Y):- r(X), q(Y).
/// Hypothesis 2
///     p(X,Y):- Var_1(X,Y).
///     Var_1(X,Y):- q(X), r(Y).
///     Var_1(X,Y):- r(X), q(Y).
#[test]
fn two_clause_pred() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (1, &[VarId(0), Addr(q), Addr(r)]),
            (1, &[VarId(0), Addr(r), Addr(q)]),
        ],
        &table,
        &mut heap,
    );

    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
            (1, &[VarId(1), Addr(r), Addr(q)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();

    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);

    pdt._print_defs(&heap, symbols);

    assert_eq!(heap.var_deref(0), heap.var_deref(1));
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y)
///     Var_1(X,Y):- q(X), r(Y).
/// Hypothesis 2
///     p(X,Y):- Var_2(X,Y).
///     Var_2(X,Y):- Var_3(X,Y).
///     Var_3(X,Y):- q(X), r(Y).
#[test]
fn dependent_pred() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(2)]),
            (0, &[VarId(2), VarId(3)]),
            (1, &[VarId(3), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);
    pdt._print_defs(&heap, symbols);

    assert_eq!(heap.var_deref(0), heap.var_deref(2));
    assert_eq!(heap.var_deref(1), heap.var_deref(3));
}

/// Bind each remaining predicate variable to the constant coined for it,
/// as merging does, and pack the hypothesis.
fn pack_grounded(h: &mut ActiveHypothesis, heap: &QueryHeap, packed: &mut PackedMetaSubGroups) {
    for meta_sub in &mut h.meta_subs {
        for binding in &mut meta_sub.bindings {
            if let Some(VarId(var_id)) = binding.get_bind() {
                let bound = heap.var_deref(var_id);
                assert!(
                    matches!(bound, Addr(_)),
                    "every invented predicate is defined"
                );
                *binding = bound.into();
            }
        }
    }
    packed.push(h.meta_subs.iter());
}

/// Hypothesis 1, which reaches its second definition only through its
/// first:
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y).
///     Var_1(X,Y):- q(X), r(Y).
/// Hypothesis 2:
///     p(X,Y):- Var_2(X,Y).
///     Var_2(X,Y):- r(X), q(Y).
#[test]
fn a_hypothesis_is_proved_from_its_meta_subs_and_its_definitions() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let q_fact = parse_clause(&mut prog_heap, "q(a).", symbols);
    let r_fact = parse_clause(&mut prog_heap, "r(b).", symbols);
    let p_a_b = parse_clause(&mut prog_heap, "p(a,b).", symbols)[0];
    let p_b_a = parse_clause(&mut prog_heap, "p(b,a).", symbols)[0];
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &[&meta0, &meta1, &q_fact, &r_fact]);

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));

    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(2)]),
            (1, &[VarId(2), Addr(r), Addr(q)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);
    assert_eq!(pdt.len(), 3);

    let mut hypotheses = PackedMetaSubGroups::default();
    pack_grounded(&mut h1, &heap, &mut hypotheses);
    pack_grounded(&mut h2, &heap, &mut hypotheses);

    let mut defs = SmallVec::new();
    pdt.dependencies(hypotheses.get(0).iter(), &heap, &mut defs);
    assert_eq!(
        defs.len(),
        2,
        "the second definition is reached through the first"
    );
    // Asking again finds nothing new.
    pdt.dependencies(hypotheses.get(0).iter(), &heap, &mut defs);
    assert_eq!(defs.len(), 2);

    let config = ResolutionConfig {
        max_depth: 10,
        max_clause: 0,
        debug: false,
        protect_h_preds: true,
    };
    // Which of `p(a,b)` and `p(b,a)` each hypothesis proves, given
    // `q(a)` and `r(b)`.
    for (index, clauses, proves) in [(0, 3, [true, false]), (1, 2, [false, true])] {
        let meta_subs = pdt.test_meta_subs(hypotheses.get(index), &heap);
        assert_eq!(meta_subs.len(), clauses);
        for (goal, expected) in [p_a_b, p_b_a].into_iter().zip(proves) {
            let mut proof = Proof::with_hypothesis(&heap, &[goal], meta_subs.as_slice());
            assert_eq!(
                proof.prove(&mut heap, AppState::new(&table, symbols, config)),
                expected
            );
            proof.undo_all(&mut heap);
        }
    }
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y).
///     Var_0(X,Y):- p(X,Y).
///     Var_1(X,Y):- q(X), r(Y).
/// Hypothesis 2
///     p(X,Y):- Var_2(X,Y).
///     Var_2(X,Y):- Var_3(X,Y).
///     Var_3(X,Y):- q(X), r(Y).
#[test]
fn dependend_different() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));
    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(0), Addr(p)]),
            (1, &[VarId(1), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(2)]),
            (0, &[VarId(2), VarId(3)]),
            (1, &[VarId(3), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    // Build Pred Def table
    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);
    pdt._print_defs(&heap, symbols);

    assert_ne!(heap.var_deref(0), heap.var_deref(2));
    assert_eq!(heap.var_deref(1), heap.var_deref(3));
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y).
///     Var_1(X,Y):- Var_0(X,Y).
/// Hypothesis 2
///     p(X,Y):- Var_2(X,Y).
///     Var_2(X,Y):- Var_3(X,Y).
///     Var_3(X,Y):- Var_2(X,Y).
#[test]
fn simple_mutual() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta_rules = [(&meta0, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, _, _] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));
    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(1), VarId(0)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(2)]),
            (0, &[VarId(2), VarId(3)]),
            (0, &[VarId(3), VarId(2)]),
        ],
        &table,
        &mut heap,
    );

    // Build Pred Def table
    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);
    pdt._print_defs(&heap, symbols);

    let (Addr(addr1), Addr(addr2)) = (heap.var_deref(0), heap.var_deref(2)) else {
        panic!()
    };
    assert_eq!(heap[addr1], heap[addr2]);

    let (Addr(addr1), Addr(addr2)) = (heap.var_deref(1), heap.var_deref(3)) else {
        panic!()
    };
    assert_eq!(heap[addr1], heap[addr2]);
}

/// Hypothesis 1
///     p(X,Y):- Var_0(X,Y).
///     Var_0(X,Y):- Var_1(X,Y).
///     Var_0(X,Y):- Var_2(X,Y).
///     Var_1(X,Y):- Var_0(X,Y).
///     Var_2(X,Y):- q(X), r(Y).
/// Hypothesis 2
///     p(X,Y):- Var_0(X,Y).
///     Var_3(X,Y):- Var_4(X,Y).
///     Var_3(X,Y):- Var_5(X,Y).
///     Var_4(X,Y):- Var_3(X,Y).
///     Var_5(X,Y):- q(X), r(Y).
#[test]
fn mutual_dependent() {
    // Create meta rules
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
    let meta_rules = [(&meta0, 2), (&meta1, 2)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    //Build hypotheses
    let mut heap = QueryHeap::new(&prog_heap);
    let [p, q, r] = get_const_ids(symbols, ["p", "q", "r"]);
    let [p, q, r] = [p, q, r].map(|con_id| heap.heap_push((Con, con_id)));
    let mut h1 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(0), VarId(1)]),
            (0, &[VarId(0), VarId(2)]),
            (0, &[VarId(1), VarId(0)]),
            (1, &[VarId(2), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );
    let mut h2 = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)]),
            (0, &[VarId(3), VarId(4)]),
            (0, &[VarId(3), VarId(5)]),
            (0, &[VarId(4), VarId(3)]),
            (1, &[VarId(5), Addr(q), Addr(r)]),
        ],
        &table,
        &mut heap,
    );

    // Build Pred Def table
    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut h1.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut h2.meta_subs, &table, symbols, &mut heap);
    pdt._print_defs(&heap, symbols);

    let (Addr(addr1), Addr(addr2)) = (heap.var_deref(0), heap.var_deref(3)) else {
        panic!()
    };
    assert_eq!(heap[addr1], heap[addr2]);

    let (Addr(addr1), Addr(addr2)) = (heap.var_deref(1), heap.var_deref(4)) else {
        panic!()
    };
    assert_eq!(heap[addr1], heap[addr2]);

    let (Addr(addr1), Addr(addr2)) = (heap.var_deref(2), heap.var_deref(5)) else {
        panic!()
    };
    assert_eq!(heap[addr1], heap[addr2]);
}

/// Each predicate of one definition is one predicate of the other, so
/// a mutually recursive pair does not merge into a definition of one
/// predicate, even where giving both variables its constant would make
/// the clauses the same.
#[test]
fn a_mutual_pair_is_not_one_predicate() {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta0 = parse_clause(&mut prog_heap, "P(X):-Q(X),{P,Q}.", symbols);
    let meta1 = parse_clause(&mut prog_heap, "P(X):-Q(X),R(X),[P,Q,R].", symbols);
    let meta_rules = [(&meta0, 1), (&meta1, 1)];
    let table = table_of(&prog_heap, &meta_rules.map(|(rule, _)| rule));

    let mut heap = QueryHeap::new(&prog_heap);
    let [p, x, y] = get_const_ids(symbols, ["p", "x", "y"]);
    let [p, x, y] = [p, x, y].map(|con_id| heap.heap_push((Con, con_id)));

    // c:-c,x.  c:-c,y.
    let mut single = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(0)] as &[VarBind]),
            (1, &[VarId(0), VarId(0), Addr(x)]),
            (1, &[VarId(0), VarId(0), Addr(y)]),
        ],
        &table,
        &mut heap,
    );
    // p1:-p2,x.  p2:-p1,y.
    let mut pair = build_hypothesis(
        meta_rules,
        [
            (0, &[Addr(p), VarId(1)] as &[VarBind]),
            (1, &[VarId(1), VarId(2), Addr(x)]),
            (1, &[VarId(2), VarId(1), Addr(y)]),
        ],
        &table,
        &mut heap,
    );

    let mut pdt = PredDefTable::default();
    pdt.extract_pred_defs_from_h(&mut single.meta_subs, &table, symbols, &mut heap);
    pdt.extract_pred_defs_from_h(&mut pair.meta_subs, &table, symbols, &mut heap);

    assert_eq!(pdt.len(), 2);
    assert_ne!(heap.var_deref(1), heap.var_deref(0));
    assert_ne!(heap.var_deref(2), heap.var_deref(0));
    assert_ne!(heap.var_deref(1), heap.var_deref(2));
}

/// One meta rule, its hypotheses each given as the bindings of its
/// clauses in slot order, all put through one table.
fn table_len(
    meta_rule: &str,
    constants: [&'static str; 6],
    hypotheses: &[&[&[VarBind]]],
) -> (usize, Vec<VarBind>) {
    let mut prog_heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta = parse_clause(&mut prog_heap, meta_rule, symbols);
    let offset = meta.meta_threshold().unwrap();
    let table = table_of(&prog_heap, &[&meta]);

    let mut heap = QueryHeap::new(&prog_heap);
    // `Addr(n)` in a hypothesis is the `n`th constant.
    let constants = get_const_ids(symbols, constants).map(|con_id| heap.heap_push((Con, con_id)));
    let mut pdt = PredDefTable::default();
    let mut vars = 0;
    for clauses in hypotheses {
        let mut h = ActiveHypothesis::default();
        for clause in *clauses {
            let binds: Vec<VarBind> = clause
                .iter()
                .map(|bind| match *bind {
                    Addr(constant) => Addr(constants[constant]),
                    VarId(var_id) => {
                        vars = vars.max(var_id + 1);
                        VarId(var_id)
                    }
                })
                .collect();
            let clause = build_hypothesis([(&meta, offset)], [(0, &binds)], &table, &mut heap);
            h.meta_subs.extend(clause.meta_subs.iter().cloned());
        }
        pdt.extract_pred_defs_from_h(&mut h.meta_subs, &table, symbols, &mut heap);
    }
    assert_table_has_no_duplicates(&pdt, &mut heap);
    (
        pdt.len(),
        (0..vars).map(|var| heap.var_deref(var)).collect(),
    )
}

const CONSTANTS: [&str; 6] = ["q", "r", "a", "b", "s", "t"];
const Q: VarBind = Addr(0);
const R: VarBind = Addr(1);
const A: VarBind = Addr(2);
const B: VarBind = Addr(3);
const S: VarBind = Addr(4);

/// `p(X):-q(X),r(X)` and `p(X):-r(X),q(X)` are one definition.
#[test]
fn a_reordered_body_is_the_same_definition() {
    let (len, vars) = table_len(
        "P(X):-Q(X),R(X),{P,Q,R}.",
        CONSTANTS,
        &[&[&[VarId(0), Q, R]], &[&[VarId(1), R, Q]]],
    );
    assert_eq!(len, 1);
    assert_eq!(vars[0], vars[1]);
}

/// Without a symmetry the same bindings swapped are another clause.
#[test]
fn a_reordering_that_is_no_symmetry_is_another_definition() {
    let (len, _) = table_len(
        "P(X,Y):-Q(X,Z),R(Z,Y),{P,Q,R}.",
        CONSTANTS,
        &[&[&[VarId(0), Q, R]], &[&[VarId(1), R, Q]]],
    );
    assert_eq!(len, 2);
}

/// The symmetry of `P(X,Y,Z):-C(Z,A),D(Z,B),Q(X,Y)` moves each constant
/// with its literal: swapping the predicates alone is another clause.
#[test]
fn a_symmetry_moves_whole_literals() {
    // Slots: P, C, A, D, B, Q.
    let rule = "P(X,Y,Z):-C(Z,A),D(Z,B),Q(X,Y),{P,Q,C,D,A,B}.";
    let written: &[VarBind] = &[VarId(0), Q, A, R, B, S];
    let (len, vars) = table_len(
        rule,
        CONSTANTS,
        &[&[written], &[&[VarId(1), R, B, Q, A, S]]],
    );
    assert_eq!(len, 1);
    assert_eq!(vars[0], vars[1]);

    let (len, _) = table_len(
        rule,
        CONSTANTS,
        &[&[written], &[&[VarId(1), R, A, Q, B, S]]],
    );
    assert_eq!(len, 2);
}

/// Every clause of a definition may be reordered on its own.
#[test]
fn each_clause_is_reordered_separately() {
    let (len, vars) = table_len(
        "P(X):-Q(X),R(X),{P,Q,R}.",
        CONSTANTS,
        &[
            &[&[VarId(0), Q, R], &[VarId(0), A, B]],
            &[&[VarId(1), B, A], &[VarId(1), Q, R]],
            &[&[VarId(2), R, Q], &[VarId(2), B, A]],
        ],
    );
    assert_eq!(len, 1);
    assert_eq!(vars[0], vars[1]);
    assert_eq!(vars[0], vars[2]);
}

/// A recursive call is reordered like any other literal.
#[test]
fn a_reordered_recursive_clause_is_the_same_definition() {
    let (len, vars) = table_len(
        "P(X):-Q(X),R(X),{P,Q,R}.",
        CONSTANTS,
        &[&[&[VarId(0), VarId(0), Q]], &[&[VarId(1), Q, VarId(1)]]],
    );
    assert_eq!(len, 1);
    assert_eq!(vars[0], vars[1]);
}

/// Three predicates defined together: `u:-v,w`, `v:-u,q`, `w:-u,r`.
/// With the first body reordered, pairing it as written takes `v` for
/// `w`, which the other clauses rule out, so the pairing has to be made
/// the other way.
#[test]
fn a_pairing_with_two_sets_of_bindings_tries_both() {
    let (len, vars) = table_len(
        "P(X):-Q(X),R(X),{P,Q,R}.",
        CONSTANTS,
        &[
            &[
                &[VarId(0), VarId(1), VarId(2)],
                &[VarId(1), VarId(0), Q],
                &[VarId(2), VarId(0), R],
            ],
            &[
                &[VarId(3), VarId(5), VarId(4)],
                &[VarId(4), VarId(3), Q],
                &[VarId(5), R, VarId(3)],
            ],
        ],
    );
    assert_eq!(len, 1);
    assert_eq!(vars[..3], vars[3..]);
}

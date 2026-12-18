use super::*;
use crate::app::SymbolDB;
use crate::heap::{Heap, Tag::Con};
use crate::test_helpers::test_symbols;
use smallvec::smallvec;

/// Build a `Proof` with no goals (so it never actually resolves anything)
/// whose hypothesis holds `meta_subs`. Good enough to exercise
/// [`extract_hypothesis`], which only ever reads those.
fn proof_with_hypothesis<'a>(proof_heap: &QueryHeap, meta_subs: Vec<MetaSub>) -> Proof<'a> {
    let mut proof = Proof::new(proof_heap, &[]);
    proof.hypothesis.meta_subs = meta_subs.into();
    proof
}

/// A program heap holding the meta rule `P(X,Y):-Q(X,Y)`, the table to
/// look it up in, and its arena index. Its substitutions are `[P, Q]`.
fn prog_with_meta_rule() -> (ProgramHeap, Program, usize) {
    let mut prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let meta = crate::test_helpers::parse_clause(&mut prog, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
    let mut table = Program::new();
    let symbol_arity = prog.symbol_arity(meta.head());
    table
        .add_clause_to_predicate(meta.clone(), symbol_arity)
        .unwrap();
    let clause_idx = crate::test_helpers::clause_index(&table, &meta);
    (prog, table, clause_idx)
}

#[test]
fn clone_var_reg_reuses_var_map_for_repeated_unbound_variable() {
    let mut proof_heap = QueryHeap::new(&[]);
    let v = proof_heap.new_var(VarReg::UNBOUND);
    let mut dst = QueryHeap::detached();
    let mut var_map = HashMap::new();

    let first = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut var_map);
    let second = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut var_map);

    assert!(
        first.is_var(),
        "an unbound variable should clone to another variable"
    );
    assert_eq!(
            first, second,
            "repeated occurrences of the same source variable must map to the same destination variable"
        );
}

#[test]
fn clone_var_reg_clones_a_direct_address_binding() {
    let symbols = test_symbols();
    let mut proof_heap = QueryHeap::new(&[]);
    let sym = symbols.insert_const("q");
    let addr_q = proof_heap.heap_push((Con, sym));

    let mut dst = QueryHeap::detached();
    let mut var_map = HashMap::new();

    let cloned = clone_var_reg(
        &mut dst,
        &proof_heap,
        VarReg::from_addr(addr_q),
        &mut var_map,
    );

    assert!(cloned.is_addr());
    assert_eq!(dst[cloned.value()], (Con, sym));
}

#[test]
fn clone_var_reg_inlines_a_variable_bound_since_the_meta_sub_was_recorded() {
    let symbols = test_symbols();
    // Simulates a MetaSub recorded while an arg register was still an
    // unbound variable, with the proof later binding that variable to an
    // address before extraction runs.
    let mut proof_heap = QueryHeap::new(&[]);
    let sym = symbols.insert_const("p");
    let addr_p = proof_heap.heap_push((Con, sym));
    let v = proof_heap.new_var(VarReg::UNBOUND);
    proof_heap.bind(v, Addr(addr_p));

    let mut dst = QueryHeap::detached();
    let mut var_map = HashMap::new();

    let cloned = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut var_map);

    assert!(
        cloned.is_addr(),
        "a variable bound to an address must be inlined, not left as a stale variable reference"
    );
    assert_eq!(dst[cloned.value()], (Con, sym));
}

#[test]
fn clone_meta_sub_preserves_clause_idx_and_translates_subs() {
    let mut proof_heap = QueryHeap::new(&[]);
    let v1 = proof_heap.new_var(VarReg::UNBOUND);
    let v2 = proof_heap.new_var(VarReg::UNBOUND);
    let meta_sub = MetaSub {
        clause_idx: 7,
        bindings: smallvec![VarReg::from_var(v1), VarReg::from_var(v2)],
    };

    let mut dst = QueryHeap::detached();
    let mut var_map = HashMap::new();
    let cloned = clone_meta_sub(&mut dst, &proof_heap, &meta_sub, &mut var_map);

    assert_eq!(cloned.clause_idx, 7);
    assert_eq!(cloned.bindings.len(), 2);
    assert!(cloned.bindings[0].is_var() && cloned.bindings[1].is_var());
    assert_ne!(
        cloned.bindings[0], cloned.bindings[1],
        "distinct source variables should map to distinct destination variables"
    );
}

#[test]
fn extract_hypothesis_keeps_constant_headed_clauses() {
    // `p(X,Y):-q(X,Y)` and `p(X,Y):-Var(X,Y)`: neither head is a
    // predicate variable, so neither is lifted -- not even the second,
    // whose only predicate variable is in its body.
    let (prog, table, clause_idx) = prog_with_meta_rule();
    let mut proof_heap = QueryHeap::new(&prog);
    let p = proof_heap.heap_push((Con, test_symbols().insert_const("p")));
    let q = proof_heap.heap_push((Con, test_symbols().insert_const("q")));
    let body_var = proof_heap.new_var(VarReg::UNBOUND);
    let meta_subs = vec![
        MetaSub {
            clause_idx,
            bindings: smallvec![VarReg::from_addr(p), VarReg::from_addr(q)],
        },
        MetaSub {
            clause_idx,
            bindings: smallvec![VarReg::from_addr(p), VarReg::from_var(body_var)],
        },
    ];

    let proof = proof_with_hypothesis(&proof_heap, meta_subs);
    let mut dst = QueryHeap::detached();
    let (hypothesis, pred_defs) = extract_hypothesis(&proof, &proof_heap, &mut dst, &table);

    assert!(pred_defs.is_empty());
    assert_eq!(hypothesis.len(), 2);
    assert_eq!(hypothesis[0].clause_idx, clause_idx);
    // Only the three constant substitution terms land on `dst`.
    assert_eq!(dst.cells.len(), 3);
}

#[test]
fn extract_hypothesis_lifts_predicate_variable_headed_clauses() {
    // `Var(X,Y):-Var(X,Y)` -- the head predicate is a variable, so the
    // clause is lifted into a PredDef, and the variable repeated in its
    // MetaSub must land on a single destination variable (the shared
    // `var_map`).
    let (prog, table, clause_idx) = prog_with_meta_rule();
    let mut proof_heap = QueryHeap::new(&prog);
    let pred_var = proof_heap.new_var(VarReg::UNBOUND);
    let meta_sub = MetaSub {
        clause_idx,
        bindings: smallvec![VarReg::from_var(pred_var), VarReg::from_var(pred_var)],
    };

    let proof = proof_with_hypothesis(&proof_heap, vec![meta_sub]);
    let mut dst = QueryHeap::detached();
    let (hypothesis, pred_defs) = extract_hypothesis(&proof, &proof_heap, &mut dst, &table);

    assert!(
        hypothesis.is_empty(),
        "a predicate-variable-headed clause should be lifted into a PredDef"
    );
    assert_eq!(pred_defs.len(), 1);
    assert_eq!(pred_defs[0].meta_subs.len(), 1);

    let bindings = &pred_defs[0].meta_subs[0].bindings;
    assert_eq!(bindings.len(), 2);
    assert!(
        bindings[0].is_var(),
        "an unbound predicate clones to a variable"
    );
    assert_eq!(
        bindings[0], bindings[1],
        "repeated occurrences of one proof variable must share one \
             destination variable"
    );
}

#[test]
fn extract_hypothesis_uses_a_fresh_var_map_each_call() {
    // Two "solutions" of the same proof can legitimately reuse the same
    // proof-heap var id (backtracking resets and reassigns registers).
    // Each call to `extract_hypothesis` must still land on a distinct
    // destination variable rather than aliasing the two solutions.
    let (prog, table, clause_idx) = prog_with_meta_rule();
    let mut proof_heap = QueryHeap::new(&prog);
    let pred_var = proof_heap.new_var(VarReg::UNBOUND);
    let q = proof_heap.heap_push((Con, test_symbols().insert_const("q")));
    let meta_sub = MetaSub {
        clause_idx,
        bindings: smallvec![VarReg::from_var(pred_var), VarReg::from_addr(q)],
    };

    let mut dst = QueryHeap::detached();

    let proof1 = proof_with_hypothesis(&proof_heap, vec![meta_sub.clone()]);
    let (_, pred_defs1) = extract_hypothesis(&proof1, &proof_heap, &mut dst, &table);

    let proof2 = proof_with_hypothesis(&proof_heap, vec![meta_sub]);
    let (_, pred_defs2) = extract_hypothesis(&proof2, &proof_heap, &mut dst, &table);

    let var1 = pred_defs1[0].meta_subs[0].bindings[0];
    let var2 = pred_defs2[0].meta_subs[0].bindings[0];

    assert_ne!(
        var1, var2,
        "each proof solution should get a distinct destination variable, \
             even though both reference the same proof-heap var id"
    );
}

#[test]
fn a_search_stops_once_the_collector_has_hung_up() {
    use crate::{app::App, ResolutionConfig};

    // `p` has a proof at every depth, so the search only ends early if the
    // failed send ends it.
    let mut app = App::default().load_code("p.\np:-p.").unwrap();
    let goal = crate::test_helpers::parse_clause(&mut app.prog_heap, "p.", &app.symbols).head();
    let config = ResolutionConfig::default().max_depth(1_000_000);
    let state = AppState::new(&app.program, &app.symbols, config);

    let (tx, rx) = mpsc::sync_channel(1);
    drop(rx);
    generalise_thread(goal, state, &app.prog_heap, &tx);
}

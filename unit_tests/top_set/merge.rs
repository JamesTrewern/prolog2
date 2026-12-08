use super::*;
use crate::app::SymbolDB;
use crate::heap::Tag::{Comp, Con};
use smallvec::smallvec;

/// A program of the calling test's own. Merging invents symbols, after
/// which no constant may be interned, so these tests cannot use the
/// program the rest of the test binary shares.
fn test_prog() -> &'static ProgramHeap {
    thread_local! {
        static PROG: &'static ProgramHeap = Box::leak(Box::new(ProgramHeap::new()));
    }
    PROG.with(|prog| *prog)
}

/// [`merge_messages`] with nothing to say of the search's progress.
fn merge(
    results: Vec<HypothesisMsg>,
    heap: &ProgramHeap,
    symbols: &SymbolDB,
) -> (Vec<Cell>, PackedMetaSubGroups, PredDefTable) {
    // No meta clauses, so no symmetries.
    merge_messages(results, &PredicateTable::new(), symbols, heap, &"")
}

/// A fresh, 0-indexed thread-local heap to build a test's clauses and
/// predicate definitions against.
fn thread_heap() -> QueryHeap<'static> {
    QueryHeap::new(test_prog(), None)
}

/// Deconstruct a per-hypothesis heap into the `(cells, var_regs)` pair
/// `generalise_thread` actually sends.
fn parts(heap: QueryHeap<'static>) -> (Vec<Cell>, Vec<VarReg>) {
    (heap.cells, heap.var_regs)
}

#[test]
fn merge_grounds_a_pred_defs_variable() {
    let mut heap = thread_heap();
    let pred_var = heap.new_var(VarReg::UNBOUND);
    let meta_sub = MetaSub {
        clause_idx: 0,
        bindings: smallvec![VarReg::from_var(pred_var)],
    };
    let pred_def = PredDef::new(smallvec![meta_sub]);

    // The hypothesis is left empty: only the definition is under test.
    let (cells, _, pdt) = merge(
        vec![(SmallVec::new(), vec![pred_def], parts(heap))],
        test_prog(),
        &SymbolDB::new(),
    );

    // The only cell is the constant coined for the predicate.
    assert_eq!(cells.len(), 1);
    assert_eq!(cells[0].0, Con);

    assert_eq!(pdt.len(), 1);
    assert_eq!(
        pdt.get(0).get(0).bindings().next().unwrap(),
        VarReg::from_addr(0)
    );
}

#[test]
fn merge_grounds_each_messages_predicate_variable_independently() {
    // Two messages, each inventing an unrelated nullary predicate and
    // each numbering its own predicate variable from 0 -- exercising
    // that the scratch window gets reset between messages rather than
    // leaking a stale binding from the first message into the second.
    let make_message = |clause_idx: usize| {
        let mut heap = thread_heap();
        let pred_var = heap.new_var(VarReg::UNBOUND);
        heap.heap_push((Comp, 1));
        heap.heap_push((Var, pred_var));
        let meta_sub = MetaSub {
            clause_idx,
            bindings: smallvec![VarReg::from_var(pred_var)],
        };
        let pred_def = PredDef::new(smallvec![meta_sub]);
        (SmallVec::new(), vec![pred_def], parts(heap))
    };

    let (cells, _, pdt) = merge(
        vec![make_message(0), make_message(1)],
        test_prog(),
        &SymbolDB::new(),
    );

    assert_eq!(
        pdt.len(),
        2,
        "distinct clause_idxs should not unify together"
    );
    for (i, cell) in cells.iter().enumerate() {
        assert_ne!(cell.0, Var, "cell {i} ({cell:?}) should have been grounded");
    }

    // Each message coined its own fresh constant; they must not alias.
    let (first_const_addr, _) = pdt
        .get(0)
        .get(0)
        .bindings()
        .next()
        .unwrap()
        .get_bind()
        .and_then(|b| if let Addr(a) = b { Some((a, ())) } else { None })
        .expect("first pred_def's binding should be a resolved address");
    let (second_const_addr, _) = pdt
        .get(1)
        .get(0)
        .bindings()
        .next()
        .unwrap()
        .get_bind()
        .and_then(|b| if let Addr(a) = b { Some((a, ())) } else { None })
        .expect("second pred_def's binding should be a resolved address");
    assert_ne!(cells[first_const_addr], cells[second_const_addr]);
}

#[test]
fn merge_shifts_substitution_addresses_between_messages() {
    let symbols = &SymbolDB::new();
    let sym_p = symbols.set_const("merge_test_shift_p");
    let sym_q = symbols.set_const("merge_test_shift_q");

    let message = |sym: usize| {
        let mut heap = thread_heap();
        let addr = heap.heap_push((Con, sym));
        let meta_sub = MetaSub {
            clause_idx: 0,
            bindings: smallvec![VarReg::from_addr(addr)],
        };
        (smallvec![meta_sub], Vec::new(), parts(heap))
    };

    let (cells, hypotheses, _) = merge(vec![message(sym_p), message(sym_q)], test_prog(), symbols);

    assert_eq!(cells, vec![(Con, sym_p), (Con, sym_q)]);
    assert_eq!(
        hypotheses.len(),
        2,
        "different constants are different hypotheses"
    );
    assert_eq!(
        hypotheses.get(0).get(0).bindings().next().unwrap(),
        VarReg::from_addr(0),
        "first message is not shifted"
    );
    assert_eq!(
        hypotheses.get(1).get(0).bindings().next().unwrap(),
        VarReg::from_addr(1),
        "second message's substitution should be shifted past the first message's cells"
    );
}

#[test]
fn merge_drops_duplicate_hypotheses_found_across_messages() {
    let symbols = &SymbolDB::new();
    let sym_p = symbols.set_const("merge_test_dup_p");

    let message = || {
        let mut heap = thread_heap();
        let addr = heap.heap_push((Con, sym_p));
        let meta_sub = MetaSub {
            clause_idx: 0,
            bindings: smallvec![VarReg::from_addr(addr)],
        };
        (smallvec![meta_sub], Vec::new(), parts(heap))
    };

    let (cells, hypotheses, _) = merge(vec![message(), message()], test_prog(), symbols);

    assert_eq!(
        hypotheses.len(),
        1,
        "the second message's identical hypothesis should be deduplicated"
    );
    // The duplicate's term is found in the index, not copied again.
    assert_eq!(cells.len(), 1);
}

#[test]
fn merge_stores_a_term_named_by_several_messages_once() {
    let symbols = &SymbolDB::new();
    let sym_p = symbols.set_const("merge_test_share_p");

    // Different meta clauses, so the hypotheses differ, but the same
    // constant.
    let message = |clause_idx: usize| {
        let mut heap = thread_heap();
        let addr = heap.heap_push((Con, sym_p));
        let meta_sub = MetaSub {
            clause_idx,
            bindings: smallvec![VarReg::from_addr(addr)],
        };
        (smallvec![meta_sub], Vec::new(), parts(heap))
    };

    let (cells, hypotheses, _) = merge(vec![message(0), message(1)], test_prog(), symbols);

    assert_eq!(cells, vec![(Con, sym_p)]);
    assert_eq!(hypotheses.len(), 2);
    assert_eq!(
        hypotheses.get(0).get(0).bindings().next().unwrap(),
        hypotheses.get(1).get(0).bindings().next().unwrap()
    );
}

#[test]
fn merge_reuses_a_constant_inside_an_earlier_compound_term() {
    let symbols = &SymbolDB::new();
    let sym_f = symbols.set_const("merge_test_sub_f");
    let sym_a = symbols.set_const("merge_test_sub_a");

    // `f(a)`, then `a` on its own.
    let mut compound = thread_heap();
    let f_a = compound.heap_push((Comp, 2));
    compound.heap_push((Con, sym_f));
    compound.heap_push((Con, sym_a));
    let first = MetaSub {
        clause_idx: 0,
        bindings: smallvec![VarReg::from_addr(f_a)],
    };

    let mut constant = thread_heap();
    let a = constant.heap_push((Con, sym_a));
    let second = MetaSub {
        clause_idx: 0,
        bindings: smallvec![VarReg::from_addr(a)],
    };

    let (cells, hypotheses, _) = merge(
        vec![
            (smallvec![first], Vec::new(), parts(compound)),
            (smallvec![second], Vec::new(), parts(constant)),
        ],
        test_prog(),
        symbols,
    );

    assert_eq!(cells, vec![(Comp, 2), (Con, sym_f), (Con, sym_a)]);
    assert_eq!(hypotheses.len(), 2);
    assert_eq!(
        hypotheses.get(1).get(0).bindings().next().unwrap(),
        VarReg::from_addr(2),
        "`a` should reuse the argument cell of `f(a)`"
    );
}

#[test]
#[should_panic(expected = "Not all variable predicates given constant terms")]
fn merge_panics_if_a_ref_cell_survives_grounding() {
    // A term holding a variable that no pred_def grounds must trip the
    // same guard `learn` relies on never firing.
    let symbols = &SymbolDB::new();
    let sym_f = symbols.set_const("merge_test_stray_f");
    let mut heap = thread_heap();
    let stray_var = heap.new_var(VarReg::UNBOUND);
    let term = heap.heap_push((Comp, 2));
    heap.heap_push((Con, sym_f));
    heap.heap_push((Var, stray_var));
    let meta_sub = MetaSub {
        clause_idx: 0,
        bindings: smallvec![VarReg::from_addr(term)],
    };

    let _ = merge(
        vec![(smallvec![meta_sub], Vec::new(), parts(heap))],
        test_prog(),
        symbols,
    );
}

#[test]
#[should_panic(expected = "Not all variable predicates given constant terms")]
fn merge_panics_if_a_hypothesis_stays_unbound() {
    // A hypothesis variable still unbound after the definition inserts
    // names an invented predicate that nothing defined.
    let mut heap = thread_heap();
    let stray_var = heap.new_var(VarReg::UNBOUND);
    let meta_sub = MetaSub {
        clause_idx: 0,
        bindings: smallvec![VarReg::from_var(stray_var)],
    };

    let _ = merge(
        vec![(smallvec![meta_sub], Vec::new(), parts(heap))],
        test_prog(),
        &SymbolDB::new(),
    );
}

/// `p:-q,r` and `p:-r,q` from `P(X):-Q(X),R(X)` are one hypothesis; from
/// chain, which has no symmetry, they are two.
#[test]
fn merge_drops_a_hypothesis_that_is_another_with_a_body_reordered() {
    use crate::{parser::_build_clause, program::Clause};

    let mut prog = ProgramHeap::new();
    let symbol_db = &SymbolDB::new();
    let rules = [
        _build_clause(&mut prog, "P(X):-Q(X),R(X),{P,Q,R}.", symbol_db),
        _build_clause(&mut prog, "P(X,Y):-Q(X,Z),R(Z,Y),{P,Q,R}.", symbol_db),
    ];
    let symbols = ["p", "q", "r"].map(|name| symbol_db.set_const(name));
    let prog: &'static ProgramHeap = Box::leak(Box::new(prog));
    let mut table = PredicateTable::new();
    for rule in &rules {
        table
            .add_clause_to_predicate(rule.clone(), prog.symbol_arity(rule.head()))
            .unwrap();
    }

    let merged = |rule: &Clause| {
        let id = rule.meta_data.as_ref().unwrap().id;
        let clause_idx = table.index_of(table.get_meta_clause(id).unwrap()).unwrap();
        let message = |order: [usize; 3]| {
            // As a worker sends it: addressed past the program's cells.
            let mut heap = QueryHeap::detached();
            let bindings = order
                .iter()
                .map(|&symbol| VarReg::from_addr(heap.heap_push((Con, symbols[symbol]))))
                .collect();
            (
                smallvec![MetaSub {
                    clause_idx,
                    bindings
                }],
                Vec::new(),
                parts(heap),
            )
        };
        let messages = vec![message([0, 1, 2]), message([0, 2, 1])];
        let (_, hypotheses, _) = merge_messages(messages, &table, symbol_db, prog, &"");
        hypotheses.len()
    };

    assert_eq!(merged(&rules[0]), 1);
    assert_eq!(merged(&rules[1]), 2);
}

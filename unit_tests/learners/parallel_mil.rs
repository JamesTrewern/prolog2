mod extraction_tests {
    use super::super::*;
    use crate::heap::test_prog;
    use crate::heap::{Heap, Tag::Con};
    use smallvec::smallvec;

    /// Build a `Proof` with no goals (so it never actually resolves anything)
    /// whose hypothesis holds `meta_subs`. Good enough to exercise
    /// [`extract_hypothesis`], which only ever reads those.
    fn proof_with_hypothesis<'a>(proof_heap: &QueryHeap, meta_subs: Vec<MetaSub>) -> Proof<'a> {
        let mut proof = Proof::new(proof_heap, &[]);
        proof.hypothesis.meta_subs = meta_subs;
        proof
    }

    /// A program heap holding the meta rule `P(X,Y):-Q(X,Y)`, the table to
    /// look it up in, and its arena index. Its substitutions are `[P, Q]`.
    fn prog_with_meta_rule() -> (ProgramHeap, PredicateTable, usize) {
        let mut prog = ProgramHeap::new();
        let meta = crate::parser::_build_clause(&mut prog, "P(X,Y):-Q(X,Y),{P,Q}.");
        let id = meta.meta_data.as_ref().unwrap().id;
        let mut table = PredicateTable::new();
        let symbol_arity = prog.symbol_arity(meta.head());
        table.add_clause_to_predicate(meta, symbol_arity).unwrap();
        let clause_idx = table.index_of(table.get_meta_clause(id).unwrap()).unwrap();
        (prog, table, clause_idx)
    }

    #[test]
    fn clone_var_reg_reuses_ref_map_for_repeated_unbound_variable() {
        let prog = test_prog();
        let mut proof_heap = QueryHeap::new(prog, None);
        let v = proof_heap.new_var(VarReg::UNBOUND);
        let mut dst = QueryHeap::detached(prog);
        let mut ref_map = HashMap::new();

        let first = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut ref_map);
        let second = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut ref_map);

        assert!(
            first.var(),
            "an unbound variable should clone to another variable"
        );
        assert_eq!(
            first, second,
            "repeated occurrences of the same source variable must map to the same destination variable"
        );
    }

    #[test]
    fn clone_var_reg_clones_a_direct_address_binding() {
        let prog = test_prog();
        let mut proof_heap = QueryHeap::new(prog, None);
        let sym = prog.symbols().set_const("q");
        let addr_q = proof_heap.heap_push((Con, sym));

        let mut dst = QueryHeap::detached(prog);
        let mut ref_map = HashMap::new();

        let cloned = clone_var_reg(
            &mut dst,
            &proof_heap,
            VarReg::from_addr(addr_q),
            &mut ref_map,
        );

        assert!(cloned.addr());
        assert_eq!(dst[cloned.value()], (Con, sym));
    }

    #[test]
    fn clone_var_reg_inlines_a_variable_bound_since_the_meta_sub_was_recorded() {
        let prog = test_prog();
        // Simulates a MetaSub recorded while an arg register was still an
        // unbound variable, with the proof later binding that variable to an
        // address before extraction runs.
        let mut proof_heap = QueryHeap::new(prog, None);
        let sym = prog.symbols().set_const("p");
        let addr_p = proof_heap.heap_push((Con, sym));
        let v = proof_heap.new_var(VarReg::UNBOUND);
        proof_heap.bind(v, Addr(addr_p));

        let mut dst = QueryHeap::detached(prog);
        let mut ref_map = HashMap::new();

        let cloned = clone_var_reg(&mut dst, &proof_heap, VarReg::from_var(v), &mut ref_map);

        assert!(
            cloned.addr(),
            "a variable bound to an address must be inlined, not left as a stale variable reference"
        );
        assert_eq!(dst[cloned.value()], (Con, sym));
    }

    #[test]
    fn clone_meta_sub_preserves_clause_idx_and_translates_subs() {
        let prog = test_prog();
        let mut proof_heap = QueryHeap::new(prog, None);
        let v1 = proof_heap.new_var(VarReg::UNBOUND);
        let v2 = proof_heap.new_var(VarReg::UNBOUND);
        let meta_sub = MetaSub {
            clause_idx: 7,
            subs: smallvec![VarReg::from_var(v1), VarReg::from_var(v2)],
        };

        let mut dst = QueryHeap::detached(prog);
        let mut ref_map = HashMap::new();
        let cloned = clone_meta_sub(&mut dst, &proof_heap, &meta_sub, &mut ref_map);

        assert_eq!(cloned.clause_idx, 7);
        assert_eq!(cloned.subs.len(), 2);
        assert!(cloned.subs[0].var() && cloned.subs[1].var());
        assert_ne!(
            cloned.subs[0], cloned.subs[1],
            "distinct source variables should map to distinct destination variables"
        );
    }

    #[test]
    fn extract_hypothesis_keeps_constant_headed_clauses() {
        // `p(X,Y):-q(X,Y)` and `p(X,Y):-Var(X,Y)`: neither head is a
        // predicate variable, so neither is lifted -- not even the second,
        // whose only predicate variable is in its body.
        let (prog, table, clause_idx) = prog_with_meta_rule();
        let mut proof_heap = QueryHeap::new(&prog, None);
        let p = proof_heap.heap_push((Con, prog.symbols().set_const("p")));
        let q = proof_heap.heap_push((Con, prog.symbols().set_const("q")));
        let body_var = proof_heap.new_var(VarReg::UNBOUND);
        let meta_subs = vec![
            MetaSub {
                clause_idx,
                subs: smallvec![VarReg::from_addr(p), VarReg::from_addr(q)],
            },
            MetaSub {
                clause_idx,
                subs: smallvec![VarReg::from_addr(p), VarReg::from_var(body_var)],
            },
        ];

        let proof = proof_with_hypothesis(&proof_heap, meta_subs);
        let mut dst = QueryHeap::detached(&prog);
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
        // `ref_map`).
        let (prog, table, clause_idx) = prog_with_meta_rule();
        let mut proof_heap = QueryHeap::new(&prog, None);
        let pred_var = proof_heap.new_var(VarReg::UNBOUND);
        let meta_sub = MetaSub {
            clause_idx,
            subs: smallvec![VarReg::from_var(pred_var), VarReg::from_var(pred_var)],
        };

        let proof = proof_with_hypothesis(&proof_heap, vec![meta_sub]);
        let mut dst = QueryHeap::detached(&prog);
        let (hypothesis, pred_defs) = extract_hypothesis(&proof, &proof_heap, &mut dst, &table);

        assert!(
            hypothesis.is_empty(),
            "a predicate-variable-headed clause should be lifted into a PredDef"
        );
        assert_eq!(pred_defs.len(), 1);
        assert_eq!(pred_defs[0].meta_subs.len(), 1);

        let subs = &pred_defs[0].meta_subs[0].subs;
        assert_eq!(subs.len(), 2);
        assert!(subs[0].var(), "an unbound predicate clones to a variable");
        assert_eq!(
            subs[0], subs[1],
            "repeated occurrences of one proof variable must share one \
             destination variable"
        );
    }

    #[test]
    fn extract_hypothesis_uses_a_fresh_ref_map_each_call() {
        // Two "solutions" of the same proof can legitimately reuse the same
        // proof-heap var id (backtracking resets and reassigns registers).
        // Each call to `extract_hypothesis` must still land on a distinct
        // destination variable rather than aliasing the two solutions.
        let (prog, table, clause_idx) = prog_with_meta_rule();
        let mut proof_heap = QueryHeap::new(&prog, None);
        let pred_var = proof_heap.new_var(VarReg::UNBOUND);
        let q = proof_heap.heap_push((Con, prog.symbols().set_const("q")));
        let meta_sub = MetaSub {
            clause_idx,
            subs: smallvec![VarReg::from_var(pred_var), VarReg::from_addr(q)],
        };

        let mut dst = QueryHeap::detached(&prog);

        let proof1 = proof_with_hypothesis(&proof_heap, vec![meta_sub.clone()]);
        let (_, pred_defs1) = extract_hypothesis(&proof1, &proof_heap, &mut dst, &table);

        let proof2 = proof_with_hypothesis(&proof_heap, vec![meta_sub]);
        let (_, pred_defs2) = extract_hypothesis(&proof2, &proof_heap, &mut dst, &table);

        let var1 = pred_defs1[0].meta_subs[0].subs[0];
        let var2 = pred_defs2[0].meta_subs[0].subs[0];

        assert_ne!(
            var1, var2,
            "each proof solution should get a distinct destination variable, \
             even though both reference the same proof-heap var id"
        );
    }
}

mod merge_tests {
    use super::super::*;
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

    /// [`merge_thread_results`] with the progress-reporting arguments filled
    /// in: these tests supply every message up front, so the number of
    /// examples searched is simply the message count.
    fn merge(
        results: Vec<HypothesisMsg>,
        heap: &ProgramHeap,
    ) -> (Vec<Cell>, PackedMetaSubGroups, PredDefTable) {
        let total = results.len();
        // No meta clauses, so no symmetries.
        merge_thread_results(
            results,
            &PredicateTable::new(),
            heap,
            total,
            &AtomicUsize::new(total),
        )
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
            subs: smallvec![VarReg::from_var(pred_var)],
        };
        let pred_def = PredDef::new(smallvec![meta_sub]);

        // The hypothesis is left empty: only the definition is under test.
        let (cells, _, pdt) = merge(
            vec![(SmallVec::new(), vec![pred_def], parts(heap))],
            test_prog(),
        );

        // The only cell is the constant coined for the predicate.
        assert_eq!(cells.len(), 1);
        assert_eq!(cells[0].0, Con);

        assert_eq!(pdt.len(), 1);
        assert_eq!(
            pdt.get(0).get(0).subs().next().unwrap(),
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
                subs: smallvec![VarReg::from_var(pred_var)],
            };
            let pred_def = PredDef::new(smallvec![meta_sub]);
            (SmallVec::new(), vec![pred_def], parts(heap))
        };

        let (cells, _, pdt) = merge(vec![make_message(0), make_message(1)], test_prog());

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
            .subs()
            .next()
            .unwrap()
            .get_bind()
            .and_then(|b| if let Addr(a) = b { Some((a, ())) } else { None })
            .expect("first pred_def's binding should be a resolved address");
        let (second_const_addr, _) = pdt
            .get(1)
            .get(0)
            .subs()
            .next()
            .unwrap()
            .get_bind()
            .and_then(|b| if let Addr(a) = b { Some((a, ())) } else { None })
            .expect("second pred_def's binding should be a resolved address");
        assert_ne!(cells[first_const_addr], cells[second_const_addr]);
    }

    #[test]
    fn merge_shifts_substitution_addresses_between_messages() {
        let prog = test_prog();
        let sym_p = prog.symbols().set_const("merge_test_shift_p");
        let sym_q = prog.symbols().set_const("merge_test_shift_q");

        let message = |sym: usize| {
            let mut heap = thread_heap();
            let addr = heap.heap_push((Con, sym));
            let meta_sub = MetaSub {
                clause_idx: 0,
                subs: smallvec![VarReg::from_addr(addr)],
            };
            (smallvec![meta_sub], Vec::new(), parts(heap))
        };

        let (cells, hypotheses, _) = merge(vec![message(sym_p), message(sym_q)], test_prog());

        assert_eq!(cells, vec![(Con, sym_p), (Con, sym_q)]);
        assert_eq!(
            hypotheses.len(),
            2,
            "different constants are different hypotheses"
        );
        assert_eq!(
            hypotheses.get(0).get(0).subs().next().unwrap(),
            VarReg::from_addr(0),
            "first message is not shifted"
        );
        assert_eq!(
            hypotheses.get(1).get(0).subs().next().unwrap(),
            VarReg::from_addr(1),
            "second message's substitution should be shifted past the first message's cells"
        );
    }

    #[test]
    fn merge_drops_duplicate_hypotheses_found_across_messages() {
        let prog = test_prog();
        let sym_p = prog.symbols().set_const("merge_test_dup_p");

        let message = || {
            let mut heap = thread_heap();
            let addr = heap.heap_push((Con, sym_p));
            let meta_sub = MetaSub {
                clause_idx: 0,
                subs: smallvec![VarReg::from_addr(addr)],
            };
            (smallvec![meta_sub], Vec::new(), parts(heap))
        };

        let (cells, hypotheses, _) = merge(vec![message(), message()], test_prog());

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
        let prog = test_prog();
        let sym_p = prog.symbols().set_const("merge_test_share_p");

        // Different meta clauses, so the hypotheses differ, but the same
        // constant.
        let message = |clause_idx: usize| {
            let mut heap = thread_heap();
            let addr = heap.heap_push((Con, sym_p));
            let meta_sub = MetaSub {
                clause_idx,
                subs: smallvec![VarReg::from_addr(addr)],
            };
            (smallvec![meta_sub], Vec::new(), parts(heap))
        };

        let (cells, hypotheses, _) = merge(vec![message(0), message(1)], test_prog());

        assert_eq!(cells, vec![(Con, sym_p)]);
        assert_eq!(hypotheses.len(), 2);
        assert_eq!(
            hypotheses.get(0).get(0).subs().next().unwrap(),
            hypotheses.get(1).get(0).subs().next().unwrap()
        );
    }

    #[test]
    fn merge_reuses_a_constant_inside_an_earlier_compound_term() {
        let prog = test_prog();
        let sym_f = prog.symbols().set_const("merge_test_sub_f");
        let sym_a = prog.symbols().set_const("merge_test_sub_a");

        // `f(a)`, then `a` on its own.
        let mut compound = thread_heap();
        let f_a = compound.heap_push((Comp, 2));
        compound.heap_push((Con, sym_f));
        compound.heap_push((Con, sym_a));
        let first = MetaSub {
            clause_idx: 0,
            subs: smallvec![VarReg::from_addr(f_a)],
        };

        let mut constant = thread_heap();
        let a = constant.heap_push((Con, sym_a));
        let second = MetaSub {
            clause_idx: 0,
            subs: smallvec![VarReg::from_addr(a)],
        };

        let (cells, hypotheses, _) = merge(
            vec![
                (smallvec![first], Vec::new(), parts(compound)),
                (smallvec![second], Vec::new(), parts(constant)),
            ],
            test_prog(),
        );

        assert_eq!(cells, vec![(Comp, 2), (Con, sym_f), (Con, sym_a)]);
        assert_eq!(hypotheses.len(), 2);
        assert_eq!(
            hypotheses.get(1).get(0).subs().next().unwrap(),
            VarReg::from_addr(2),
            "`a` should reuse the argument cell of `f(a)`"
        );
    }

    #[test]
    #[should_panic(expected = "Not all variable predicates given constant terms")]
    fn merge_panics_if_a_ref_cell_survives_grounding() {
        // A term holding a variable that no pred_def grounds must trip the
        // same guard `App::run_top_prog` relies on never firing.
        let prog = test_prog();
        let sym_f = prog.symbols().set_const("merge_test_stray_f");
        let mut heap = thread_heap();
        let stray_var = heap.new_var(VarReg::UNBOUND);
        let term = heap.heap_push((Comp, 2));
        heap.heap_push((Con, sym_f));
        heap.heap_push((Var, stray_var));
        let meta_sub = MetaSub {
            clause_idx: 0,
            subs: smallvec![VarReg::from_addr(term)],
        };

        let _ = merge(
            vec![(smallvec![meta_sub], Vec::new(), parts(heap))],
            test_prog(),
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
            subs: smallvec![VarReg::from_var(stray_var)],
        };

        let _ = merge(
            vec![(smallvec![meta_sub], Vec::new(), parts(heap))],
            test_prog(),
        );
    }

    /// `p:-q,r` and `p:-r,q` from `P(X):-Q(X),R(X)` are one hypothesis; from
    /// chain, which has no symmetry, they are two.
    #[test]
    fn merge_drops_a_hypothesis_that_is_another_with_a_body_reordered() {
        use crate::{parser::_build_clause, program::Clause};

        let mut prog = ProgramHeap::new();
        let rules = [
            _build_clause(&mut prog, "P(X):-Q(X),R(X),{P,Q,R}."),
            _build_clause(&mut prog, "P(X,Y):-Q(X,Z),R(Z,Y),{P,Q,R}."),
        ];
        let symbols = ["p", "q", "r"].map(|name| prog.symbols().set_const(name));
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
                let mut heap = QueryHeap::detached(prog);
                let subs = order
                    .iter()
                    .map(|&symbol| VarReg::from_addr(heap.heap_push((Con, symbols[symbol]))))
                    .collect();
                (
                    smallvec![MetaSub { clause_idx, subs }],
                    Vec::new(),
                    parts(heap),
                )
            };
            let messages = vec![message([0, 1, 2]), message([0, 2, 1])];
            let (_, hypotheses, _) =
                merge_thread_results(messages, &table, prog, 2, &AtomicUsize::new(2));
            hypotheses.len()
        };

        assert_eq!(merged(&rules[0]), 1);
        assert_eq!(merged(&rules[1]), 2);
    }
}

mod packed_tests {
    use super::super::{MetaSub, MetaSubTrait, PackedMetaSubGroups};
    use crate::bindings::VarReg;

    fn meta_sub(clause_idx: usize, bindings: &[usize]) -> MetaSub {
        MetaSub {
            clause_idx,
            bindings: bindings
                .iter()
                .map(|&addr| VarReg::from_addr(addr))
                .collect(),
        }
    }

    #[test]
    fn groups_read_back_as_pushed() {
        let groups = vec![
            vec![meta_sub(3, &[10, 11, 12]), meta_sub(4, &[13])],
            vec![],
            vec![
                meta_sub(5, &[]),
                meta_sub(6, &[14, 15]),
                meta_sub(7, &[16, 17, 18, 19]),
            ],
        ];
        let mut packed = PackedMetaSubGroups::default();
        for group in &groups {
            packed.push(group);
        }

        assert_eq!(packed.len(), groups.len());
        for (stored, group) in packed.iter().zip(&groups) {
            assert_eq!(stored.len(), group.len());
            for (clause, meta_sub) in stored.iter().zip(group) {
                assert_eq!(clause.clause_idx(), meta_sub.clause_idx);
                assert!(clause.bindings().eq(meta_sub.bindings()));
            }
        }
    }

    #[test]
    fn a_large_vec_grows_by_an_eighth() {
        let mut small: Vec<u32> = Vec::with_capacity(4);
        small.extend([0; 4]);
        super::super::reserve_slowly(&mut small, 1);
        assert!(small.capacity() >= 8, "a small Vec still doubles");

        let mut large: Vec<u32> = vec![0; 1 << 20];
        super::super::reserve_slowly(&mut large, 1);
        assert_eq!(large.capacity(), (1 << 20) + (1 << 17));

        // Room already there: nothing changes.
        super::super::reserve_slowly(&mut large, 1);
        assert_eq!(large.capacity(), (1 << 20) + (1 << 17));
    }

    #[test]
    fn a_packed_clause_can_be_pushed_again() {
        let mut first = PackedMetaSubGroups::default();
        first.push(&[meta_sub(3, &[10, 11])]);
        let mut second = PackedMetaSubGroups::default();
        second.push(first.get(0).iter());

        assert_eq!(second.get(0).get(0), first.get(0).get(0));
    }
}

mod template_tests {
    use super::super::{MetaSub, MetaSubTrait};
    use crate::app::SymbolDB;
    use crate::bindings::VarReg;
    use crate::{
        heap::{Heap, ProgramHeap, Tag::*},
        parser::_build_clause,
        program::{Clause, PredicateTable},
    };

    /// A table holding the meta clause `P(X,Y):-Q(X,Y)` under `(0, 2)`, and
    /// a `MetaSub` recorded against it.
    fn table_and_recorded_meta_sub(
        prog_heap: &mut ProgramHeap,
        symbols: &SymbolDB,
    ) -> (PredicateTable, Clause, MetaSub) {
        let meta = _build_clause(prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
        let mut predicate_table = PredicateTable::new();
        predicate_table
            .add_clause_to_predicate(meta.clone(), (0, 2))
            .unwrap();
        let stored = predicate_table
            .get_meta_clause(meta.meta_data.as_ref().unwrap().id)
            .unwrap();
        let p = symbols.set_const("p");
        let p = prog_heap.heap_push((Con, p));
        let meta_sub = MetaSub {
            clause_idx: predicate_table.index_of(stored).unwrap(),
            bindings: [p, p].map(VarReg::from_addr).into_iter().collect(),
        };
        (predicate_table, meta, meta_sub)
    }

    #[test]
    fn template_reads_the_meta_clause_by_arena_index() {
        let mut prog_heap = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let (predicate_table, meta, meta_sub) =
            table_and_recorded_meta_sub(&mut prog_heap, symbols);

        assert_eq!(meta_sub.template(&predicate_table), &meta);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "the predicate table was changed while this MetaSub was held")]
    fn template_refuses_an_index_that_no_longer_holds_its_meta_clause() {
        let mut prog_heap = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let (mut predicate_table, _meta, meta_sub) =
            table_and_recorded_meta_sub(&mut prog_heap, symbols);

        // (0, 1) sorts before (0, 2), so this moves the meta clause along.
        let fact = _build_clause(&mut prog_heap, "a(X).", symbols);
        predicate_table
            .add_clause_to_predicate(fact, (0, 1))
            .unwrap();

        meta_sub.template(&predicate_table);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "the predicate table was changed while this MetaSub was held")]
    fn template_refuses_a_meta_clause_with_a_different_number_of_meta_variables() {
        let mut prog_heap = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let (mut predicate_table, _meta, meta_sub) =
            table_and_recorded_meta_sub(&mut prog_heap, symbols);

        // Put a three-variable meta clause where the two-variable one was.
        predicate_table.remove_predicate((0, 2));
        let wider = _build_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
        predicate_table
            .add_clause_to_predicate(wider, (0, 2))
            .unwrap();

        meta_sub.template(&predicate_table);
    }

    #[test]
    fn index_survives_entries_being_inserted_before_it() {
        // `predicates` is sorted, so adding a predicate that sorts earlier
        // shifts every entry index after it. The index is keyed on
        // symbol_arity precisely so that this does not disturb it.
        let mut prog_heap = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let first = _build_clause(&mut prog_heap, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
        let second = _build_clause(&mut prog_heap, "P(X,Y):-Q(X,Y),{P,Q}.", symbols);
        let (first_id, second_id) = (
            first.meta_data.as_ref().unwrap().id,
            second.meta_data.as_ref().unwrap().id,
        );

        let mut predicate_table = PredicateTable::new();
        // Both are variable-headed, so both land under (0, 2), the second
        // appended after the first.
        predicate_table
            .add_clause_to_predicate(first.clone(), (0, 2))
            .unwrap();
        predicate_table
            .add_clause_to_predicate(second.clone(), (0, 2))
            .unwrap();

        // (0, 1) sorts before (0, 2) and so shifts that entry along.
        let fact = _build_clause(&mut prog_heap, "a(X).", symbols);
        predicate_table
            .add_clause_to_predicate(fact, (0, 1))
            .unwrap();

        assert_eq!(predicate_table.get_meta_clause(first_id), Some(&first));
        assert_eq!(predicate_table.get_meta_clause(second_id), Some(&second));
    }
}

mod constraint_tests {
    use super::super::check_constraints;
    use crate::bindings::{
        VarBind::{Addr, VarId},
        VarReg,
    };
    use crate::heap::{test_prog, Heap, QueryHeap, Tag::*};
    use crate::test_helpers::test_symbols;
    use crate::utils::BitFlag;

    /// Constrain every one of `vars`, each held as a register naming it.
    fn check(heap: &QueryHeap, vars: &[usize]) -> bool {
        let regs: Vec<VarReg> = vars.iter().map(|&var| VarReg::from_var(var)).collect();
        check_constraints(heap, &regs, BitFlag::full(vars.len()))
    }

    /// A heap with `n` unbound variable registers and nothing else.
    fn heap_with_vars(n: usize) -> QueryHeap<'static> {
        let mut heap = QueryHeap::new(test_prog());
        for _ in 0..n {
            heap.new_var(VarReg::UNBOUND);
        }
        heap
    }

    #[test]
    fn distinct_unbound_variables_pass() {
        let heap = heap_with_vars(3);
        assert!(check(&heap, &[0, 1, 2]));
    }

    /// Two members aliased onto one representative are the same variable, so
    /// the set must fail. This is the arm that catches an invented predicate
    /// being unified with the target.
    #[test]
    fn two_members_aliased_to_one_representative_fail() {
        let mut heap = heap_with_vars(3);
        heap.bind(1, VarId(0));
        assert!(
            !check(&heap, &[0, 1]),
            "var 1 derefs to var 0, so the two are one variable"
        );
        assert!(
            !check(&heap, &[1, 2, 0]),
            "position in the set must not matter"
        );
    }

    /// An alias chain longer than one hop still collapses.
    #[test]
    fn an_alias_chain_collapses() {
        let mut heap = heap_with_vars(3);
        heap.bind(2, VarId(1));
        heap.bind(1, VarId(0));
        assert!(!check(&heap, &[0, 2]));
    }

    #[test]
    fn members_bound_to_distinct_constants_pass() {
        let mut heap = heap_with_vars(2);
        let a = test_symbols().set_const("a");
        let b = test_symbols().set_const("b");
        let addr_a = heap.heap_push((Con, a));
        let addr_b = heap.heap_push((Con, b));
        heap.bind(0, Addr(addr_a));
        heap.bind(1, Addr(addr_b));
        assert!(check(&heap, &[0, 1]));
    }

    /// Distinct addresses holding structurally equal terms still clash --
    /// the `term_equal` arm. Comparing addresses alone would pass this.
    #[test]
    fn structurally_equal_terms_at_different_addresses_fail() {
        let mut heap = heap_with_vars(2);
        let p = test_symbols().set_const("p");
        let a = test_symbols().set_const("a");
        let first = heap.heap_push((Comp, 2));
        heap.heap_push((Con, p));
        heap.heap_push((Con, a));
        let second = heap.heap_push((Comp, 2));
        heap.heap_push((Con, p));
        heap.heap_push((Con, a));
        assert_ne!(first, second, "the fixture must use two distinct addresses");

        heap.bind(0, Addr(first));
        heap.bind(1, Addr(second));
        assert!(
            !check(&heap, &[0, 1]),
            "p(a) and p(a) are the same term however many copies are on the heap"
        );
    }

    /// One member bound and one not can never clash: an unbound variable
    /// derefs to a `VarId`, a bound one to an `Addr`.
    #[test]
    fn a_bound_and_an_unbound_member_pass() {
        let mut heap = heap_with_vars(2);
        let a = test_symbols().set_const("a");
        let addr = heap.heap_push((Con, a));
        heap.bind(0, Addr(addr));
        assert!(check(&heap, &[0, 1]));
    }

    /// Degenerate sets hold vacuously -- there is no pair to violate.
    #[test]
    fn empty_and_singleton_sets_pass() {
        let heap = heap_with_vars(1);
        assert!(check(&heap, &[]));
        assert!(check(&heap, &[0]));
    }

    /// Beyond the `SmallVec` inline capacity of 8 the deref list spills to
    /// the heap; the answer must not change.
    #[test]
    fn a_set_wider_than_the_inline_capacity_is_still_correct() {
        let mut heap = heap_with_vars(12);
        let wide: Vec<usize> = (0..12).collect();
        assert!(
            check(&heap, &wide),
            "twelve distinct unbound variables satisfy mutual inequality"
        );

        heap.bind(11, VarId(0));
        assert!(
            !check(&heap, &wide),
            "a clash between the first and last members must be found past the spill"
        );
    }

    /// A register holding a term is compared as that term, with no
    /// variable standing for it.
    #[test]
    fn registers_holding_equal_terms_fail() {
        let mut heap = heap_with_vars(0);
        let a = test_symbols().set_const("a");
        let first = heap.heap_push((Con, a));
        let second = heap.heap_push((Con, a));
        let regs = [VarReg::from_addr(first), VarReg::from_addr(second)];
        assert!(!check_constraints(&heap, &regs, 0b11));
    }

    /// A term register against a variable bound to an equal term.
    #[test]
    fn a_term_register_and_a_variable_bound_to_the_same_term_fail() {
        let mut heap = heap_with_vars(1);
        let a = test_symbols().set_const("a");
        let first = heap.heap_push((Con, a));
        let second = heap.heap_push((Con, a));
        heap.bind(0, Addr(second));
        let regs = [VarReg::from_addr(first), VarReg::from_var(0)];
        assert!(!check_constraints(&heap, &regs, 0b11));
    }

    /// Only flagged registers are compared.
    #[test]
    fn unflagged_registers_are_ignored() {
        let mut heap = heap_with_vars(1);
        let a = test_symbols().set_const("a");
        let addr = heap.heap_push((Con, a));
        let regs = [
            VarReg::from_addr(addr),
            VarReg::from_addr(addr),
            VarReg::from_var(0),
        ];
        assert!(check_constraints(&heap, &regs, 0b101));
        assert!(check_constraints(&heap, &regs, 0b110));
        assert!(!check_constraints(&heap, &regs, 0b011));
    }
}

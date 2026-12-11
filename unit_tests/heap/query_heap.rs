mod branch_tests {
    use super::super::super::{test_prog, Heap, QueryHeap, Tag::*};
    use crate::bindings::VarBind::{Addr, VarId};
    use crate::test_helpers::test_symbols;

    /// A heap with one named, bound variable and one named, unbound one.
    fn parent(prog: &crate::heap::ProgramHeap) -> QueryHeap<'_> {
        let mut heap = QueryHeap::new(prog, None);
        let a = test_symbols().set_const("a");
        let bound = heap.set_var(None); // var 0, cell 0
        let unbound = heap.set_var(None); // var 1, cell 1
        heap.set_var_name(bound, "X".into());
        heap.set_var_name(unbound, "Y".into());
        let a_addr = heap.heap_push((Con, a));
        heap.bind(bound, Addr(a_addr));
        heap
    }

    #[test]
    fn inherit_carries_bindings() {
        let prog = test_prog();
        let heap = parent(prog);
        let branches = heap.branch_inherit(2);

        for branch in &branches {
            assert_eq!(
                branch.var_deref(0),
                Addr(2),
                "a branch must see what the parent had already bound"
            );
            assert_eq!(branch.var_deref(1), VarId(1), "and what it had not");
        }
    }

    #[test]
    fn inherit_carries_var_names() {
        let prog = test_prog();
        let heap = parent(prog);
        let branches = heap.branch_inherit(1);

        assert_eq!(&*branches[0].var_name(0).unwrap(), "X");
        assert_eq!(&*branches[0].var_name(1).unwrap(), "Y");
    }

    #[test]
    fn a_branchs_own_variables_are_named_locally() {
        let prog = test_prog();
        let heap = parent(prog);
        let mut branches = heap.branch_inherit(1);
        let branch = &mut branches[0];

        // Above the inherited registers, so it cannot collide with X or Y.
        let fresh = branch.set_var(None);
        assert_eq!(fresh, 2);
        branch.set_var_name(fresh, "Z".into());

        assert_eq!(&*branch.var_name(fresh).unwrap(), "Z");
        assert_eq!(&*branch.var_name(0).unwrap(), "X", "inherited name intact");
    }

    #[test]
    fn a_ground_branch_inherits_neither_registers_nor_names() {
        let prog = test_prog();
        let heap = parent(prog);
        let mut branches = heap.branch_ground(1);
        let branch = &mut branches[0];

        // Its id 0 is a *different* variable from the parent's id 0, so the
        // parent's name for that id must not apply to it.
        let fresh = branch.set_var(None);
        assert_eq!(fresh, 0, "registers start empty");
        assert_eq!(
            branch.var_name(0),
            None,
            "a ground branch's fresh variable must not pick up the parent's X"
        );
        assert_eq!(branch.var_string(0), "Ref_0");
    }

    #[test]
    fn a_branch_binding_does_not_reach_the_parent() {
        let prog = test_prog();
        let heap = parent(prog);
        {
            let mut branches = heap.branch_inherit(2);
            let target = branches[0].heap_push((Con, 1));
            branches[0].bind(1, Addr(target));
            assert_eq!(branches[0].var_deref(1), Addr(target));
            assert_eq!(
                branches[1].var_deref(1),
                VarId(1),
                "and not its siblings either"
            );
        }
        assert_eq!(heap.var_deref(1), VarId(1));
    }

    #[test]
    #[should_panic(expected = "branches do not nest")]
    fn branches_do_not_nest() {
        let prog = test_prog();
        let heap = parent(prog);
        let branches = heap.branch_inherit(1);
        let _ = branches[0].branch_ground(1);
    }
}

mod dup_term_tests {
    use super::super::super::{test_prog, Heap, QueryHeap, Tag::*};
    use crate::test_helpers::test_symbols;
    use std::collections::HashMap;

    /// The same source variable must map to one fresh variable.
    ///
    /// This is the property the `ref_map` exists for, and the one a key
    /// mismatch between its insert and its lookup silently broke: every
    /// occurrence then minted a new variable, so `f(X,X)` duplicated as
    /// `f(A,B)` and two positions that had to agree no longer did.
    #[test]
    fn repeated_variables_stay_shared() {
        let prog = test_prog();
        let symbols = test_symbols();
        let mut heap = QueryHeap::new(prog, None);
        let f = symbols.set_const("f");

        // Deliberately make the variable's id differ from the term's
        // address. With them equal -- the natural first thing to write, `X`
        // as var 0 in a term at address 0 -- a lookup keyed on the address
        // instead of the id coincides with the right answer, and the test
        // passes while sharing is broken.
        for _ in 0..3 {
            heap.new_var(crate::bindings::VarReg::UNBOUND);
        }
        let x = heap.new_var(crate::bindings::VarReg::UNBOUND);
        assert_ne!(x, 0, "the point of the padding above");

        // f(X, X) with X unbound, laid out by hand.
        heap.cells.extend([(Comp, 3), (Con, f), (Var, x), (Var, x)]);

        let src = 0;
        let copy = heap.heap_len();
        heap.dup_term(src, &mut HashMap::new());

        let cells = &heap[copy..];
        assert_eq!(cells.len(), 4, "a copy is the same shape as its source");
        assert_eq!(cells[0], (Comp, 3));
        assert_eq!(cells[1], (Con, f));
        assert_eq!(
            cells[2], cells[3],
            "both occurrences must be the same fresh variable"
        );
        assert_ne!(cells[2], (Var, x), "and it must be fresh, not the original");
    }

    /// A shared `ref_map` keeps variables shared across separate calls, which
    /// is how the literals of one clause stay connected.
    #[test]
    fn a_shared_ref_map_links_separate_terms() {
        let prog = test_prog();
        let symbols = test_symbols();
        let mut heap = QueryHeap::new(prog, None);
        let p = symbols.set_const("p");
        let q = symbols.set_const("q");

        let x = heap.new_var(crate::bindings::VarReg::UNBOUND);
        heap.cells.extend([(Comp, 2), (Con, p), (Var, x)]); // p(X) at 0
        heap.cells.extend([(Comp, 2), (Con, q), (Var, x)]); // q(X) at 3

        let mut ref_map = HashMap::new();
        let first = heap.heap_len();
        heap.dup_term(0, &mut ref_map);
        let second = heap.heap_len();
        heap.dup_term(3, &mut ref_map);

        assert_eq!(
            heap[first + 2],
            heap[second + 2],
            "X in p(X) and X in q(X) must copy to the same variable"
        );
    }
}

mod check_constraints_tests {
    use super::super::super::{test_prog, Heap, QueryHeap, Tag::*};
    use crate::bindings::{
        VarBind::{Addr, VarId},
        VarReg,
    };
    use crate::test_helpers::test_symbols;
    use crate::utils::BitFlag;

    /// Constrain every one of `vars`, each held as a register naming it.
    fn check(heap: &QueryHeap, vars: &[usize]) -> bool {
        let regs: Vec<VarReg> = vars.iter().map(|&var| VarReg::from_var(var)).collect();
        heap.check_constraints(&regs, BitFlag::full(vars.len()))
    }

    /// A heap with `n` unbound variable registers and nothing else.
    fn heap_with_vars(n: usize) -> QueryHeap<'static> {
        let mut heap = QueryHeap::new(test_prog(), None);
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
        assert!(!heap.check_constraints(&regs, 0b11));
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
        assert!(!heap.check_constraints(&regs, 0b11));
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
        assert!(heap.check_constraints(&regs, 0b101));
        assert!(heap.check_constraints(&regs, 0b110));
        assert!(!heap.check_constraints(&regs, 0b011));
    }
}

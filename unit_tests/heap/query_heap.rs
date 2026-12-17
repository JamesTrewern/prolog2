/// Debug printers, for use while writing a test.
impl super::QueryHeap<'_> {
    pub fn _print_var_regs(&self) {
        println!("Var Regs");
        println!("------------");
        for (i, var_reg) in self.var_regs.iter().enumerate() {
            match var_reg.get_bind() {
                Some(bind) => println!("{i:3}: {bind:?}"),
                None => println!("{i:3}: UNBOUND"),
            }
        }
        println!("------------");
    }
}

mod branch_tests {
    use super::super::super::{Heap, QueryHeap, Tag::*};
    use crate::bindings::VarBind::{Addr, VarId};
    use crate::test_helpers::test_symbols;

    fn name(heap: &QueryHeap, var_id: usize) -> Option<&'static str> {
        test_symbols().var_symbol(var_id, heap.get_id())
    }

    /// A heap with one named, bound variable and one named, unbound one.
    fn parent() -> QueryHeap<'static> {
        let mut heap = QueryHeap::new(&[]);
        let a = test_symbols().set_const("a");
        let bound = heap.set_var(None); // var 0, cell 0
        let unbound = heap.set_var(None); // var 1, cell 1
        test_symbols().set_var_symbol(bound, heap.get_id(), "X");
        test_symbols().set_var_symbol(unbound, heap.get_id(), "Y");
        let a_addr = heap.heap_push((Con, a));
        heap.bind(bound, Addr(a_addr));
        heap
    }

    #[test]
    fn set_var_reuses_a_given_variable() {
        let mut heap = QueryHeap::new(&[]);
        let fresh = heap.set_var(None);
        assert_eq!(heap.set_var(Some(fresh)), fresh);

        assert_eq!(heap.var_regs.len(), 1, "no second register is made");
        assert_eq!(heap.cells, [(Var, fresh), (Var, fresh)]);
    }

    #[test]
    fn inherit_carries_bindings() {
        let heap = parent();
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
        let heap = parent();
        let branches = heap.branch_inherit(1);

        assert_eq!(name(&branches[0], 0).unwrap(), "X");
        assert_eq!(name(&branches[0], 1).unwrap(), "Y");
    }

    #[test]
    fn a_branchs_own_variables_are_named_locally() {
        let heap = parent();
        let mut branches = heap.branch_inherit(1);
        let branch = &mut branches[0];

        // Above the inherited registers, so it cannot collide with X or Y.
        let fresh = branch.set_var(None);
        assert_eq!(fresh, 2);
        test_symbols().set_var_symbol(fresh, branch.get_id(), "Z");

        assert_eq!(name(branch, fresh).unwrap(), "Z");
        assert_eq!(name(branch, 0).unwrap(), "X", "inherited name intact");
    }

    #[test]
    fn a_ground_branch_inherits_neither_registers_nor_names() {
        let heap = parent();
        let mut branches = heap.branch_ground(1);
        let branch = &mut branches[0];

        // Its id 0 is a *different* variable from the parent's id 0, so the
        // parent's name for that id must not apply to it.
        let fresh = branch.set_var(None);
        assert_eq!(fresh, 0, "registers start empty");
        assert_eq!(
            name(branch, 0),
            None,
            "a ground branch's fresh variable must not pick up the parent's X"
        );
    }

    #[test]
    fn a_branch_binding_does_not_reach_the_parent() {
        let heap = parent();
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
        let heap = parent();
        let branches = heap.branch_inherit(1);
        let _ = branches[0].branch_ground(1);
    }
}

use crate::heap::test_prog;
use crate::test_helpers::test_symbols;
use std::collections::HashMap;

use crate::bindings::{
    VarBind::{Addr, VarId},
    VarReg,
};
use crate::heap::{QueryHeap, Tag::*, LIS};
use crate::term_utils::*;

#[test]
fn clone_term() {
    let prog = test_prog();
    let symbols = test_symbols();
    let a = symbols.set_const("a");
    let f = symbols.set_const("f");
    let p = symbols.set_const("p");

    //Test simple
    let mut heap = QueryHeap::new(prog, None);
    let mut other = QueryHeap::new(prog, None);
    other.cells = vec![(Comp, 3), (Con, f), (Con, a), (Arg, 0)];
    heap.clone_term_from_other(&other, 0, &mut HashMap::new());
    assert_eq!(&heap.cells, &[(Comp, 3), (Con, f), (Con, a), (Arg, 0),]);

    //Test ref reasingment
    heap.cells.clear();
    heap.var_regs.clear();
    other.cells = vec![(Tup, 4), (Var, 0), (Var, 1), (Var, 2), (Var, 3)];
    other.var_regs = vec![
        VarId(1).into(),
        VarId(2).into(),
        VarReg::UNBOUND,
        VarReg::UNBOUND,
    ];
    heap.clone_term_from_other(&other, 0, &mut HashMap::new());
    assert_eq!(
        &heap.cells,
        &[(Tup, 4), (Var, 0), (Var, 0), (Var, 0), (Var, 1),]
    );

    // Ref bound to simple term
    heap.cells.clear();
    heap.var_regs.clear();
    //(a,a)
    other.cells = vec![
        (Con, a),
        (Tup, 2),
        (Var, 0),
        (Var, 1),
        (Tup, 2),
        (Var, 2),
        (Var, 3),
    ];
    other.var_regs = vec![
        VarId(1).into(),
        Addr(0).into(),
        VarId(3).into(),
        Addr(0).into(),
    ];
    heap.clone_term_from_other(&other, 1, &mut HashMap::new());
    heap.clone_term_from_other(&other, 4, &mut HashMap::new());
    assert_eq!(
        &heap.cells,
        &[(Tup, 2), (Con, a), (Con, a), (Tup, 2), (Con, a), (Con, a),]
    );

    // Ref bound to complex term
    heap.cells.clear();
    heap.var_regs.clear();
    other.cells = vec![
        (Comp, 2), // 0
        (Con, f),  // 1
        (Con, a),  // 2
        (Comp, 2), // 3
        (Con, p),  // 4
        (Var, 0),  // 5
        (Comp, 2), // 6
        (Con, p),  // 7
        (Var, 1),  // 8
    ];
    other.var_regs = vec![Addr(0).into(), Addr(3).into()];
    heap.clone_term_from_other(&other, 6, &mut HashMap::new());
    assert_eq!(
        &heap.cells,
        &[
            (Comp, 2),
            (Con, p),
            (Comp, 2),
            (Con, p),
            (Comp, 2),
            (Con, f),
            (Con, a),
        ]
    );

    heap.cells.clear();
    heap.var_regs.clear();
    // p([p|[f|a]])
    other.cells = vec![
        LIS,       // 0
        (Con, f),  // 1
        (Con, a),  // 2
        LIS,       // 3
        (Con, p),  // 4
        (Var, 0),  // 5
        (Comp, 2), // 6
        (Con, p),  // 7
        (Var, 1),  // 8
    ];
    other.var_regs = vec![Addr(0).into(), Addr(3).into()];
    heap.clone_term_from_other(&other, 6, &mut HashMap::new());
    assert_eq!(
        &heap.cells,
        &[(Comp, 2), (Con, p), LIS, (Con, p), LIS, (Con, f), (Con, a),]
    );
}

mod clone_term_tests {
    use crate::heap::{test_prog, Heap, QueryHeap, Tag::*};
    use crate::term_utils::*;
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
        heap.clone_term(src, &mut HashMap::new());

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
        heap.clone_term(0, &mut ref_map);
        let second = heap.heap_len();
        heap.clone_term(3, &mut ref_map);

        assert_eq!(
            heap[first + 2],
            heap[second + 2],
            "X in p(X) and X in q(X) must copy to the same variable"
        );
    }
}

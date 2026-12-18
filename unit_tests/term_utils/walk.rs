use crate::app::SymbolDB;

use crate::bindings::{Substitution, VarReg};
use crate::heap::{ProgramHeap, QueryHeap, EMPTY_LIS, LIS};

use super::*;

#[test]
fn next_addr() {
    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(0, 0)]),
    };
    assert_eq!(walk.next_addr(), None);

    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(0, 1)]),
    };
    assert_eq!(walk.next_addr(), Some(0));
    assert_eq!(walk.next_addr(), None);

    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(10, 0), (20, 0), (30, 1), (40, 0)]),
    };
    assert_eq!(walk.next_addr(), Some(30));
    assert_eq!(walk.next_addr(), None);
}

#[test]
fn handle_cell_increment() {
    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(0, 0)]),
    };
    walk.handle_cell_increment(LIS);
    assert_eq!(walk[0], (0, 2));

    walk.handle_cell_increment((Func, 2));
    assert_eq!(walk[0], (0, 4));

    walk.handle_cell_increment((Tup, 2));
    assert_eq!(walk[0], (0, 6));

    walk.handle_cell_increment((Set, 2));
    assert_eq!(walk[0], (0, 8));
}

#[test]
fn handle_var() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);

    // Handle ref bound to ref
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), VarReg::UNBOUND];
    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(2, 1)]),
    };
    let mut addr = 1;
    let mut cell = (Var, 0);
    walk.handle_var(&heap, &mut addr, &mut cell);
    assert_eq!(walk.as_slice(), &[(2, 1)]);
    assert_eq!(cell, (Var, 1));

    // Handle jump to con
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1), (Con, a)];
    heap.var_regs = vec![VarId(1).into(), Addr(3).into()];
    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(2, 1)]),
    };
    let mut addr = 1;
    let mut cell = (Var, 0);
    walk.handle_var(&heap, &mut addr, &mut cell);
    assert_eq!(walk.as_slice(), &[(2, 1), (4, 0)]);
    assert_eq!(cell, (Con, a));
    assert_eq!(addr, 3);

    // Handle jump to strucuture
    heap.cells = vec![(Func, 2), (Con, p), (Con, a), (Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), Addr(0).into()];
    let mut walk = TermWalk {
        stack: JumpStack::from_vec(vec![(5, 1)]),
    };
    let mut addr = 4;
    let mut cell = (Var, 0);
    walk.handle_var(&heap, &mut addr, &mut cell);
    assert_eq!(walk.as_slice(), &[(5, 1), (1, 0)]);
    assert_eq!(cell, (Func, 2));
}

#[test]
fn next_cell() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);

    // Handle ref bound to ref
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), VarReg::UNBOUND];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Var, 1)));
    assert_eq!(walk.next_cell(&heap), Some((Var, 1)));
    assert_eq!(walk.next_cell(&heap), None);

    // Handle jump to con
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1), (Con, a)];
    heap.var_regs = vec![VarId(1).into(), Addr(3).into()];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), None);

    // Handle jump to strucuture
    heap.cells = vec![(Func, 2), (Con, p), (Con, a), (Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), Addr(0).into()];
    let mut walk = TermWalk::new(3);
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), None);

    // Handle jump to strucuture
    heap.cells = vec![
        (Func, 2),
        (Var, 0),
        (Con, a),
        (Func, 2),
        (Con, p),
        (Var, 1),
        LIS,
        (Con, p),
        LIS,
        (Con, a),
        EMPTY_LIS,
    ];
    heap.var_regs = vec![Addr(3).into(), Addr(6).into()];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some(LIS));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some(LIS));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), Some(EMPTY_LIS));
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert_eq!(walk.next_cell(&heap), None);
}

#[test]
fn next_cell_with_addr() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);

    // Handle ref bound to ref
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), VarReg::UNBOUND];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell_with_addr(&heap), Some((0, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((1, (Var, 1))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((2, (Var, 1))));
    assert_eq!(walk.next_cell_with_addr(&heap), None);

    // Handle jump to con
    heap.cells = vec![(Func, 2), (Var, 0), (Var, 1), (Con, a)];
    heap.var_regs = vec![VarId(1).into(), Addr(3).into()];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell_with_addr(&heap), Some((0, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((3, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((3, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), None);

    // Handle jump to strucuture
    heap.cells = vec![(Func, 2), (Con, p), (Con, a), (Func, 2), (Var, 0), (Var, 1)];
    heap.var_regs = vec![VarId(1).into(), Addr(0).into()];
    let mut walk = TermWalk::new(3);
    assert_eq!(walk.next_cell_with_addr(&heap), Some((3, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((0, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((1, (Con, p))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((2, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((0, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((1, (Con, p))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((2, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), None);

    // Handle jump to strucuture
    heap.cells = vec![
        (Func, 2),
        (Var, 0),
        (Con, a),
        (Func, 2),
        (Con, p),
        (Var, 1),
        LIS,
        (Con, p),
        LIS,
        (Con, a),
        EMPTY_LIS,
    ];
    heap.var_regs = vec![Addr(3).into(), Addr(6).into()];
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell_with_addr(&heap), Some((0, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((3, (Func, 2))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((4, (Con, p))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((6, LIS)));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((7, (Con, p))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((8, (LIS))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((9, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((10, EMPTY_LIS)));
    assert_eq!(walk.next_cell_with_addr(&heap), Some((2, (Con, a))));
    assert_eq!(walk.next_cell_with_addr(&heap), None);
}

/// Debug printers, for use while writing a test.
trait WalkDebug: Walk {
    fn print_jump_stack(&self) {
        println!("|---------|");
        println!("|Addr|Cells Left|");
        println!("|---------|");
        for (addr, cells_left) in self.iter() {
            println!("|{addr:4}|{cells_left:10}|");
            println!("|---------|");
        }
    }
}

impl<W: Walk> WalkDebug for W {}

fn accumulate_cells(
    heap: &QueryHeap,
    walk: &mut impl Walk,
    sub: &Substitution,
) -> Vec<(usize, Cell)> {
    let mut cells = Vec::new();
    while let Some(cell) = super::next_cell_with_addr_arg_deref(walk, heap, sub) {
        cells.push(cell);
        if cells.len() > 15 {
            for cell in cells {
                println!("{cell:?}");
            }
            walk.print_jump_stack();
            panic!()
        }
    }
    cells
}

#[test]
fn next_cell_with_addr_arg_deref() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);
    let mut sub = Substitution::default();

    // Handle arg jump to strucuture
    heap.cells = vec![(Func, 2), (Arg, 0), (Arg, 1), (Func, 2), (Con, p), (Con, a)];
    sub.set_arg(0, Addr(3));
    sub.set_arg(1, Addr(3));
    let mut walk = TermWalk::new(0);
    let cells = accumulate_cells(&heap, &mut walk, &sub);
    assert_eq!(cells.len(), 7);
    assert_eq!(cells[0], (0, (Func, 2)));
    assert_eq!(cells[1], (3, (Func, 2)));
    assert_eq!(cells[2], (4, (Con, p)));
    assert_eq!(cells[3], (5, (Con, a)));
    assert_eq!(cells[4], (3, (Func, 2)));
    assert_eq!(cells[5], (4, (Con, p)));
    assert_eq!(cells[6], (5, (Con, a)));

    println!("----------------------");

    // Arg -> Ref -> strucutre
    heap.cells = vec![(Func, 2), (Con, p), (Arg, 0), (Func, 2), (Con, p), (Con, a)];
    let mut sub = Substitution::default();
    sub.set_arg(0, VarId(0));
    heap.var_regs = vec![Addr(3).into()];
    let mut walk = TermWalk::new(0);
    let cells = accumulate_cells(&heap, &mut walk, &sub);
    assert_eq!(cells.len(), 5);
    assert_eq!(cells[0], (0, (Func, 2)));
    assert_eq!(cells[1], (1, (Con, p)));
    assert_eq!(cells[2], (3, (Func, 2)));
    assert_eq!(cells[3], (4, (Con, p)));
    assert_eq!(cells[4], (5, (Con, a)));

    // Arg -> Ref -> Ref -> strucutre

    heap.cells = vec![(Func, 2), (Con, p), (Arg, 0), (Func, 2), (Con, p), (Con, a)];
    heap.var_regs = vec![VarId(1).into(), Addr(3).into()];
    let mut walk = TermWalk::new(0);
    let cells = accumulate_cells(&heap, &mut walk, &sub);
    assert_eq!(cells.len(), 5);
    assert_eq!(cells[0], (0, (Func, 2)));
    assert_eq!(cells[1], (1, (Con, p)));
    assert_eq!(cells[2], (3, (Func, 2)));
    assert_eq!(cells[3], (4, (Con, p)));
    assert_eq!(cells[4], (5, (Con, a)));
}

#[test]
fn sub_walk_simple() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);
    let sub = Substitution::default();

    //p(X(X,X),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 3),
        (Arg, 0),
        (Arg, 0),
        (Arg, 0),
        (Con, a),
    ];
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [(2, (Func, 3)), (3, (Arg, 0)), (4, (Arg, 0)), (5, (Arg, 0)),]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());
}

#[test]
fn sub_walk_with_var_jump() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);
    let sub = Substitution::default();

    //p(q((a,a)),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, q),
        (Var, 0),
        (Con, a),
        (Tup, 2),
        (Con, a),
        (Con, a),
    ];
    heap.var_regs.push(Addr(6).into());
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [
            (2, (Func, 2)),
            (3, (Con, q)),
            (6, (Tup, 2)),
            (7, (Con, a)),
            (8, (Con, a)),
        ]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());
}

#[test]
fn sub_walk_with_arg_jump() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);
    let mut sub = Substitution::default();

    //p(q((a,a)),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, q),
        (Arg, 0),
        (Con, a),
        (Tup, 2),
        (Con, a),
        (Con, a),
    ];
    sub.set_arg(0, Addr(6));
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [
            (2, (Func, 2)),
            (3, (Con, q)),
            (6, (Tup, 2)),
            (7, (Con, a)),
            (8, (Con, a)),
        ]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());
}

#[test]
fn sub_walk_with_arg_var_jump() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let mut heap = QueryHeap::new(&prog);
    let mut sub = Substitution::default();

    //Arg jump first
    //p(q(((b,b),a)),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, q),
        (Arg, 0),
        (Con, a),
        (Tup, 2),
        (Var, 0),
        (Con, a),
        (Tup, 2),
        (Con, b),
        (Con, b),
    ];
    sub.set_arg(0, Addr(6));
    heap.var_regs.push(Addr(9).into());
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [
            (2, (Func, 2)),
            (3, (Con, q)),
            (6, (Tup, 2)),
            (9, (Tup, 2)),
            (10, (Con, b)),
            (11, (Con, b)),
            (8, (Con, a)),
        ]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());

    //Ref jump first
    //p(q(((b,b),a)),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, q),
        (Var, 0),
        (Con, a),
        (Tup, 2),
        (Arg, 0),
        (Con, a),
        (Tup, 2),
        (Con, b),
        (Con, b),
    ];
    let mut sub = Substitution::default();
    sub.set_arg(0, Addr(9));
    heap.var_regs[0] = Addr(6).into();
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [
            (2, (Func, 2)),
            (3, (Con, q)),
            (6, (Tup, 2)),
            (9, (Tup, 2)),
            (10, (Con, b)),
            (11, (Con, b)),
            (8, (Con, a)),
        ]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());

    //arg -> ref -> addr
    //p(q((a,a)),a)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, q),
        (Arg, 0),
        (Con, a),
        (Tup, 2),
        (Con, a),
        (Con, a),
    ];
    let mut sub = Substitution::default();
    sub.set_arg(0, VarId(0));
    heap.var_regs = vec![VarId(1).into(), Addr(6).into()];
    let mut walk = TermWalk::new(0);
    //walk to first argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    //create sub_walk
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(
        cells,
        [
            (2, (Func, 2)),
            (3, (Con, q)),
            (6, (Tup, 2)),
            (7, (Con, a)),
            (8, (Con, a)),
        ]
    );
    assert_eq!(walk.next_cell(&heap), Some((Con, a)));
    assert!(walk.next_cell(&heap).is_none());
}

#[test]
fn return_from_jump_before_subwalk() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let r = symbols.insert_const("r");
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let mut heap = QueryHeap::new(&prog);
    let sub = Substitution::default();

    //p(X,q(a)), X -> r(b)
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Var, 0),
        (Func, 2),
        (Con, q),
        (Con, a),
        (Func, 2),
        (Con, r),
        (Con, b),
    ];
    heap.var_regs.push(Addr(6).into());
    let mut walk = TermWalk::new(0);
    assert_eq!(walk.next_cell(&heap), Some((Func, 3)));
    assert_eq!(walk.next_cell(&heap), Some((Con, p)));
    //jump to r(b) and walk all of it
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    assert_eq!(walk.next_cell(&heap), Some((Con, r)));
    assert_eq!(walk.next_cell(&heap), Some((Con, b)));
    //back from the jump, at the second argument
    assert_eq!(walk.next_cell(&heap), Some((Func, 2)));
    let mut sub_walk = walk.sub_walk(&heap);
    let cells = accumulate_cells(&heap, &mut sub_walk, &sub);
    assert_eq!(cells, [(3, (Func, 2)), (4, (Con, q)), (5, (Con, a))]);
    assert!(walk.next_cell(&heap).is_none());
}

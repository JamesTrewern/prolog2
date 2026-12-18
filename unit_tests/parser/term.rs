use crate::app::SymbolDB;
use crate::term_utils::*;
use std::collections::HashMap;

use super::{CompoundKind::*, Term::*};
use crate::heap::{Heap, ProgramHeap, QueryHeap, Tag, EMPTY_LIS, LIS};

use fsize::fsize;

#[test]
fn encode_argument() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut heap = QueryHeap::new(&prog);
    let mut var_values = HashMap::new();
    let x = Variable("X".into());
    let y = Variable("Y".into());
    x.clone().encode(&mut heap, &mut var_values, false, symbols);
    y.clone().encode(&mut heap, &mut var_values, false, symbols);
    x.encode(&mut heap, &mut var_values, false, symbols);
    y.encode(&mut heap, &mut var_values, false, symbols);

    assert_eq!(
        heap.cells,
        [(Tag::Arg, 0), (Tag::Arg, 1), (Tag::Arg, 0), (Tag::Arg, 1),]
    );
}

#[test]
fn encode_var() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut heap = QueryHeap::new(&prog);
    let mut var_values = HashMap::new();
    let x = Variable("X".into());
    let y = Variable("Y".into());
    x.clone().encode(&mut heap, &mut var_values, true, symbols);
    y.clone().encode(&mut heap, &mut var_values, true, symbols);
    x.encode(&mut heap, &mut var_values, true, symbols);
    y.encode(&mut heap, &mut var_values, true, symbols);

    assert_eq!(
        heap.cells,
        [(Tag::Var, 0), (Tag::Var, 1), (Tag::Var, 0), (Tag::Var, 1),]
    );
}

#[test]
fn encode_unit() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");

    let mut heap = QueryHeap::new(&prog);
    let unit = Constant("a".into());
    let addr = unit.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "a");
    assert_eq!(heap.cells, [(Tag::Con, a)]);

    let mut heap = QueryHeap::new(&prog);
    let unit = Int(10);
    let addr = unit.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "10");
    assert_eq!(heap.cells, [(Tag::Int, 10)]);

    let mut heap = QueryHeap::new(&prog);
    let value: isize = -10;
    let unit = Int(value);
    let addr = unit.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "-10");
    assert_eq!(heap.cells, [(Tag::Int, isize::cast_unsigned(value))]);

    let mut heap = QueryHeap::new(&prog);
    let value: fsize = 1.1;
    let unit = Float(value);
    let addr = unit.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "1.1");

    #[cfg(target_pointer_width = "32")]
    assert_eq!(heap.cells, [(Tag::Flt, value.to_bits() as usize)]);

    #[cfg(target_pointer_width = "64")]
    assert_eq!(heap.cells, [(Tag::Flt, value.to_bits() as usize)]);

    let mut heap = QueryHeap::new(&prog);
    let value: fsize = -1.1;
    let unit = Float(value);
    let addr = unit.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "-1.1");

    #[cfg(target_pointer_width = "32")]
    assert_eq!(heap.cells, [(Tag::Flt, value.to_bits() as usize)]);

    #[cfg(target_pointer_width = "64")]
    assert_eq!(heap.cells, [(Tag::Flt, value.to_bits() as usize)]);
}

#[test]
fn program_encode_compound() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let start = heap.heap_len();
    let term = Compound(Func, vec![p.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p(X,a)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Arg, 0),
            (Tag::Con, a_id),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(Func, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "Q(a,Q)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Arg, 0),
            (Tag::Con, a_id),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    // assert_eq!(heap.term_string(addr, symbols), "p(f(X),X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    // assert_eq!(heap.term_string(addr, symbols), "p((f,X),X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    // assert_eq!(heap.term_string(addr, symbols), "p({f,X},X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Func,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    // assert_eq!(heap.term_string(addr, symbols), "p([f,X],X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Lis, 0),
            (Tag::Con, f_id),
            (Tag::Lis, 0),
            (Tag::Arg, 0),
            EMPTY_LIS,
            (Tag::Arg, 0),
        ]
    );
}

#[test]
fn query_encode_compound() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Func, vec![p.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p(X,a)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Var, 0),
            (Tag::Con, a_id),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Func, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "Q(a,Q)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Var, 0),
            (Tag::Con, a_id),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p(f(X),X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p((f,X),X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Func,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p({f,X},X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Func,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "p([f,X],X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Func, 3),
            (Tag::Con, p_id),
            LIS,
            (Tag::Con, f_id),
            LIS,
            (Tag::Var, 0),
            EMPTY_LIS,
            (Tag::Var, 0),
        ]
    );
}

#[test]
fn program_encode_tuple() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let start = heap.heap_len();

    let term = Compound(Tup, vec![p.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,X,a)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Arg, 0),
            (Tag::Con, a_id),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(Tup, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(Q,a,Q)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Arg, 0),
            (Tag::Con, a_id),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,f(X),X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,(f,X),X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,{f,X},X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Tup,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,[f,X],X)");
    assert_eq!(
        heap[start..],
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            LIS,
            (Tag::Con, f_id),
            LIS,
            (Tag::Arg, 0),
            EMPTY_LIS,
            (Tag::Arg, 0),
        ]
    );
}

#[test]
fn query_encode_tuple() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Tup, vec![p.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,X,a)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Var, 0),
            (Tag::Con, a_id),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Tup, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(Q,a,Q)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Var, 0),
            (Tag::Con, a_id),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,f(X),X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,(f,X),X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Tup,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,{f,X},X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Tup,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "(p,[f,X],X)");
    assert_eq!(
        heap.cells,
        [
            (Tag::Tup, 3),
            (Tag::Con, p_id),
            LIS,
            (Tag::Con, f_id),
            LIS,
            (Tag::Var, 0),
            EMPTY_LIS,
            (Tag::Var, 0),
        ]
    );
}

#[test]
fn program_encode_set() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let start = heap.heap_len();

    let term = Compound(Set, vec![a.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{a,X}");
    assert_eq!(
        heap[start..],
        [(Tag::Set, 2), (Tag::Con, a_id), (Tag::Arg, 0),]
    );

    let start = heap.heap_len();

    let term = Compound(Set, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{a,Q}");
    assert_eq!(
        heap[start..],
        [(Tag::Set, 2), (Tag::Con, a_id), (Tag::Arg, 0)]
    );

    let start = heap.heap_len();

    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{f(X),p,X}");
    assert_eq!(
        heap[start..],
        [
            (Tag::Set, 3),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Con, p_id),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{(f,X),p,X}");
    assert_eq!(
        heap[start..],
        [
            (Tag::Set, 3),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Con, p_id),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{{f,X},p,X}");
    assert_eq!(
        heap[start..],
        [
            (Tag::Set, 3),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Arg, 0),
            (Tag::Con, p_id),
            (Tag::Arg, 0),
        ]
    );

    let start = heap.heap_len();

    let term = Compound(
        Set,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{[f,X],p,X}");
    assert_eq!(
        heap[start..],
        [
            (Tag::Set, 3),
            LIS,
            (Tag::Con, f_id),
            LIS,
            (Tag::Arg, 0),
            EMPTY_LIS,
            (Tag::Con, p_id),
            (Tag::Arg, 0),
        ]
    );
}

#[test]
fn query_encode_set() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p_id = symbols.insert_const("p");
    let a_id = symbols.insert_const("a");
    let f_id = symbols.insert_const("f");

    let p = Constant("p".into());
    let q = Variable("Q".into());
    let x = Variable("X".into());
    let _y = Variable("Y".into());
    let a = Constant("a".into());
    let f = Constant("f".into());

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Set, vec![a.clone(), x.clone(), a.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{a,X}");
    assert_eq!(
        heap.cells,
        [(Tag::Set, 2), (Tag::Con, a_id), (Tag::Var, 0),]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(Set, vec![q.clone(), a.clone(), q.clone()]);
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{a,Q}");
    assert_eq!(
        heap.cells,
        [(Tag::Set, 2), (Tag::Con, a_id), (Tag::Var, 0),]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Func, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{f(X),p,X}");
    assert_eq!(
        heap.cells,
        [
            (Tag::Set, 3),
            (Tag::Func, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Con, p_id),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Tup, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{(f,X),p,X}");
    assert_eq!(
        heap.cells,
        [
            (Tag::Set, 3),
            (Tag::Tup, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Con, p_id),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Set,
        vec![
            p.clone(),
            Compound(Set, vec![f.clone(), x.clone()]),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{{f,X},p,X}");
    assert_eq!(
        heap.cells,
        [
            (Tag::Set, 3),
            (Tag::Set, 2),
            (Tag::Con, f_id),
            (Tag::Var, 0),
            (Tag::Con, p_id),
            (Tag::Var, 0),
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = Compound(
        Set,
        vec![
            p.clone(),
            List(vec![f.clone(), x.clone()], Box::new(EmptyList)),
            x.clone(),
        ],
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "{[f,X],p,X}");
    assert_eq!(
        heap.cells,
        [
            (Tag::Set, 3),
            LIS,
            (Tag::Con, f_id),
            LIS,
            (Tag::Var, 0),
            EMPTY_LIS,
            (Tag::Con, p_id),
            (Tag::Var, 0),
        ]
    );
}

#[test]
fn program_encode_list() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a_id = symbols.insert_const("a");

    let q = Variable("Q".into());
    let x = Variable("X".into());
    let a = Constant("a".into());

    let start = heap.heap_len();

    let term = List(vec![a.clone(), x.clone(), a.clone()], Box::new(EmptyList));
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[a,X,a]");
    assert_eq!(
        heap[start..],
        [
            LIS,
            (Tag::Con, a_id),
            LIS,
            (Tag::Arg, 0),
            LIS,
            (Tag::Con, a_id),
            EMPTY_LIS,
        ]
    );

    let start = heap.heap_len();

    let term = List(vec![q.clone(), a.clone()], Box::new(q.clone()));
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[Q,a|Q]");
    assert_eq!(
        heap[start..],
        [LIS, (Tag::Arg, 0), LIS, (Tag::Con, a_id), (Tag::Arg, 0),]
    );

    let start = heap.heap_len();

    let term = List(
        vec![
            List(vec![Int(1), Int(2), Int(3)], Box::new(EmptyList)),
            EmptyList,
            List(vec![EmptyList], Box::new(q.clone())),
        ],
        Box::new(q.clone()),
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), false, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[[1,2,3],[],[[]|Q]|Q]");
    assert_eq!(
        heap[start..],
        [
            LIS,
            LIS,
            (Tag::Int, 1),
            LIS,
            (Tag::Int, 2),
            LIS,
            (Tag::Int, 3),
            EMPTY_LIS,
            LIS,
            EMPTY_LIS,
            LIS,
            LIS,
            EMPTY_LIS,
            (Tag::Arg, 0),
            (Tag::Arg, 0),
        ]
    );
}

#[test]
fn query_encode_list() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a_id = symbols.insert_const("a");

    let q = Variable("Q".into());
    let x = Variable("X".into());
    let a = Constant("a".into());

    let mut heap = QueryHeap::new(&prog);
    let term = List(vec![a.clone(), x.clone(), a.clone()], Box::new(EmptyList));
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[a,X,a]");
    assert_eq!(
        heap.cells,
        [
            LIS,
            (Tag::Con, a_id),
            LIS,
            (Tag::Var, 0),
            LIS,
            (Tag::Con, a_id),
            EMPTY_LIS,
        ]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = List(vec![q.clone(), a.clone()], Box::new(q.clone()));
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[Q,a|Q]");
    assert_eq!(
        heap.cells,
        [LIS, (Tag::Var, 0), LIS, (Tag::Con, a_id), (Tag::Var, 0),]
    );

    let mut heap = QueryHeap::new(&prog);
    let term = List(
        vec![
            List(vec![Int(1), Int(2), Int(3)], Box::new(EmptyList)),
            EmptyList,
            List(vec![EmptyList], Box::new(q.clone())),
        ],
        Box::new(q.clone()),
    );
    let addr = term.encode(&mut heap, &mut HashMap::new(), true, symbols);
    assert_eq!(heap.term_string(addr, symbols), "[[1,2,3],[],[[]|Q]|Q]");
    assert_eq!(
        heap.cells,
        [
            LIS,
            LIS,
            (Tag::Int, 1),
            LIS,
            (Tag::Int, 2),
            LIS,
            (Tag::Int, 3),
            EMPTY_LIS,
            LIS,
            EMPTY_LIS,
            LIS,
            LIS,
            EMPTY_LIS,
            (Tag::Var, 0),
            (Tag::Var, 0),
        ]
    );
}

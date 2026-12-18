use crate::app::SymbolDB;
use crate::bindings::{Substitution, VarBind::*, VarReg};
use crate::term_utils::*;
use crate::test_helpers::{parse_clause, parse_term};
use crate::{
    heap::{Heap, ProgramHeap, QueryHeap, Tag::*, EMPTY_LIS, LIS},
    program::MAX_ARG_COUNT,
    resolution::unification::unify,
};

//-----------------------------------------------------------
//-------- Cases written as text ----------------------------
//-----------------------------------------------------------
//
// Most tests here give the two terms as Prolog text and say what
// unifying them does:
//
//     case("p(A,A)", "p(X,a)").given("X", "a").unifies(["a"], []);
//     case("p(A,A)", "p(a,b)").fails();
//
// The tests from `needs_rebuild flag` on lay their cells out by hand
// instead, so the unifier is also tested without the parser.

/// Which kind of variable a term's variables are.
#[derive(Clone, Copy, PartialEq)]
enum Side {
    /// Clause variables, `Arg` cells: written `A`, `B`, ... in order of
    /// first appearance, which is how they are printed.
    Clause,
    /// Query variables, `Var` cells.
    Query,
}

/// What a successful unification did: what each clause variable holds, and
/// each query variable it bound with its value.
type Bindings = (Vec<String>, Vec<(String, String)>);

/// One unification, with its terms given as text.
struct Case {
    sides: [(Side, &'static str); 2],
    /// Query variables bound beforehand, each to a term.
    givens: Vec<(&'static str, &'static str)>,
    swapped: bool,
}

/// `head`, as a clause would have it, unified with the query term `goal`.
fn case(head: &'static str, goal: &'static str) -> Case {
    Case::new([(Side::Clause, head), (Side::Query, goal)])
}

/// Two terms of one clause, sharing its variables.
fn clause_case(first: &'static str, second: &'static str) -> Case {
    Case::new([(Side::Clause, first), (Side::Clause, second)])
}

/// Two terms of one query, sharing its variables.
fn query_case(first: &'static str, second: &'static str) -> Case {
    Case::new([(Side::Query, first), (Side::Query, second)])
}

impl Case {
    fn new(sides: [(Side, &'static str); 2]) -> Self {
        Case {
            sides,
            givens: Vec::new(),
            swapped: false,
        }
    }

    /// Bind the query variable `var` to `term` before unifying. Another
    /// variable as the term makes `var` refer to it.
    fn given(mut self, var: &'static str, term: &'static str) -> Self {
        self.givens.push((var, term));
        self
    }

    /// Unify the second term with the first.
    fn swapped(mut self) -> Self {
        self.swapped = true;
        self
    }

    /// The terms unify. `args` is what each clause variable holds
    /// afterwards, `_` for one left unbound; `binds` is each query variable
    /// the unification bound, in the order bound, with its value.
    fn unifies<const A: usize, const V: usize>(self, args: [&str; A], binds: [(&str, &str); V]) {
        let text = self.text();
        let (got_args, got_binds) = self.run().unwrap_or_else(|| panic!("{text} should unify"));
        assert_eq!(got_args, args, "clause variables of {text}");
        let got_binds: Vec<(&str, &str)> = got_binds
            .iter()
            .map(|(var, value)| (var.as_str(), value.as_str()))
            .collect();
        assert_eq!(got_binds, binds, "query variables bound by {text}");
    }

    /// The terms do not unify, and trying leaves every variable as it was.
    fn fails(self) {
        let text = self.text();
        assert!(self.run().is_none(), "{text} should not unify");
    }

    fn text(&self) -> String {
        format!("{} with {}", self.sides[0].1, self.sides[1].1)
    }

    /// Build the terms and unify them, with registers for just the clause's
    /// variables and again with as many as a clause may have.
    fn run(self) -> Option<Bindings> {
        let symbols = SymbolDB::new();
        let mut heap = QueryHeap::new(&[]);
        let terms = |side| {
            self.sides
                .iter()
                .filter(move |(of, _)| *of == side)
                .map(|(_, term)| term.to_string())
        };

        // The clause terms as the arguments of one fact, so they share its
        // variables; the query terms and the givens likewise.
        let clause_terms: Vec<String> = terms(Side::Clause).collect();
        let (clause_addr, n_args) = if clause_terms.is_empty() {
            (0, 0)
        } else {
            let source = format!("t({}).", clause_terms.join(","));
            let clause = parse_clause(&mut heap, &source, &symbols);
            (clause.head(), clause.arg_count)
        };
        let query_terms: Vec<String> = terms(Side::Query)
            .chain(
                self.givens
                    .iter()
                    .map(|(var, term)| format!("v({var},{term})")),
            )
            .collect();
        let query_addr = if query_terms.is_empty() {
            0
        } else {
            parse_term(
                &mut heap,
                &format!("t({}).", query_terms.join(",")),
                &symbols,
            )
        };

        let mut next = [0, 0];
        let mut addrs = self.sides.map(|(side, _)| {
            let (of, addr) = match side {
                Side::Clause => (0, clause_addr),
                Side::Query => (1, query_addr),
            };
            next[of] += 1;
            argument(&heap, addr, next[of] - 1)
        });
        for index in 0..self.givens.len() {
            let given = argument(&heap, query_addr, next[1] + index);
            let (Var, var_id) = heap[given + 2] else {
                panic!("{} is not a variable", self.givens[index].0)
            };
            heap.var_regs[var_id] = match heap[given + 3] {
                (Var, other) => VarId(other).into(),
                _ => Addr(given + 3).into(),
            };
        }
        if self.swapped {
            addrs.swap(0, 1);
        }

        let exact = attempt(&mut heap, &symbols, addrs, n_args, n_args);
        let widest = attempt(&mut heap, &symbols, addrs, n_args, MAX_ARG_COUNT);
        assert_eq!(exact, widest, "the outcome depends on the register count");
        exact
    }
}

/// Where argument `n` of the compound at `addr` starts.
fn argument(heap: &QueryHeap, addr: usize, n: usize) -> usize {
    (0..n).fold(addr + 2, |addr, _| addr + heap.term_len(addr))
}

/// Whether the term at `addr` holds a clause variable, reading through the
/// query variables bound in it.
fn holds_arg(heap: &QueryHeap, addr: usize) -> bool {
    (addr..addr + heap.term_len(addr)).any(|addr| match heap[addr] {
        (Arg, _) => true,
        (Var, var_id) => matches!(heap.var_deref(var_id), Addr(to) if holds_arg(heap, to)),
        _ => false,
    })
}

/// Unify once and undo it, giving what it did as text.
///
/// Checked on the way: a failure leaves every variable as it was, and a
/// query variable is flagged for rebuilding exactly when what it was bound
/// to holds a clause variable.
fn attempt(
    heap: &mut QueryHeap,
    symbols: &SymbolDB,
    [first, second]: [usize; 2],
    n_args: usize,
    arg_count: usize,
) -> Option<Bindings> {
    let before = heap.var_regs.clone();
    let Some(substitution) = unify(heap, first, second, arg_count) else {
        assert_eq!(heap.var_regs, before, "a failed unification left a binding");
        return None;
    };
    let value = |heap: &QueryHeap, var_id| match heap.var_deref(var_id) {
        VarId(var_id) => heap.var_string(var_id, symbols),
        Addr(addr) => heap.term_string(addr, symbols),
    };
    let args = (0..n_args)
        .map(|arg_id| match substitution.arg(arg_id) {
            None => "_".to_string(),
            Some(VarId(var_id)) => value(heap, var_id),
            Some(Addr(addr)) => heap.term_string(addr, symbols),
        })
        .collect();
    let binds = substitution
        .bound_vars
        .iter()
        .zip(&substitution.needs_rebuild)
        .map(|(&var_id, &needs_rebuild)| {
            let to_arg_term = matches!(
                heap.var_regs[var_id].binding(),
                Some(Addr(addr)) if holds_arg(heap, addr)
            );
            let name = heap.var_string(var_id, symbols);
            assert_eq!(needs_rebuild, to_arg_term, "needs_rebuild of {name}");
            (name, value(heap, var_id))
        })
        .collect();
    heap.unbind(&substitution.bound_vars);
    assert_eq!(heap.var_regs, before, "undoing the bindings");
    Some((args, binds))
}

//-----------------------------------------------------------
//-------- Func/Tup Unification ----------------------------
//-----------------------------------------------------------

#[test]
fn equal_func() {
    //Constant Func
    query_case("p(a)", "p(a)").unifies([], []);
    //Same Ref Func
    query_case("p(X)", "p(X)").unifies([], []);
    //Same Arg Func
    clause_case("p(A)", "p(A)").unifies(["_"], []);
}

#[test]
fn equal_tup() {
    //Constant Func
    query_case("(p,a)", "(p,a)").unifies([], []);
    //Same Ref Func
    query_case("(p,X)", "(p,X)").unifies([], []);
    //Same Arg Func
    clause_case("(p,A)", "(p,A)").unifies(["_"], []);
}

#[test]
fn equal_func_var_jump() {
    //Simple ref jump
    query_case("p(a)", "p(X)").given("X", "a").unifies([], []);
    //Ref chain jump
    query_case("p(a)", "p(X)")
        .given("X", "Y")
        .given("Y", "a")
        .unifies([], []);
}

#[test]
fn equal_func_arg_jump() {
    //Simple arg jump: p(A,A) vs p(a,a). The second A is read through its
    //binding to the first a.
    case("p(A,A)", "p(a,a)").unifies(["a"], []);
    //The jump lands on a different constant: p(A,A) vs p(a,b)
    case("p(A,A)", "p(a,b)").fails();
    //Arg to ref jump: p(A,A) vs p(X,a), X -> a
    case("p(A,A)", "p(X,a)").given("X", "a").unifies(["a"], []);
    //Arg to ref chain jump: X -> Y -> a
    case("p(A,A)", "p(X,a)")
        .given("X", "Y")
        .given("Y", "a")
        .unifies(["a"], []);
    //The chain ends on a different constant: X -> Y -> b
    case("p(A,A)", "p(X,a)")
        .given("X", "Y")
        .given("Y", "b")
        .fails();
}

#[test]
fn equal_nested_func() {
    //Basic
    query_case("p(q(a))", "p(q(a))").unifies([], []);
    //Nested Ref jump
    query_case("p(q(a))", "p(X)")
        .given("X", "q(a)")
        .unifies([], []);
    //Nested Arg jump
    case("(A,p(A))", "(q(a),p(q(a)))").unifies(["q(a)"], []);
    //Nested both Ref Jump
    query_case("p(X)", "p(Y)")
        .given("X", "q(a)")
        .given("Y", "q(a)")
        .unifies([], []);
}

//-----------------------------------------------------------
//-------- Set unification ----------------------------------
//-----------------------------------------------------------

#[test]
fn equal_set() {
    //Same order
    query_case("{a,b,c}", "{a,b,c}").unifies([], []);
    query_case("{a,b,c}", "{c,a,b}").unifies([], []);
}

/// Set elements may be longer than one cell: `{f(a),b}` against
/// `{b,f(a)}`, `{f(a),c}` and `{g(a),b}`, each inside `s(_, z)` so that the
/// walk has to resume in the right place after the set.
#[test]
fn set_with_compound_elements() {
    query_case("s({f(a),b},z)", "s({b,f(a)},z)").unifies([], []);
    query_case("s({f(a),b},z)", "s({f(a),c},z)").fails();
    query_case("s({f(a),b},z)", "s({g(a),b},z)").fails();
    query_case("s({f(a),b},z)", "s({b,f(a)},a)").fails();
}

//-----------------------------------------------------------
//-------- List unification ---------------------------------
//-----------------------------------------------------------

#[test]
fn equal_list() {
    //Proper List
    query_case("[a,b,c]", "[a,b,c]").unifies([], []);
    //Const tail
    query_case("[a,b|c]", "[a,b|c]").unifies([], []);
    //Nested List
    //[[a,b],c]
    query_case("[[a,b]|c]", "[[a,b]|c]").unifies([], []);
    //Nested List const tail
    //[[a,b],c]
    query_case("[[a,b]|c]", "[[a,b]|c]").unifies([], []);
}

/// `[a,b,c]` vs `[a,b,c]` where the rhs reaches parts of the list through
/// bound `Ref` cells. Every case is structurally equal, so unification must
/// succeed without creating any new bindings.
#[test]
fn equal_proper_list_with_var_jump() {
    //Jump at a head position: [a,b,c] vs [X,b,c] where X -> a
    query_case("[a,b,c]", "[X,b,c]")
        .given("X", "a")
        .unifies([], []);
    //Jump at a tail position: [a,b,c] vs [a,b|X] where X -> [c]
    query_case("[a,b,c]", "[a,b|X]")
        .given("X", "[c]")
        .unifies([], []);
    //Same tail jump, but reached through a ref chain X -> Y -> [c]
    query_case("[a,b,c]", "[a,b|X]")
        .given("X", "Y")
        .given("Y", "[c]")
        .unifies([], []);
    //Jump at the root: [a,b,c] vs X where X -> [a,b,c]
    query_case("[a,b,c]", "X")
        .given("X", "[a,b,c]")
        .unifies([], []);
    //A jump landing on the wrong constant must fail: [a,b,c] vs [X,b,c], X -> c
    query_case("[a,b,c]", "[X,b,c]").given("X", "c").fails();
}

/// Improper list `[a,b|c]` vs itself, with the rhs reaching the head, the
/// partial tail and the constant tail through bound `Ref` cells.
#[test]
fn equal_con_tail_list_with_var_jump() {
    //Jump at a head position: [a,b|c] vs [X,b|c] where X -> a
    query_case("[a,b|c]", "[X,b|c]")
        .given("X", "a")
        .unifies([], []);
    //Jump at the constant tail: [a,b|c] vs [a,b|X] where X -> c
    query_case("[a,b|c]", "[a,b|X]")
        .given("X", "c")
        .unifies([], []);
    //Same, through a ref chain X -> Y -> c
    query_case("[a,b|c]", "[a,b|X]")
        .given("X", "Y")
        .given("Y", "c")
        .unifies([], []);
    //Jump at a partial tail: [a,b|c] vs [a|X] where X -> [b|c]
    query_case("[a,b|c]", "[a|X]")
        .given("X", "[b|c]")
        .unifies([], []);
    //A jump landing on the wrong tail constant must fail
    query_case("[a,b|c]", "[a,b|X]").given("X", "b").fails();
}

/// Nested list `[[a,b],c]` vs itself, with the rhs reaching the inner list,
/// an element of the inner list, and the outer tail through bound `Ref`s.
#[test]
fn equal_nested_list_with_var_jump() {
    //Jump replacing the whole inner list: [[a,b],c] vs [X,c] where X -> [a,b]
    query_case("[[a,b],c]", "[X,c]")
        .given("X", "[a,b]")
        .unifies([], []);
    //Same, through a ref chain X -> Y -> [a,b]
    query_case("[[a,b],c]", "[X,c]")
        .given("X", "Y")
        .given("Y", "[a,b]")
        .unifies([], []);
    //Jump inside the inner list: [[a,b],c] vs [[a,X],c] where X -> b
    query_case("[[a,b],c]", "[[a,X],c]")
        .given("X", "b")
        .unifies([], []);
    //Jump at the outer tail: [[a,b],c] vs [[a,b]|X] where X -> [c]
    query_case("[[a,b],c]", "[[a,b]|X]")
        .given("X", "[c]")
        .unifies([], []);
    //A jump landing on a differently shaped inner list must fail
    query_case("[[a,b],c]", "[X,c]").given("X", "[a,c]").fails();
}

/// An `Arg` bound earlier in the same unification must be dereferenced when
/// it is met again inside a proper list. The clause term binds `A` from the
/// first tuple slot, then re-uses `A` at a head / tail position of a list.
#[test]
fn equal_proper_list_with_arg_jump() {
    //Arg jump at a head position: (A,[A,b,c]) vs (a,[a,b,c])
    case("(A,[A,b,c])", "(a,[a,b,c])").unifies(["a"], []);
    //Arg jump at a tail position: (A,[a,b|A]) vs ([c],[a,b,c])
    case("(A,[a,b|A])", "([c],[a,b,c])").unifies(["[c]"], []);
    //Arg jump at the root of a list: (A,A) vs ([a,b,c],[a,b,c])
    case("(A,A)", "([a,b,c],[a,b,c])").unifies(["[a,b,c]"], []);
    //An arg jump onto a conflicting element must fail: (A,[A,b,c]) vs (a,[c,b,c])
    case("(A,[A,b,c])", "(a,[c,b,c])").fails();
}

/// As `equal_proper_list_with_arg_jump`, but the list is improper so the
/// re-used `Arg` sits in a constant-tail position.
#[test]
fn equal_con_tail_list_with_arg_jump() {
    //Arg jump at the constant tail: (A,[a|A]) vs (c,[a|c])
    case("(A,[a|A])", "(c,[a|c])").unifies(["c"], []);
    //Arg jump at a head position: (A,[A|c]) vs (a,[a|c])
    case("(A,[A|c])", "(a,[a|c])").unifies(["a"], []);
    //Arg bound to a partial improper list: (A,[a,b|c]) vs ([b|c],[a,b|c])
    case("(A,[a|A])", "([b|c],[a,b|c])").unifies(["[b|c]"], []);
    //A conflicting tail must fail: (A,[a|A]) vs (c,[a|b])
    case("(A,[a|A])", "(c,[a|b])").fails();
}

/// As `equal_proper_list_with_arg_jump`, but the `Arg` stands for a nested
/// list, so the jump target is itself a list.
#[test]
fn equal_nested_list_with_arg_jump() {
    //Arg standing for the inner list: (A,[A,c]) vs ([a,b],[[a,b],c])
    case("(A,[A,c])", "([a,b],[[a,b],c])").unifies(["[a,b]"], []);
    //Arg nested inside the inner list: (A,[[a,A],c]) vs (b,[[a,b],c])
    case("(A,[[a,A],c])", "(b,[[a,b],c])").unifies(["b"], []);
    //A conflicting nested element must fail: (A,[A,c]) vs ([a,b],[[a,c],c])
    case("(A,[A,c])", "([a,b],[[a,c],c])").fails();
}

/// Two-hop jump: `Arg` -> `Ref` -> list.
///
/// `(A,A,A)` vs `(X,[a,b,c],[a,b,c])`:
///   1. `A = X`             (arg_reg[0] = Var(0), X still unbound)
///   2. `A = [a,b,c]`       (`A` derefs to `X`, so `X` binds to the list and
///      arg_reg[0] must be updated to that address)
///   3. `A = [a,b,c]`       (`A` must now jump straight to the bound list)
///
/// Step 3 is the interesting one: the walk has to follow the arg through the
/// ref it was bound to and land on the list.
#[test]
fn equal_proper_list_with_arg_var_jump() {
    case("(A,A,A)", "(X,[a,b,c],[a,b,c])").unifies(["[a,b,c]"], [("X", "[a,b,c]")]);
    //Same shape, but the second list differs so the jump must expose the clash
    case("(A,A,A)", "(X,[a,b,c],[a,b,b])").fails();
}

/// `Arg` -> `Ref` -> improper list, see `equal_proper_list_with_arg_ref_jump`.
#[test]
fn equal_con_tail_list_with_arg_var_jump() {
    case("(A,A,A)", "(X,[a,b|c],[a,b|c])").unifies(["[a,b|c]"], [("X", "[a,b|c]")]);
    //A proper list cannot unify with an improper one of the same prefix
    case("(A,A,A)", "(X,[a,b|c],[a,b,c])").fails();
}

/// `Arg` -> `Ref` -> nested list, see `equal_proper_list_with_arg_ref_jump`.
#[test]
fn equal_nested_list_with_arg_var_jump() {
    case("(A,A,A)", "(X,[[a,b],c],[[a,b],c])").unifies(["[[a,b],c]"], [("X", "[[a,b],c]")]);
    //A differing inner element must be caught after the jump
    case("(A,A,A)", "(X,[[a,b],c],[[a,c],c])").fails();
}

/// Both tails are the *same* `Arg`, so nothing needs binding — the two
/// tails are already identical and unification is a pure structural check
/// over the prefixes.
#[test]
fn unify_tail_same_arg() {
    //[a,b|A] vs [a,b|A]
    clause_case("[a,b|A]", "[a,b|A]").unifies(["_"], []);
    //Same tail arg but a clashing prefix must still fail: [a|A] vs [b|A]
    clause_case("[a|A]", "[b|A]").fails();
    //A shared tail arg nested one list deep: [[a|A],b] vs [[a|A],b]
    clause_case("[[a|A],b]", "[[a|A],b]").unifies(["_"], []);
}

/// A list tail that is an `Arg` meeting a list tail that is an (ultimately
/// unbound) `Ref`. The arg register records the variable; no heap variable
/// is bound.
#[test]
fn unify_tail_arg_to_var() {
    //arg to unbound ref: [a,b|A] vs [a,b|X]
    case("[a,b|A]", "[a,b|X]").unifies(["X"], []);
    //Same, with the arg on the right hand side
    case("[a,b|A]", "[a,b|X]").swapped().unifies(["X"], []);
    //arg to ref bound to other ref: X -> Y, so A must record the end of the chain
    case("[a,b|A]", "[a,b|X]")
        .given("X", "Y")
        .unifies(["Y"], []);
    //Longer chain X -> Y -> Z
    case("[a,b|A]", "[a,b|X]")
        .given("X", "Y")
        .given("Y", "Z")
        .unifies(["Z"], []);
}

/// Two unbound `Ref` tails meeting: one variable is bound to the other.
#[test]
fn unify_var_tails() {
    //[a,b|X] vs [a,b|Y]
    query_case("[a,b|X]", "[a,b|Y]").unifies([], [("X", "Y")]);
    //The same variable on both tails needs no binding: [a,b|X] vs [a,b|X]
    query_case("[a,b|X]", "[a,b|X]").unifies([], []);
    //Through chains on both sides: X -> Z, Y -> W
    query_case("[a,b|X]", "[a,b|Y]")
        .given("X", "Z")
        .given("Y", "W")
        .unifies([], [("Z", "W")]);
    //Two chains that already meet at the same variable need no binding
    query_case("[a,b|X]", "[a,b|Y]")
        .given("X", "Z")
        .given("Y", "Z")
        .unifies([], []);
}

/// The list tails are `Arg`s on the clause side, both bound to query
/// variables during the same unification. When the second pair meets, the
/// arg has to deref through the variable it was bound to, and binding the
/// two variables together must be reflected back into the arg register.
#[test]
fn unify_var_tails_through_arg() {
    //([a|A],[a|A]) vs ([a|X],[a|Y])
    case("([a|A],[a|A])", "([a|X],[a|Y])").unifies(["Y"], [("X", "Y")]);
    //Same, but the second query variable is behind a chain Y -> Z
    case("([a|A],[a|A])", "([a|X],[a|Y])")
        .given("Y", "Z")
        .unifies(["Z"], [("X", "Z")]);
    //Both tails meet the same variable, so nothing is bound
    case("([a|A],[a|A])", "([a|X],[a|X])").unifies(["X"], []);
}

/// `[a,b|X]` vs `[a,b]` — the open tail `X` must bind to the `[]` cell.
#[test]
fn bind_var_tail_to_empty_list() {
    //Standard
    query_case("[a,b|X]", "[a,b]").unifies([], [("X", "[]")]);
    //Switch lhs/rhs
    query_case("[a,b]", "[a,b|X]").unifies([], [("X", "[]")]);
    //Through Ref Chain: X -> Y, so the end of the chain is what binds
    query_case("[a,b|X]", "[a,b]")
        .given("X", "Y")
        .unifies([], [("Y", "[]")]);
    //Through Arg: (A,[a,b|A]) vs (X,[a,b])
    //  A = X, then A (i.e. X) meets [] and must bind to it.
    case("(A,[a,b|A])", "(X,[a,b])").unifies(["[]"], [("X", "[]")]);
    //An open tail must not paper over a short rhs: [a,b|X] vs [a].
    //`b` has no counterpart, so this has to fail.
    //
    //Regression: `LIS` is `(Lis, 0)` and `EMPTY_LIS` is `(ELis, 0)`, so
    //comparing only the cell values once took a cons cell and `[]` as
    //equal, and `[a]` unified with `[a,b]`.
    query_case("[a,b|X]", "[a]").fails();
}

/// `[a|X]` vs `[a,b,c]` — the open tail `X` must bind to the remaining
/// list `[b,c]`, i.e. to the cons cell that starts it.
#[test]
fn bind_var_tail_to_other_list() {
    //Standard
    query_case("[a|X]", "[a,b,c]").unifies([], [("X", "[b,c]")]);
    //Switch lhs/rhs
    query_case("[a,b,c]", "[a|X]").unifies([], [("X", "[b,c]")]);
    //Through Ref Chain: X -> Y
    query_case("[a|X]", "[a,b,c]")
        .given("X", "Y")
        .unifies([], [("Y", "[b,c]")]);
    //Through Arg: (A,[a|A]) vs (X,[a,b,c])
    case("(A,[a|A])", "(X,[a,b,c])").unifies(["[b,c]"], [("X", "[b,c]")]);
    //Two open tails that are already the same variable: (A,[a|A]) vs (X,[a|X]).
    //A = X makes the second components identical, so this succeeds and binds
    //nothing beyond the arg register.
    case("(A,[a|A])", "(X,[a|X])").unifies(["X"], []);
    //Occurs check: (A,A) vs (X,[a|X]) would make X = [a|X]
    case("(A,A)", "(X,[a|X])").fails();
    //The failed binding must be rolled back
    //A distinct tail variable is fine: (A,A) vs (X,[a|Y])
    case("(A,A)", "(X,[a|Y])").unifies(["[a|Y]"], [("X", "[a|Y]")]);
}

/// `[a,b|X]` vs `[a,b|c]` — the open tail binds to a plain constant,
/// producing the improper list `[a,b|c]`.
#[test]
fn bind_var_tail_to_con() {
    //Standard
    query_case("[a,b|X]", "[a,b|c]").unifies([], [("X", "c")]);
    //Switch lhs/rhs
    query_case("[a,b|c]", "[a,b|X]").unifies([], [("X", "c")]);
    //Through Ref Chain: X -> Y
    query_case("[a,b|X]", "[a,b|c]")
        .given("X", "Y")
        .unifies([], [("Y", "c")]);
    //Through Arg: (A,[a,b|A]) vs (X,[a,b|c])
    case("(A,[a,b|A])", "(X,[a,b|c])").unifies(["c"], [("X", "c")]);
}

/// `[a|X]` vs `[a,[b,c]]` — the open tail binds to the remaining list,
/// whose single element is itself a list.
#[test]
fn bind_var_tail_to_mested_list() {
    //Standard
    query_case("[a|X]", "[a,[b,c]]").unifies([], [("X", "[[b,c]]")]);
    //Switch lhs/rhs
    query_case("[a,[b,c]]", "[a|X]").unifies([], [("X", "[[b,c]]")]);
    //Through Ref Chain: X -> Y
    query_case("[a|X]", "[a,[b,c]]")
        .given("X", "Y")
        .unifies([], [("Y", "[[b,c]]")]);
    //Binding the head of a nested list: [[a|X],c] vs [[a,b],c]
    query_case("[[a|X],c]", "[[a,b],c]").unifies([], [("X", "[b]")]);
    //Through Arg: (A,[a|A]) vs (X,[a,[b,c]])
    case("(A,[a|A])", "(X,[a,[b,c]])").unifies(["[[b,c]]"], [("X", "[[b,c]]")]);
}

/// `[a,b|A]` vs `[a,b]` — the clause's open tail records `[]` in its arg
/// register. No query variable is touched.
#[test]
fn bind_arg_tail_to_empty_list() {
    //Standard
    case("[a,b|A]", "[a,b]").unifies(["[]"], []);
    //Switch lhs/rhs
    case("[a,b|A]", "[a,b]").swapped().unifies(["[]"], []);
    //Through Ref Chain: [a,b|A] vs [a,b|X] where X -> []
    case("[a,b|A]", "[a,b|X]")
        .given("X", "[]")
        .unifies(["[]"], []);
    //Longer chain X -> Y -> []
    case("[a,b|A]", "[a,b|X]")
        .given("X", "Y")
        .given("Y", "[]")
        .unifies(["[]"], []);
    //An open arg tail must not paper over a short rhs: [a,b|A] vs [a].
    //Regression: see the matching note in `bind_ref_tail_to_empty_list`.
    case("[a,b|A]", "[a]").fails();
}

/// `[a|A]` vs `[a,b,c]` — the arg register records the remaining list.
#[test]
fn bind_arg_tail_to_other_list() {
    //Standard
    case("[a|A]", "[a,b,c]").unifies(["[b,c]"], []);
    //Switch lhs/rhs
    case("[a|A]", "[a,b,c]").swapped().unifies(["[b,c]"], []);
    //Through Ref Chain: [a|A] vs [a|X] where X -> [b,c]
    case("[a|A]", "[a|X]")
        .given("X", "[b,c]")
        .unifies(["[b,c]"], []);
    //Longer chain X -> Y -> [b,c]
    case("[a|A]", "[a|X]")
        .given("X", "Y")
        .given("Y", "[b,c]")
        .unifies(["[b,c]"], []);
    //Occurs check: A vs [a|A] would need A = [a|A]
    clause_case("A", "[a|A]").fails();
    //A different arg in the tail is fine: A vs [a|B]
    clause_case("A", "[a|B]").unifies(["[a|B]", "_"], []);
}

/// `[a,b|A]` vs `[a,b|c]` — the arg register records the constant tail.
#[test]
fn bind_arg_tail_to_con() {
    //Standard
    case("[a,b|A]", "[a,b|c]").unifies(["c"], []);
    //Switch lhs/rhs
    case("[a,b|A]", "[a,b|c]").swapped().unifies(["c"], []);
    //Through Ref Chain: [a,b|A] vs [a,b|X] where X -> c
    case("[a,b|A]", "[a,b|X]")
        .given("X", "c")
        .unifies(["c"], []);
    //Longer chain X -> Y -> c
    case("[a,b|A]", "[a,b|X]")
        .given("X", "Y")
        .given("Y", "c")
        .unifies(["c"], []);
}

/// `[a|A]` vs `[a,[b,c]]` — the arg register records the remaining list,
/// whose single element is itself a list.
#[test]
fn bind_arg_tail_to_mested_list() {
    //Standard
    case("[a|A]", "[a,[b,c]]").unifies(["[[b,c]]"], []);
    //Switch lhs/rhs
    case("[a|A]", "[a,[b,c]]")
        .swapped()
        .unifies(["[[b,c]]"], []);
    //Binding the tail of a nested list: [[a|A],c] vs [[a,b],c]
    case("[[a|A],c]", "[[a,b],c]").unifies(["[b]"], []);
    //Through Ref Chain: [a|A] vs [a|X] where X -> [[b,c]]
    case("[a|A]", "[a|X]")
        .given("X", "[[b,c]]")
        .unifies(["[[b,c]]"], []);
    //Longer chain X -> Y -> [[b,c]]
    case("[a|A]", "[a|X]")
        .given("X", "Y")
        .given("Y", "[[b,c]]")
        .unifies(["[[b,c]]"], []);
}

//-----------------------------------------------------------
//----- Ref & Args (variable chaining) ----------------------
//-----------------------------------------------------------

#[test]
fn unify_vars() {
    //Simplest
    query_case("X", "Y").unifies([], [("X", "Y")]);
    //Through chain on rhs
    query_case("X", "Y")
        .given("Y", "Z")
        .unifies([], [("X", "Z")]);
    //Through chain on lhs
    query_case("X", "Y")
        .given("X", "Z")
        .unifies([], [("Z", "Y")]);
    //Through chain on lhs & rhs
    query_case("X", "Y")
        .given("X", "Z")
        .given("Y", "W")
        .unifies([], [("Z", "W")]);
}

#[test]
fn arg_to_var() {
    //Bind arg to ref
    case("A", "X").unifies(["X"], []);
    //Bind arg to ref through chain
    case("A", "X").given("X", "Y").unifies(["Y"], []);
}

#[test]
fn unify_var_through_arg() {
    // Unify through arg
    case("(A,A)", "(X,Y)").unifies(["Y"], [("X", "Y")]);
    //unify through arg + chain
    case("(A,A)", "(X,Y)")
        .given("Y", "Z")
        .unifies(["Z"], [("X", "Z")]);
    //(A,A,B) / (X,Y,X)
    // A -> X
    // A -> X -> Y
    // B -> X -> Y
    case("(A,A,B)", "(X,Y,X)").unifies(["Y", "Y"], [("X", "Y")]);
}

//-----------------------------------------------------------
//--- Ref & Args (binding to compound terms) --------------------
//-----------------------------------------------------------

#[test]
fn var_to_con_func() {
    query_case("X", "p(a)").unifies([], [("X", "p(a)")]);
    // switch lhs rhs
    query_case("p(a)", "X").unifies([], [("X", "p(a)")]);
}

#[test]
fn var_to_con_lis() {
    query_case("X", "[p,a]").unifies([], [("X", "[p,a]")]);
}

#[test]
fn var_to_con_tup_through_var_jump() {
    query_case("X", "Y")
        .given("X", "Z")
        .given("Z", "(p,a)")
        .unifies([], [("Y", "(p,a)")]);
    // Switch lhs rhs
    query_case("X", "Y")
        .given("Y", "Z")
        .given("Z", "(p,a)")
        .unifies([], [("X", "(p,a)")]);
}

#[test]
fn var_to_con_tup_through_arg() {
    case("(A,A)", "((p,a),X)").unifies(["(p,a)"], [("X", "(p,a)")]);
}

#[test]
fn bind_arg_to_con_func() {
    case("f(A)", "f(p(a))").unifies(["p(a)"], []);
    // Switch lhs rhs
    case("f(A)", "f(p(a))").swapped().unifies(["p(a)"], []);
}

#[test]
fn bind_arg_to_con_tup() {
    case("f(A)", "f((p,a))").unifies(["(p,a)"], []);
    // Switch lhs rhs
    case("f(A)", "f((p,a))").swapped().unifies(["(p,a)"], []);
}

//-----------------------------------------------------------
//---------- Occurs checks ----------------------------------
//-----------------------------------------------------------

#[test]
fn arg_occurs() {
    clause_case("A", "(A,B)").fails();
    clause_case("A", "(B,C)").unifies(["(B,C)", "_", "_"], []);
}

#[test]
fn var_occurs() {
    query_case("X", "(X,Y)").fails();
    query_case("X", "(Y,Z)").unifies([], [("X", "(Y,Z)")]);
}

#[test]
fn arg_occurs_in_bound_var() {
    case("(A,(A,B))", "(X,X)").fails();
    case("(A,(B,C))", "(X,X)").unifies(["(B,C)", "_", "_"], [("X", "(B,C)")]);
}

#[test]
fn var_occurs_in_bound_arg() {
    case("(A,A)", "(X,(X,Y))").fails();
    case("(A,A)", "(X,(Y,Z))").unifies(["(Y,Z)"], [("X", "(Y,Z)")]);
}

#[test]
fn occurs_two_args_bound_to_same_var() {
    case("(A,B,(A,B))", "(X,X,X)").fails();
    case("(A,B,(C,D))", "(X,X,X)").unifies(["(C,D)", "(C,D)", "_", "_"], [("X", "(C,D)")]);
}

#[test]
fn occurs_arg_bound_to_compound_then_var() {
    case("(A,A)", "(X,(X,Y))").fails();
    case("(A,A)", "(X,(Y,Z))").unifies(["(Y,Z)"], [("X", "(Y,Z)")]);
}

/// clause `(A,A,(A,B))`  vs  goal `(X,Y,Y)`
/// Unification order:
///   1. `A = X`                     (arg_reg[0] = X)
///   2. `A = Y`  ⟹ `X = Y`        (pushes binding X → Y)
///   3. `(A,B) = Y`                 (Y meets the tuple containing A)
///
/// At step 3 the tuple contains `A` (Arg 0). `A` is bound to `X`, and
/// `X` is bound to `Y` — so `A` transitively *is* `Y`, and binding
/// `Y → (A,B)` closes a cycle (`Y = (Y,B)`).
///
/// But `occurs` collects `bound_args` by comparing `arg(0)` (== X)
/// directly against `bound_addr` (== Y). It does not chase `X → Y` via
/// `bound()`, so `A` is NOT added to `bound_args`, the tuple walk finds an
/// `Arg` that isn't flagged, and the cycle slips through.
///
/// A correct occurs check should return `None`.
#[test]
fn arg_occurs_arg_var_chain() {
    case("(A,A,(A,B))", "(X,Y,Y)").fails();
}

#[test]
fn var_occurs_arg_var_chain() {
    case("(A,B,B)", "(X,X,(X,Y))").fails();
}

//-----------------------------------------------------------
//---------- needs_rebuild flag -----------------------------
//-----------------------------------------------------------
//
// `Substitution.needs_rebuild[i]` answers one question about
// `bound_vars[i]`: does the term it is now bound to contain `Arg` cells?
//
// `rebuild_bound_arg_terms` in `build.rs` is the only consumer. It walks
// the flagged bindings and rebuilds each one in query space, replacing
// every `Arg` with the ref or address held in the matching arg register.
// A binding whose target is already free of `Arg` cells is valid where it
// sits, so the flag must stay `false` for it — rebuilding would copy the
// term for nothing.
//
// Only `bind_var_to_compound` can produce `true`; it takes the value from
// `occurs`, which reports whether the sub-term walk saw any `Arg`. Every
// other arm of `unify` that pushes a bound var (`Ref`/`Ref`, and the two
// `Ref`/atomic catch-alls) passes `false` literally. `bind_arg` pushes no
// bound var at all, so it never contributes an entry.
//
// `needs_rebuild` is index-aligned with `bound_vars` — `build.rs` indexes
// it with `substitution.len()`, which derefs to `bound_vars` — so the two
// must always have the same length.

/// A ref bound to a ground compound term must NOT be flagged: there are no
/// `Arg` cells to substitute, so the term on the heap is already correct.
#[test]
fn needs_rebuild_false_for_ground_compound() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    //X = p(a,b)
    heap.cells = vec![(Var, 0), (Func, 3), (Con, p), (Con, a), (Con, b)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());

    //X = (a,b)
    heap.cells = vec![(Var, 0), (Tup, 2), (Con, a), (Con, b)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());

    //X = [a,b]
    heap.cells = vec![(Var, 0), LIS, (Con, a), LIS, (Con, b), EMPTY_LIS];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());

    //Nesting changes nothing while the term stays ground: X = p((a,b))
    heap.cells = vec![(Var, 0), (Func, 2), (Con, p), (Tup, 2), (Con, a), (Con, b)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());
}

/// A ref bound to a compound term containing clause variables must be flagged,
/// whichever side of `unify` the ref arrives on and whatever the compound term
/// tag is.
#[test]
fn needs_rebuild_true_for_compound_with_args() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    //p(A) = X  -- ref on the rhs
    heap.cells = vec![(Func, 2), (Con, p), (Arg, 0), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 3, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //X = p(A)  -- ref on the lhs, same outcome
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 3, 0, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //(a,A) = X
    heap.cells = vec![(Tup, 2), (Con, a), (Arg, 0), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 3, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //[a|A] = X
    heap.cells = vec![LIS, (Con, a), (Arg, 0), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 3, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //{a,A} = X  -- sets reach bind_var_to_compound too
    heap.cells = vec![(Set, 2), (Con, a), (Arg, 0), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 3, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //The arg can sit arbitrarily deep: p((a,A)) = X
    heap.cells = vec![(Func, 2), (Con, p), (Tup, 2), (Con, a), (Arg, 0), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 5, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(0).into());
}

/// The arms of `unify` that push a bound var without going through
/// `bind_var_to_compound` always record `false` — there is no compound term to
/// rebuild.
#[test]
fn needs_rebuild_false_for_var_and_atomic_bindings() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let mut heap = QueryHeap::new(&prog);

    //X = Y  -- (Ref, Ref)
    heap.cells = vec![(Var, 0), (Var, 1)];
    heap.var_regs = vec![VarReg::UNBOUND, VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], VarId(1).into());

    //X = a  -- (Ref, _)
    heap.cells = vec![(Var, 0), (Con, a)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());

    //a = X  -- (_, Ref)
    heap.cells = vec![(Con, a), (Var, 0)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(0).into());

    //X = 5  -- integers are atomic
    heap.cells = vec![(Var, 0), (Int, 5)];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());

    //X = []  -- ELis is not in the Lis|Func|Set|Tup arm, so this is the
    //atomic path rather than bind_var_to_compound. Either way there is
    //nothing to rebuild.
    heap.cells = vec![(Var, 0), EMPTY_LIS];
    heap.var_regs = vec![VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(1).into());
}

/// `occurs` scans with `next_cell`, which dereferences bound refs and
/// descends into their targets. So an `Arg` reachable only through an
/// already-bound ref still forces a rebuild.
///
/// Here `X` is bound to `q(A)` before the call, and the term being bound
/// to `Y` is `p(X)`. `p(X)` holds no `Arg` cell directly, but walking it
/// steps through `X` into `q(A)` and finds one.
#[test]
fn needs_rebuild_follows_bound_var_into_arg_term() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: p(X)
        (Func, 2),
        (Con, p),
        (Var, 0), // X -> Addr(3)
        // 3: q(A)
        (Func, 2),
        (Con, q),
        (Arg, 0),
        // 6: Y
        (Var, 1),
    ];
    heap.var_regs = vec![Addr(3).into(), VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 6, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[1]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[1], Addr(0).into());
    //X is untouched by this unification.
    assert_eq!(heap.var_regs[0], Addr(3).into());

    //Control: the same shape with the inner arg replaced by a constant
    //must not be flagged.
    heap.cells = vec![
        // 0: p(X)
        (Func, 2),
        (Con, p),
        (Var, 0), // X -> Addr(3)
        // 3: q(q)
        (Func, 2),
        (Con, q),
        (Con, q),
        // 6: Y
        (Var, 1),
    ];
    heap.var_regs = vec![Addr(3).into(), VarReg::UNBOUND];
    let sub = unify(&mut heap, 0, 6, 15).unwrap();
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[1], Addr(0).into());
}

/// The flag tracks the presence of `Arg` cells in the term, not whether
/// those args are still unresolved. `A` is already bound to `a` by the
/// time `p(A)` meets `X`, but `p(A)` on the heap still literally contains
/// `(Arg, 0)`, so it must be rebuilt before it can stand as `X`'s value.
#[test]
fn needs_rebuild_true_when_arg_already_bound() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: (A, p(A))
        (Tup, 2),
        (Arg, 0),
        (Func, 2),
        (Con, p),
        (Arg, 0),
        // 5: (a, X)
        (Tup, 2),
        (Con, a),
        (Var, 0),
    ];
    heap.var_regs = vec![VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 5, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(6)));
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(2).into());
}

/// `needs_rebuild` is positional: entry `i` describes `bound_vars[i]`.
/// Bind three vars in one call, one flagged and two not, and check the
/// flags line up rather than merely containing the right multiset.
#[test]
fn needs_rebuild_aligns_with_bound_vars() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let p = symbols.insert_const("p");
    let q = symbols.insert_const("q");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: (p(A), q(a), b)
        (Tup, 3),
        (Func, 2),
        (Con, p),
        (Arg, 0),
        (Func, 2),
        (Con, q),
        (Con, a),
        (Con, b),
        // 8: (X, Y, Z)
        (Tup, 3),
        (Var, 0),
        (Var, 1),
        (Var, 2),
    ];
    heap.var_regs = vec![VarReg::UNBOUND, VarReg::UNBOUND, VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 8, 15).unwrap();
    //X -> p(A) needs a rebuild, Y -> q(a) does not, Z -> b is atomic.
    assert_eq!(sub.bound_vars.as_slice(), &[0, 1, 2]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true, false, false]);
    assert_eq!(sub.needs_rebuild.len(), sub.bound_vars.len());
    assert_eq!(heap.var_regs[0], Addr(1).into());
    assert_eq!(heap.var_regs[1], Addr(4).into());
    assert_eq!(heap.var_regs[2], Addr(7).into());
}

/// No bound vars means no flags. In particular `bind_arg` never pushes an
/// entry, even when the arg is bound to a compound term that `build` will
/// later have to expand.
#[test]
fn needs_rebuild_empty_when_no_vars_bind() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    //Ground vs ground: nothing is recorded at all.
    heap.cells = vec![(Func, 2), (Con, p), (Con, a), (Func, 2), (Con, p), (Con, a)];
    let sub = unify(&mut heap, 0, 3, 15).unwrap();
    assert_eq!(sub, Substitution::default());
    assert!(sub.needs_rebuild.is_empty());

    //A = p(a): the arg register is set, but no *variable* was bound, so
    //bound_vars and needs_rebuild both stay empty.
    heap.cells = vec![(Arg, 0), (Func, 2), (Con, p), (Con, a)];
    let sub = unify(&mut heap, 0, 1, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(1)));
    assert!(sub.bound_vars.is_empty());
    assert!(sub.needs_rebuild.is_empty());
}

//-----------------------------------------------------------
//-- Complex Combinations and Edge Cases ---
//-----------------------------------------------------------
//
// Each case here is laid out the way resolution actually meets it: a
// clause head on the left, a goal on the right, with `Arg` cells only ever
// on the head side and `Ref` cells only ever on the goal side. The point
// is to mix container types (func / tup / list / set) with the two kinds
// of indirection (arg registers and bound refs) in a single call, since
// the earlier sections mostly exercise one of those at a time.

/// Head `p([a|A], f(A))` vs goal `p([a,b,c], X)`.
///
/// `A` is first bound by the list tail, then reappears inside a compound
/// that the goal variable `X` has to take as its value. Because the term
/// `X` binds to still contains `(Arg, 0)`, this is a rebuild case.
#[test]
fn head_list_tail_arg_reused_in_func() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p([a|A], f(A))
        (Func, 3),
        (Con, p),
        LIS,
        (Con, a),
        (Arg, 0),
        (Func, 2),
        (Con, f),
        (Arg, 0),
        // 8: goal p([a,b,c], X)
        (Func, 3),
        (Con, p),
        LIS,
        (Con, a),
        LIS,
        (Con, b),
        LIS,
        (Con, c),
        EMPTY_LIS,
        (Var, 0),
    ];
    heap.var_regs = vec![VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 8, 15).unwrap();
    //A is the tail [b,c], which starts at the second cons cell.
    assert_eq!(sub.arg(0), Some(Addr(12)));
    //X takes the head's f(A) as-is; build must expand the arg later.
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[true]);
    assert_eq!(heap.var_regs[0], Addr(5).into());
}

/// Head `p((A,b), [A,c])` vs goal `p((a,b), [X,c])`.
///
/// The same arg spans a tuple and a list. By the time the list element is
/// reached `A` already derefs to the constant `a` inside the *goal's*
/// tuple, so the goal variable `X` ends up pointing back into the goal
/// rather than into the head.
#[test]
fn head_arg_shared_between_tuple_and_list() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p((A,b), [A,c])
        (Func, 3),
        (Con, p),
        (Tup, 2),
        (Arg, 0),
        (Con, b),
        LIS,
        (Arg, 0),
        LIS,
        (Con, c),
        EMPTY_LIS,
        // 10: goal p((a,b), [X,c])
        (Func, 3),
        (Con, p),
        (Tup, 2),
        (Con, a),
        (Con, b),
        LIS,
        (Var, 0),
        LIS,
        (Con, c),
        EMPTY_LIS,
    ];
    heap.var_regs = vec![VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 10, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(13)));
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    //X is bound to a plain constant, so nothing needs rebuilding.
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(13).into());

    //Same head against p((a,b), [d,c]) must fail: A is already a.
    let d = symbols.insert_const("d");
    heap.cells[16] = (Con, d);
    heap.var_regs = vec![VarReg::UNBOUND];
    assert!(unify(&mut heap, 0, 10, 31).is_none());
}

/// Head `p(f([a|A]), A)` vs goal `p(Y, [b])` where `Y` is already bound to
/// `f([a,b])`.
///
/// Both indirections fire in one call: the goal side jumps through a bound
/// ref into a compound, and the head side later jumps through the arg
/// register into the list tail it picked up inside that compound. No new
/// variable is bound, so the substitution holds only the arg.
#[test]
fn head_arg_jump_meets_goal_var_jump() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(f([a|A]), A)
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        LIS,
        (Con, a),
        (Arg, 0),
        (Arg, 0),
        // 8: goal p(Y, [b])
        (Func, 3),
        (Con, p),
        (Var, 0),
        LIS,
        (Con, b),
        EMPTY_LIS,
        // 14: Y -> f([a,b])
        (Func, 2),
        (Con, f),
        LIS,
        (Con, a),
        LIS,
        (Con, b),
        EMPTY_LIS,
    ];
    heap.var_regs = vec![Addr(14).into()];

    let sub = unify(&mut heap, 0, 8, 15).unwrap();
    //A is the [b] tail living inside Y's term.
    assert_eq!(sub.arg(0), Some(Addr(18)));
    assert!(sub.bound_vars.is_empty());
    assert!(sub.needs_rebuild.is_empty());
    //Y is untouched.
    assert_eq!(heap.var_regs[0], Addr(14).into());

    //If the goal's second argument disagrees with the tail found inside Y
    //the whole thing must fail: p(Y, [c]).
    let c = symbols.insert_const("c");
    heap.cells[12] = (Con, c);
    heap.var_regs = vec![Addr(14).into()];
    assert!(unify(&mut heap, 0, 8, 31).is_none());
}

/// Head `p(f(a), [f(a)])` vs goal `p(X, [X])`.
///
/// The goal variable is bound by the first argument and then has to be
/// dereferenced through a list to check the second, so the same compound term
/// is compared once by binding and once by walking.
#[test]
fn goal_var_bound_then_rechecked_through_list() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(f(a), [f(a)])
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        (Con, a),
        LIS,
        (Func, 2),
        (Con, f),
        (Con, a),
        EMPTY_LIS,
        // 10: goal p(X, [X])
        (Func, 3),
        (Con, p),
        (Var, 0),
        LIS,
        (Var, 0),
        EMPTY_LIS,
    ];
    heap.var_regs = vec![VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 10, 15).unwrap();
    assert_eq!(sub.bound_vars.as_slice(), &[0]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[false]);
    assert_eq!(heap.var_regs[0], Addr(2).into());

    //Head p(f(a), [f(b)]) against the same goal must fail: X cannot be
    //both f(a) and f(b). (Rollback of the binding made on the way in is
    //covered separately by `failed_unify_must_undo_bindings`.)
    heap.cells[8] = (Con, b);
    heap.var_regs = vec![VarReg::UNBOUND];
    assert!(unify(&mut heap, 0, 10, 31).is_none());
}

/// Head `p([f(A)|B])` vs goal `p([f(a), g(b)])`.
///
/// A compound nested inside a partial list: one arg is filled from inside
/// the list's head, the other swallows the remaining tail.
#[test]
fn head_func_inside_partial_list() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let f = symbols.insert_const("f");
    let g = symbols.insert_const("g");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p([f(A)|B])
        (Func, 2),
        (Con, p),
        LIS,
        (Func, 2),
        (Con, f),
        (Arg, 0),
        (Arg, 1),
        // 7: goal p([f(a), g(b)])
        (Func, 2),
        (Con, p),
        LIS,
        (Func, 2),
        (Con, f),
        (Con, a),
        LIS,
        (Func, 2),
        (Con, g),
        (Con, b),
        EMPTY_LIS,
    ];

    let sub = unify(&mut heap, 0, 7, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(12)));
    //B is the whole [g(b)] tail.
    assert_eq!(sub.arg(1), Some(Addr(13)));
    assert!(sub.bound_vars.is_empty());

    //A functor mismatch inside the list head must still fail.
    heap.cells[11] = (Con, g);
    assert!(unify(&mut heap, 0, 7, 31).is_none());
}

/// Head `p([{a,b}|A])` vs goal `p([{b,a}, c])`.
///
/// Set unification is equality-only and order-insensitive, and it has to
/// leave both walks positioned correctly so the list tail still lines up
/// afterwards.
#[test]
fn head_set_inside_list_with_tail_arg() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p([{a,b}|A])
        (Func, 2),
        (Con, p),
        LIS,
        (Set, 2),
        (Con, a),
        (Con, b),
        (Arg, 0),
        // 7: goal p([{b,a}, c])
        (Func, 2),
        (Con, p),
        LIS,
        (Set, 2),
        (Con, b),
        (Con, a),
        LIS,
        (Con, c),
        EMPTY_LIS,
    ];

    let sub = unify(&mut heap, 0, 7, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(13)));
    assert!(sub.bound_vars.is_empty());

    //{a,b} vs {b,c} is not the same set, so the whole head fails.
    heap.cells[12] = (Con, c);
    assert!(unify(&mut heap, 0, 7, 31).is_none());
}

/// Head `p(A, A, f(A))` vs goal `p(X, [a], Y)`.
///
/// The arg is threaded through every kind of target in one call:
///   1. `A = X`      — arg register holds `Var(0)`.
///   2. `A = [a]`    — `A` derefs to `X`, so `X` binds to the list and
///      `update_arg_regs` rewrites the arg to that address.
///   3. `f(A) = Y`   — `Y` binds to a term that still contains `(Arg, 0)`.
///
/// Note the two bindings get different rebuild flags, in order.
#[test]
fn head_arg_through_var_then_into_func() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(A, A, f(A))
        (Func, 4),
        (Con, p),
        (Arg, 0),
        (Arg, 0),
        (Func, 2),
        (Con, f),
        (Arg, 0),
        // 7: goal p(X, [a], Y)
        (Func, 4),
        (Con, p),
        (Var, 0),
        LIS,
        (Con, a),
        EMPTY_LIS,
        (Var, 1),
    ];
    heap.var_regs = vec![VarReg::UNBOUND, VarReg::UNBOUND];

    let sub = unify(&mut heap, 0, 7, 15).unwrap();
    //The arg no longer holds Var(0): binding X rewrote it to the list.
    assert_eq!(sub.arg(0), Some(Addr(10)));
    assert_eq!(sub.bound_vars.as_slice(), &[0, 1]);
    assert_eq!(sub.needs_rebuild.as_slice(), &[false, true]);
    assert_eq!(heap.var_regs[0], Addr(10).into());
    assert_eq!(heap.var_regs[1], Addr(4).into());
}

/// Head `p(f([{a,b}, (c,A)]))` vs goal `p(f([{b,a}, (c,d)]))`.
///
/// Func wrapping a list holding a set and a tuple, with the arg at the
/// bottom — mostly a check that the nesting arithmetic survives four
/// container types stacked on top of each other.
#[test]
fn head_deeply_mixed_nesting() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let d = symbols.insert_const("d");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(f([{a,b}, (c,A)]))
        (Func, 2),
        (Con, p),
        (Func, 2),
        (Con, f),
        LIS,
        (Set, 2),
        (Con, a),
        (Con, b),
        LIS,
        (Tup, 2),
        (Con, c),
        (Arg, 0),
        EMPTY_LIS,
        // 13: goal p(f([{b,a}, (c,d)]))
        (Func, 2),
        (Con, p),
        (Func, 2),
        (Con, f),
        LIS,
        (Set, 2),
        (Con, b),
        (Con, a),
        LIS,
        (Tup, 2),
        (Con, c),
        (Con, d),
        EMPTY_LIS,
    ];

    let sub = unify(&mut heap, 0, 13, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(24)));
    assert!(sub.bound_vars.is_empty());

    //Break the innermost tuple and the whole nest must fail.
    heap.cells[23] = (Con, d);
    assert!(unify(&mut heap, 0, 13, 31).is_none());
}

/// Head `p(f(A), [A])` vs goal `p(f([b]), [[b]])`.
///
/// The arg's value is itself a list buried in a compound, and its second
/// occurrence has to be re-matched against a list nested one level deeper
/// on the goal side.
#[test]
fn head_arg_bound_to_list_inside_func() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(f(A), [A])
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        (Arg, 0),
        LIS,
        (Arg, 0),
        EMPTY_LIS,
        // 8: goal p(f([b]), [[b]])
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        LIS,
        (Con, b),
        EMPTY_LIS,
        LIS,
        LIS,
        (Con, b),
        EMPTY_LIS,
        EMPTY_LIS,
    ];

    let sub = unify(&mut heap, 0, 8, 15).unwrap();
    assert_eq!(sub.arg(0), Some(Addr(12)));
    assert!(sub.bound_vars.is_empty());

    //p(f([b]), [[c]]) must fail — the two occurrences of A disagree.
    heap.cells[17] = (Con, c);
    assert!(unify(&mut heap, 0, 8, 31).is_none());
}

/// Sanity control for the two tag tests below: a plain arity mismatch is
/// rejected, because the catch-all arm compares `2` against `3` and they
/// genuinely differ.
#[test]
fn mismatched_arity_must_not_unify() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(a)
        (Func, 2),
        (Con, p),
        (Con, a),
        // 3: goal p(a,a)
        (Func, 3),
        (Con, p),
        (Con, a),
        (Con, a),
    ];
    assert!(unify(&mut heap, 0, 3, 31).is_none());
}

/// Head `p(a)` vs goal `(p,a)`: a compound is not a tuple.
///
/// Regression: `(Func, 2)` and `(Tup, 2)` carry the same value, and the
/// contents line up cell for cell, so comparing values without tags once
/// unified them. Same root cause as the `Lis`/`ELis` case in
/// `bind_ref_tail_to_empty_list`.
#[test]
fn func_and_tup_must_not_unify() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(a)
        (Func, 2),
        (Con, p),
        (Con, a),
        // 3: goal (p,a)
        (Tup, 2),
        (Con, p),
        (Con, a),
    ];
    assert!(unify(&mut heap, 0, 3, 31).is_none());
}

/// Head `p(0)` vs goal `p([])`: the integer zero is not the empty list.
///
/// Regression: `(Int, 0)` and `(ELis, 0)` both carry the value 0, so
/// comparing values without tags once unified them. Same root cause as
/// `func_and_tup_must_not_unify`.
#[test]
fn int_zero_and_empty_list_must_not_unify() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    heap.cells = vec![
        // 0: head p(0)
        (Func, 2),
        (Con, p),
        (Int, 0),
        // 3: goal p([])
        (Func, 2),
        (Con, p),
        EMPTY_LIS,
    ];
    assert!(unify(&mut heap, 0, 3, 31).is_none());
}

/// A failed `unify` must leave the heap exactly as it found it.
///
/// Callers rely on this: `try_clause` in `step.rs` moves straight on to
/// the next clause when `unify` gives `None`, without unwinding anything,
/// so any binding made before the mismatch has to be undone inside
/// `unify`.
///
/// Regression: some failure exits once returned without unbinding. Both
/// cases below bind `X` on the first argument and only then hit a mismatch
/// on the second, one through a constant and one through a set.
#[test]
fn failed_unify_must_undo_bindings() {
    let prog = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let a = symbols.insert_const("a");
    let b = symbols.insert_const("b");
    let c = symbols.insert_const("c");
    let f = symbols.insert_const("f");
    let p = symbols.insert_const("p");
    let mut heap = QueryHeap::new(&prog);

    //Head p(f(a), b) vs goal p(X, c) -- exits via the catch-all arm.
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        (Con, a),
        (Con, b),
        // 6: goal
        (Func, 3),
        (Con, p),
        (Var, 0),
        (Con, c),
    ];
    heap.var_regs = vec![VarReg::UNBOUND];
    assert!(unify(&mut heap, 0, 6, 31).is_none());
    let after_con_mismatch = heap.var_regs[0];

    //Head p(f(a), {a,b}) vs goal p(X, {a,c}) -- exits via (Set, Set).
    heap.cells = vec![
        (Func, 3),
        (Con, p),
        (Func, 2),
        (Con, f),
        (Con, a),
        (Set, 2),
        (Con, a),
        (Con, b),
        // 8: goal
        (Func, 3),
        (Con, p),
        (Var, 0),
        (Set, 2),
        (Con, a),
        (Con, c),
    ];
    heap.var_regs = vec![VarReg::UNBOUND];
    assert!(unify(&mut heap, 0, 8, 31).is_none());
    let after_set_mismatch = heap.var_regs[0];

    //Reported together so one failure doesn't hide the other.
    assert_eq!(
        (after_con_mismatch, after_set_mismatch),
        (VarReg::UNBOUND, VarReg::UNBOUND),
        "failed unification left X bound"
    );
}

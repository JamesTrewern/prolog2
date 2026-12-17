use crate::app::SymbolDB;
use crate::{
    heap::{ProgramHeap, Tag},
    parser::execute_tree::{execute_tree, Namespaces},
    program::{PredicateRef, PredicateTable},
};

use super::super::{build_tree::TokenStream, tokeniser::tokenise};

#[test]
fn facts() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let facts = TokenStream::new(tokenise("p(a,b).q(c).").unwrap())
        .parse_all()
        .unwrap();

    let [p, q, a, b, c] = ["p", "q", "a", "b", "c"].map(|s| symbols.set_const(s));

    execute_tree(
        facts,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((p, 2)).unwrap() {
        let fact = &clauses[0];
        assert_eq!(
            &heap[fact[0]..fact[0] + 4],
            &[(Tag::Comp, 3), (Tag::Con, p), (Tag::Con, a), (Tag::Con, b),]
        );
    } else {
        panic!()
    }

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((q, 1)).unwrap() {
        let fact = &clauses[0];
        assert_eq!(
            &heap[fact[0]..fact[0] + 3],
            &[(Tag::Comp, 2), (Tag::Con, q), (Tag::Con, c),]
        );
    } else {
        panic!()
    }
}

#[test]
fn rules() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let facts =
        TokenStream::new(tokenise("p(X,Y):-q(X,a),q(Y,b). q(X):-r(X). q(X):-p(X).").unwrap())
            .parse_all()
            .unwrap();

    let [p, q, r, a, b] = ["p", "q", "r", "a", "b"].map(|s| symbols.set_const(s));

    execute_tree(
        facts,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((p, 2)).unwrap() {
        let rule = &clauses[0];
        assert_eq!(
            &heap[rule[0]..rule[0] + 4],
            &[(Tag::Comp, 3), (Tag::Con, p), (Tag::Arg, 0), (Tag::Arg, 1),]
        );
        assert_eq!(
            &heap[rule[1]..rule[1] + 4],
            &[(Tag::Comp, 3), (Tag::Con, q), (Tag::Arg, 0), (Tag::Con, a),]
        );
        assert_eq!(
            &heap[rule[2]..rule[2] + 4],
            &[(Tag::Comp, 3), (Tag::Con, q), (Tag::Arg, 1), (Tag::Con, b),]
        );
    } else {
        panic!()
    }

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((q, 1)).unwrap() {
        let rule = &clauses[0];
        assert_eq!(
            &heap[rule[0]..rule[0] + 3],
            &[(Tag::Comp, 2), (Tag::Con, q), (Tag::Arg, 0),]
        );
        assert_eq!(
            &heap[rule[1]..rule[1] + 3],
            &[(Tag::Comp, 2), (Tag::Con, r), (Tag::Arg, 0),]
        );

        let rule = &clauses[1];
        assert_eq!(
            &heap[rule[0]..rule[0] + 3],
            &[(Tag::Comp, 2), (Tag::Con, q), (Tag::Arg, 0),]
        );
        assert_eq!(
            &heap[rule[1]..rule[1] + 3],
            &[(Tag::Comp, 2), (Tag::Con, p), (Tag::Arg, 0),]
        );
    } else {
        panic!()
    }
}

#[test]
fn meta_rule_simple() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let clause = TokenStream::new(tokenise("P(X,Y):-Q(X),R(Y),{P,Q,R}.").unwrap())
        .parse_all()
        .unwrap();
    execute_tree(
        clause,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((0, 2)).unwrap() {
        let meta_rule = &clauses[0];
        assert_eq!(
            &heap[meta_rule[0]..meta_rule[0] + 4],
            &[(Tag::Comp, 3), (Tag::Arg, 2), (Tag::Arg, 0), (Tag::Arg, 1),]
        );
        assert_eq!(
            &heap[meta_rule[1]..meta_rule[1] + 3],
            &[(Tag::Comp, 2), (Tag::Arg, 3), (Tag::Arg, 0)]
        );
        assert_eq!(
            &heap[meta_rule[2]..meta_rule[2] + 3],
            &[(Tag::Comp, 2), (Tag::Arg, 4), (Tag::Arg, 1),]
        );
        assert!(meta_rule.meta_var(2).unwrap());
        assert!(meta_rule.meta_var(3).unwrap());
        assert!(meta_rule.meta_var(4).unwrap());
        assert!(meta_rule.constrained_var(2));
        assert!(meta_rule.constrained_var(3));
        assert!(meta_rule.constrained_var(4));
    } else {
        panic!()
    }
}

#[test]
fn meta_rule_complex() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let clause = TokenStream::new(tokenise("p(X,Y):-Q(X,a),R(Y,b),{Q,R}.").unwrap())
        .parse_all()
        .unwrap();
    let [p, _q, _r, a, b] = ["p", "q", "r", "a", "b"].map(|s| symbols.set_const(s));

    execute_tree(
        clause,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((p, 2)).unwrap() {
        let meta_rule = &clauses[0];
        assert_eq!(
            &heap[meta_rule[0]..meta_rule[0] + 4],
            &[(Tag::Comp, 3), (Tag::Con, p), (Tag::Arg, 0), (Tag::Arg, 1),]
        );
        assert_eq!(
            &heap[meta_rule[1]..meta_rule[1] + 4],
            &[(Tag::Comp, 3), (Tag::Arg, 2), (Tag::Arg, 0), (Tag::Con, a),]
        );
        assert_eq!(
            &heap[meta_rule[2]..meta_rule[2] + 4],
            &[(Tag::Comp, 3), (Tag::Arg, 3), (Tag::Arg, 1), (Tag::Con, b),]
        );
        assert!(meta_rule.meta_var(2).unwrap());
        assert!(meta_rule.meta_var(3).unwrap());
        // With {Q,R} only, constrained_vars defaults to same as meta_vars
        assert!(meta_rule.constrained_var(2));
        assert!(meta_rule.constrained_var(3));
        assert!(!meta_rule.constrained_var(0));
        assert!(!meta_rule.constrained_var(1));
    } else {
        panic!()
    }
}

#[test]
fn meta_rules_with_unconstrained_list() {
    // edge(El,Q1,Q2):-q(Q1),q(Q2),{El},[Q1,Q2].
    // El=Arg0, Q1=Arg1, Q2=Arg2
    // meta_vars = {El, Q1, Q2} = {0, 1, 2}
    // constrained_vars = {El} = {0}
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let facts = TokenStream::new(tokenise("edge(El,Q1,Q2):-q(Q1),q(Q2),{El},[Q1,Q2].").unwrap())
        .parse_all()
        .unwrap();

    let edge = symbols.set_const("edge");
    let _q = symbols.set_const("q");

    execute_tree(
        facts,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((edge, 3)).unwrap() {
        let meta_rule = &clauses[0];
        // All three are meta_vars
        assert!(meta_rule.meta_var(0).unwrap()); // El
        assert!(meta_rule.meta_var(1).unwrap()); // Q1
        assert!(meta_rule.meta_var(2).unwrap()); // Q2
                                                 // Only El is constrained
        assert!(meta_rule.constrained_var(0)); // El
        assert!(!meta_rule.constrained_var(1)); // Q1 — not constrained
        assert!(!meta_rule.constrained_var(2)); // Q2 — not constrained
    } else {
        panic!("Expected clauses for edge/3")
    }
}

#[test]
fn meta_rules_list_only() {
    // edge(El,Q1,Q2):-q(Q1),q(Q2),[El,Q1,Q2].
    // El=Arg0, Q1=Arg1, Q2=Arg2
    // meta_vars = {El, Q1, Q2} = {0, 1, 2}
    // constrained_vars = {} (empty)
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let facts = TokenStream::new(tokenise("edge(El,Q1,Q2):-q(Q1),q(Q2),[El,Q1,Q2].").unwrap())
        .parse_all()
        .unwrap();

    let edge = symbols.set_const("edge");
    let _q = symbols.set_const("q");

    execute_tree(
        facts,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    if let PredicateRef::Clauses(clauses) = pred_table.get_predicate((edge, 3)).unwrap() {
        let meta_rule = &clauses[0];
        // All three are meta_vars
        assert!(meta_rule.meta_var(0).unwrap()); // El
        assert!(meta_rule.meta_var(1).unwrap()); // Q1
        assert!(meta_rule.meta_var(2).unwrap()); // Q2
                                                 // None are constrained
        assert!(!meta_rule.constrained_var(0));
        assert!(!meta_rule.constrained_var(1));
        assert!(!meta_rule.constrained_var(2));
    } else {
        panic!("Expected clauses for edge/3")
    }
}

#[test]
fn meta_facts() {
    let mut heap = ProgramHeap::new();
    let symbols = &SymbolDB::new();
    let mut pred_table = PredicateTable::new();
    let facts = TokenStream::new(tokenise("Map([],[],X),{Map}.").unwrap())
        .parse_all()
        .unwrap();

    execute_tree(
        facts,
        &mut heap,
        &mut pred_table,
        &Namespaces::new(),
        symbols,
    )
    .unwrap();

    // Map is a variable, so we need to check via arity 3
    // The predicate symbol will be Arg 0 (the Map variable)
    // We need to find the clause differently since the predicate symbol is a variable

    // For a meta-fact with variable predicate, it gets indexed differently
    // Let's check the heap directly
    assert!(!heap.is_empty());

    // The head should be: (Func, 4), (Arg, 0), (ELis), (ELis), (Arg, 1)
    // where Arg 0 is the Map variable and Arg 1 is X
    assert_eq!(heap[0], (Tag::Comp, 4));
    assert_eq!(heap[1], (Tag::Arg, 1)); // Map variable
    assert_eq!(heap[2].0, Tag::ELis); // Empty list
    assert_eq!(heap[3].0, Tag::ELis); // Empty list
    assert_eq!(heap[4], (Tag::Arg, 0)); // X variable
}

mod malformed_meta_rule_tests {
    use super::super::{
        extract_meta_rule_vars, extract_var_names_from_list, extract_var_names_from_set,
    };
    use crate::{
        app::App,
        parser::term::{
            Str::*,
            Term::{self, *},
        },
        Error, ParserError,
    };

    fn var(name: &str) -> Term {
        Variable(name.to_string())
    }

    fn malformed_detail(error: &ParserError) -> &str {
        // `load_code` wraps parse errors with their source line.
        let error = match error {
            ParserError::AtLine { cause, .. } => &**cause,
            other => other,
        };
        match error {
            ParserError::MalformedMetaRule { detail } => detail,
            other => panic!("expected MalformedMetaRule, got {other:?}"),
        }
    }

    /// Source-level malformed declarations are rejected during parsing, before
    /// the AST reaches `execute_tree`. These cases are what a user actually
    /// types, so they are worth pinning even though the error is raised
    /// upstream of the code below.
    #[test]
    fn malformed_declarations_are_rejected_when_loading() {
        for (code, fragment) in [
            ("P(X):-Q(X),{P,bar}.", "existentially quantified variables"),
            ("P(X):-Q(X),{P},[bar].", "only contain variables"),
        ] {
            let Err(Error::Parser(error)) = App::default().load_code(code) else {
                panic!("`{code}` should not have loaded");
            };
            let detail = malformed_detail(&error);
            assert!(
                detail.contains(fragment),
                "detail for `{code}` was {detail:?}, expected it to mention {fragment:?}"
            );
        }
    }

    /// A trailing term that is not a set or list simply makes an ordinary
    /// rule, so these are not errors at all -- which is why the equivalent
    /// cases below have to be driven through the extraction helpers directly.
    #[test]
    fn a_non_declaration_trailing_term_is_an_ordinary_rule() {
        for code in ["P(X):-Q(X),foo.", "P(X):-Q(X),{P},[Q|R]."] {
            App::default()
                .load_code(code)
                .unwrap_or_else(|e| panic!("`{code}` should load as a plain rule, got {e:?}"));
        }
    }

    /// `execute_tree` is public, so these paths are reachable by a caller that
    /// builds its own AST. They used to `panic!`.
    #[test]
    fn declaration_must_be_a_set_or_list() {
        let mut terms = vec![var("P"), Constant("foo".to_string())];
        let error = extract_meta_rule_vars(&mut terms).expect_err("foo is not a declaration");
        assert!(malformed_detail(&error).contains("set or list"));
    }

    #[test]
    fn declaration_must_be_present() {
        let error = extract_meta_rule_vars(&mut Vec::new()).expect_err("no declaration at all");
        assert!(malformed_detail(&error).contains("must declare"));
    }

    #[test]
    fn set_may_only_contain_variables() {
        let set = Str(Set, vec![var("P"), Constant("bar".to_string())]);
        let error = extract_var_names_from_set(set).expect_err("bar is not a variable");
        assert!(malformed_detail(&error).contains("only contain variables"));
    }

    #[test]
    fn list_may_not_have_a_tail() {
        let list = List(vec![var("Q")], Box::new(var("R")));
        let error = extract_var_names_from_list(list).expect_err("R is a tail");
        assert!(malformed_detail(&error).contains("may not have a tail"));
    }

    #[test]
    fn declared_meta_var_must_appear_in_the_rule() {
        let Err(Error::Parser(error)) = App::default().load_code("p(X):-q(X),{Z}.") else {
            panic!("a meta rule declaring an unused variable should not load");
        };
        assert!(malformed_detail(&error).contains("does not appear"));
    }

    /// The well-formed shapes must still load, so the checks above are not
    /// simply rejecting everything.
    #[test]
    fn well_formed_meta_rules_still_load() {
        for code in [
            "P(X):-Q(X),{P,Q}.",
            "P(X):-Q(X),R(X),{P,Q,R}.",
            "P(X):-Q(X),{P},[Q].",
            "P(X):-Q(X),[P,Q].",
        ] {
            App::default()
                .load_code(code)
                .unwrap_or_else(|e| panic!("`{code}` should load, got {e:?}"));
        }
    }
}

mod namespace_tests {
    use crate::{app::App, Error, ParserError};

    fn comparators() -> App {
        App::default().namespace("cmp", ["lt", "gt", "le"]).unwrap()
    }

    /// The clauses of `p/1` as queries can see them: one per variant.
    fn count(app: App, code: &str, symbol: &str, arity: usize) -> usize {
        let app = app.load_code(code).unwrap();
        let symbol = app.symbols.set_const(symbol);
        app.predicate_table
            .get_predicate_clauses((symbol, arity))
            .map_or(0, |clauses| clauses.len())
    }

    #[test]
    fn one_variant_per_member() {
        assert_eq!(count(comparators(), "p(X):-Q(X,A),{Q:cmp,A}.", "p", 1), 3);
    }

    /// Variables whose literals cannot be swapped: every assignment is a
    /// different clause.
    #[test]
    fn constrained_variables_take_different_members() {
        let code = "p(X,Y):-Q(X,Z),R(Z,Y),{Q:cmp,R:cmp}.";
        assert_eq!(count(comparators(), code, "p", 2), 6);
    }

    #[test]
    fn unconstrained_variables_may_take_the_same_member() {
        let code = "p(X,Y):-Q(X,Z),R(Z,Y),[Q:cmp,R:cmp].";
        assert_eq!(count(comparators(), code, "p", 2), 9);
    }

    /// The clauses of `symbol/arity`, each with its symmetries.
    fn variants(code: &str, symbol: &str, arity: usize) -> Vec<Vec<Vec<u8>>> {
        let app = comparators().load_code(code).unwrap();
        let symbol = app.symbols.set_const(symbol);
        app.predicate_table
            .get_predicate_clauses((symbol, arity))
            .unwrap_or_default()
            .iter()
            .map(|clause| clause.symmetries().map(<[u8]>::to_vec).collect())
            .collect()
    }

    /// `Q` and `R` swap, taking `A` and `B` with them, so `lt,gt` and
    /// `gt,lt` are one clause: 3 pairs rather than 6.
    #[test]
    fn a_reordered_assignment_is_compiled_once() {
        let code = "p(X):-Q(X,A),R(X,B),{Q:cmp,R:cmp,A,B}.";
        let variants = variants(code, "p", 1);
        assert_eq!(variants.len(), 3);
        // The members differ, so no variant has a symmetry left.
        assert!(variants.iter().all(|symmetries| symmetries.is_empty()));
    }

    /// Unconstrained, the 3 pairs are joined by the 3 assignments of one
    /// member to both. Those keep the symmetry between `A` and `B`.
    #[test]
    fn a_variant_with_a_member_twice_is_still_symmetric() {
        let code = "p(X):-Q(X,A),R(X,B),{A,B},[Q:cmp,R:cmp].";
        let variants = variants(code, "p", 1);
        assert_eq!(variants.len(), 6);
        // Slots of a variant: A, B.
        let symmetric = variants.iter().filter(|s| **s == [[1, 0]]).count();
        assert_eq!(symmetric, 3);
    }

    #[test]
    fn three_variables_alike_give_one_variant_per_set_of_members() {
        let code = "p(X):-Q(X),R(X),S(X),{Q:cmp,R:cmp,S:cmp}.";
        assert_eq!(variants(code, "p", 1).len(), 1);
        let code = "p(X):-Q(X),R(X),S(X),[Q:cmp,R:cmp,S:cmp].";
        // Multisets of 3 from 3 members.
        assert_eq!(variants(code, "p", 1).len(), 10);
    }

    /// A namespaced variable never swaps with one outside the namespace, so
    /// nothing is dropped. (`R` may still take a member of `cmp` during a
    /// proof; that reordering is not caught here.)
    #[test]
    fn a_namespaced_and_a_free_variable_do_not_swap() {
        let code = "p(X):-Q(X),R(X),{Q:cmp,R}.";
        let variants = variants(code, "p", 1);
        assert_eq!(variants.len(), 3);
        assert!(variants.iter().all(|symmetries| symmetries.is_empty()));
    }

    /// The namespaced pair and the free pair swap separately. Expansion
    /// uses the first, and each variant keeps the second.
    #[test]
    fn a_symmetry_between_free_variables_survives_expansion() {
        let code = "p(X):-C(X),D(X),Q(X),R(X),{C:cmp,D:cmp,Q,R}.";
        let variants = variants(code, "p", 1);
        assert_eq!(variants.len(), 3);
        // Slots of a variant: Q, R.
        assert!(variants.iter().all(|symmetries| *symmetries == [[1, 0]]));
    }

    /// `C` and `D` swap only if the free `S` and `T` swap with them.
    #[test]
    fn a_swap_may_carry_free_variables_with_it() {
        let code = "p(X):-C(X,A),D(X,B),S(A),T(B),{C:cmp,D:cmp,S,T}.";
        assert_eq!(variants(code, "p", 1).len(), 3);
        // With `t` a constant they cannot, so no assignment is dropped.
        let code = "p(X):-C(X,A),D(X,B),S(A),t(B),{C:cmp,D:cmp,S}.";
        assert_eq!(variants(code, "p", 1).len(), 6);
    }

    /// Swapping a constrained variable with an unconstrained one would give
    /// variants constrained differently, so both orders are kept.
    #[test]
    fn a_swap_across_the_constrained_set_is_not_used() {
        let code = "p(X):-Q(X),R(X),{Q:cmp},[R:cmp].";
        assert_eq!(variants(code, "p", 1).len(), 9);
    }

    /// Two namespaces with the same members are still different kinds.
    #[test]
    fn variables_of_different_namespaces_do_not_swap() {
        let app = comparators()
            .namespace("other", ["lt", "gt", "le"])
            .unwrap();
        let app = app.load_code("p(X):-Q(X),R(X),{Q:cmp,R:other}.").unwrap();
        let symbol = app.symbols.set_const("p");
        let clauses = app.predicate_table.get_predicate_clauses((symbol, 1));
        assert_eq!(clauses.unwrap().len(), 6);
    }

    #[test]
    fn a_variant_behaves_as_the_clause_written_out() {
        let app = App::default()
            .namespace("cmp", ["lt", "gt"])
            .unwrap()
            .load_code("lt(1,2). gt(2,1). p(X,Y):-Q(X,Y),{Q:cmp}.")
            .unwrap();
        for (query, expected) in [("p(1,2).", true), ("p(2,1).", true), ("p(1,1).", false)] {
            let mut session = app.query_session(query).unwrap();
            assert_eq!(session.next().is_some(), expected, "{query}");
        }
    }

    #[test]
    fn an_unknown_namespace_is_an_error() {
        let result = comparators().load_code("p(X):-Q(X),{Q:other}.");
        assert!(matches!(result, Err(Error::NameSpace(_))));
    }

    #[test]
    fn a_namespace_cannot_be_given_twice() {
        let result = comparators().namespace("cmp", ["eq"]);
        assert!(matches!(result, Err(Error::NameSpace(_))));
    }

    #[test]
    fn misuse_is_an_error() {
        for (code, fragment) in [
            (
                "p(X):-q(X,Q),Q(X),{Q:cmp}.",
                "only be used as a predicate symbol",
            ),
            ("p(X):-Q(X),{Q:cmp,Q:cmp}.", "more than one namespace"),
        ] {
            let Err(Error::Parser(error)) = comparators().load_code(code) else {
                panic!("`{code}` should not have loaded");
            };
            let error = match &error {
                ParserError::AtLine { cause, .. } => &**cause,
                other => other,
            };
            assert!(error.to_string().contains(fragment), "{code}: {error}");
        }
    }
}

mod symmetry_tests {
    use crate::app::SymbolDB;
    use crate::test_helpers::parse_clause;
    use crate::{heap::ProgramHeap, program::MetaBox};

    fn symmetries(code: &str) -> Vec<Vec<u8>> {
        let clause = parse_clause(&mut ProgramHeap::new(), code, &SymbolDB::new());
        clause.symmetries().map(<[u8]>::to_vec).collect()
    }

    #[test]
    fn a_compiled_meta_clause_carries_its_symmetries() {
        assert_eq!(symmetries("P(X):-Q(X),R(X),{P,Q,R}."), [[0, 2, 1]]);
        assert_eq!(
            symmetries("P(X,Y,Z):-C(Z,A),D(Z,B),Q(X,Y),{P,Q,C,D,A,B}."),
            [[0, 3, 4, 1, 2, 5]]
        );
        assert_eq!(symmetries("P(X):-Q(X),R(X),S(X),{P,Q,R,S}.").len(), 5);
    }

    #[test]
    fn other_clauses_have_none() {
        assert!(symmetries("P(X,Y):-Q(X,Z),R(Z,Y),{P,Q,R}.").is_empty());
        assert!(symmetries("p(X):-q(X),r(X).").is_empty());
    }

    /// The meta data and symmetries are one allocation behind one word, and
    /// a clause without them pays nothing more.
    #[test]
    fn meta_data_is_one_word() {
        let word = std::mem::size_of::<usize>();
        assert_eq!(std::mem::size_of::<Option<MetaBox>>(), word);
    }
}

mod variable_limit_tests {
    use crate::{app::App, program::MAX_ARG};

    /// `p(V0,V1,..)` with `count` distinct variables.
    fn fact(count: usize) -> String {
        let variables: Vec<String> = (0..count).map(|i| format!("V{i}")).collect();
        format!("p({}).", variables.join(","))
    }

    #[test]
    fn a_clause_with_too_many_variables_is_an_error() {
        assert!(App::default().load_code(fact(MAX_ARG)).is_ok());

        let Err(error) = App::default().load_code(fact(MAX_ARG + 1)) else {
            panic!("a clause of {} variables should not load", MAX_ARG + 1);
        };
        assert!(
            error.to_string().contains("more than 64 variables"),
            "{error}"
        );

        let rule = format!("q:-{}", fact(MAX_ARG + 1));
        assert!(App::default().load_code(&rule).is_err());
    }

    #[test]
    fn a_query_is_not_limited() {
        let app = App::default().load_code("q.").unwrap();
        let query = fact(MAX_ARG + 1);
        assert_eq!(app.query_session(&query).unwrap().count(), 0);
    }
}

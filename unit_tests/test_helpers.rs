//! Helpers shared by unit tests across the crate.

use crate::{
    app::{App, Solution, SymbolDB},
    heap::{flt_value, int_value, Heap, QueryHeap, Tag::*},
    parser::{
        build_clause, extract_meta_rule_vars, extract_var_names_from_set, tokenise, TokenStream,
        TreeClause,
    },
    predicate_modules::PredicateModule,
    program::{Clause, PredicateTable},
    term_utils::{const_string, TermPrint},
    ResolutionConfig,
};

/// Runs queries against an `App` loaded with the given predicate modules.
pub(crate) struct TestWrapper {
    pub(crate) app: App,
}

impl TestWrapper {
    pub(crate) fn new(modules: &[PredicateModule]) -> Self {
        let config = ResolutionConfig {
            debug: true,
            ..Default::default()
        };
        TestWrapper {
            app: modules.iter().fold(
                App::new().resolution(|_| config),
                |app, predicate_module| app.load_module(predicate_module).unwrap(),
            ),
        }
    }

    pub(crate) fn query_result(&self, query: &str) -> Vec<String> {
        let session = self.app.query_session(query).unwrap();
        let mut results = Vec::new();
        for solution in session {
            for (_var, val) in &solution.bindings {
                results.push(val.clone());
            }
        }
        results
    }

    pub(crate) fn succeeds(&self, query: &str) -> bool {
        let mut session = self.app.query_session(query).unwrap();
        session.next().is_some()
    }

    pub(crate) fn all_bindings(&self, query: &str, var: &str) -> Vec<String> {
        let session = self.app.query_session(query).unwrap();
        let mut results = Vec::new();
        for solution in session {
            for (v, val) in &solution.bindings {
                if v.as_ref() == var {
                    results.push(val.clone());
                }
            }
        }
        results
    }

    pub(crate) fn binding(&self, query: &str, var: &str) -> Option<String> {
        self.app
            .query_session(query)
            .expect("query should parse")
            .next()
            .and_then(|sol| {
                println!("{:?}", sol.bindings);
                sol.bindings
                    .into_iter()
                    .find(|(n, _)| n.as_ref() == var)
                    .map(|(_, v)| v)
            })
    }

    pub(crate) fn assert_bindings(&self, query: &str, expected_bindings: &[(&str, &str)]) {
        let solutions: Vec<Solution> = self.app.query_session(query).unwrap().collect();
        for expected in expected_bindings {
            println!("Test for binding: {} = {}", expected.0, expected.1);
            assert!(solutions.iter().any(|solution| solution
                .bindings
                .iter()
                .any(|binding| *binding.0 == *expected.0 && binding.1 == expected.1)))
        }
    }

    pub(crate) fn assert_binding(&self, query: &str, expected: (&str, &str)) {
        let solution = self.app.query_session(query).unwrap().next().unwrap();
        println!("{:?}", solution.bindings);
        assert!(solution
            .bindings
            .iter()
            .any(|binding| *binding.0 == *expected.0 && binding.1 == expected.1))
    }

    pub(crate) fn assert_false(&self, query: &str) {
        assert!(self.app.query_session(query).unwrap().next().is_none())
    }

    pub(crate) fn assert_true(&self, query: &str) {
        assert!(self.app.query_session(query).unwrap().next().is_some())
    }
}

/// One symbol table shared by the tests that do not need their own.
pub(crate) fn test_symbols() -> &'static SymbolDB {
    static SYMBOLS: std::sync::OnceLock<SymbolDB> = std::sync::OnceLock::new();
    SYMBOLS.get_or_init(SymbolDB::new)
}

/// Add each clause to `table` under its symbol and arity, in order.
pub(crate) fn add_clauses(
    table: &mut PredicateTable,
    clauses: impl IntoIterator<Item = ((usize, usize), Clause)>,
) {
    for (symbol_arity, clause) in clauses {
        table
            .add_clause_to_predicate(clause, symbol_arity)
            .expect("the predicate is not a function");
    }
}

/// Where the table's copy of `clause` sits in its clause arena: what a
/// `MetaSub` records as its `clause_idx`.
pub(crate) fn clause_index(table: &PredicateTable, clause: &Clause) -> usize {
    (0..)
        .map_while(|index| table.clause_at(index))
        .position(|stored| stored == clause)
        .expect("the clause is in the table")
}

/// Build the one clause in `source` onto `heap`, without adding it to a
/// predicate table. Its variables are `Arg` cells, as in a program.
pub(crate) fn parse_clause(heap: &mut impl Heap, source: &str, symbols: &SymbolDB) -> Clause {
    let clause = TokenStream::new(tokenise(source).expect("clause should tokenise"))
        .parse_clause()
        .expect("clause should parse")
        .expect("source should hold a clause");
    match clause {
        TreeClause::Fact(term) => build_clause(vec![term], None, heap, false, symbols),
        TreeClause::Rule(terms) => build_clause(terms, None, heap, false, symbols),
        TreeClause::MetaRule(mut terms) => {
            let vars = extract_meta_rule_vars(&mut terms).unwrap();
            build_clause(terms, Some(vars), heap, false, symbols)
        }
        TreeClause::MetaFact(head, meta_data) => {
            let meta_vars = extract_var_names_from_set(meta_data).unwrap();
            build_clause(
                vec![head],
                Some((meta_vars.clone(), meta_vars)),
                heap,
                false,
                symbols,
            )
        }
    }
}

/// Build the terms of `query`, written as `p(X), q(X).`, onto `heap` and
/// return where each starts. Their variables are query variables, shared
/// between the terms.
pub(crate) fn parse_goals(heap: &mut QueryHeap, query: &str, symbols: &SymbolDB) -> Vec<usize> {
    let literals = TokenStream::new(tokenise(query).expect("query should tokenise"))
        .parse_goals()
        .expect("query should parse");
    build_clause(literals, None, heap, true, symbols).to_vec()
}

/// Build one term, written as `f(X, a).`, onto `heap` as [`parse_goals`]
/// does, and return where it starts.
pub(crate) fn parse_term(heap: &mut QueryHeap, term: &str, symbols: &SymbolDB) -> usize {
    let goals = parse_goals(heap, term, symbols);
    assert_eq!(goals.len(), 1, "{term:?} is not one term");
    goals[0]
}

/// [`parse_goals`], also returning the id of every variable of `query` in
/// order of first appearance. How many there are is taken from the pattern
/// the result is bound to, and has to be how many the query has:
///
/// ```ignore
/// let (goals, [x, y]) = parse_goals_vars(&mut heap, "p(X), q(X,Y).", symbols);
/// ```
pub(crate) fn parse_goals_vars<const N: usize>(
    heap: &mut QueryHeap,
    query: &str,
    symbols: &SymbolDB,
) -> (Vec<usize>, [usize; N]) {
    // Variables are made as they are met, so their ids run on from here.
    let first_var = heap.var_regs.len();
    let goals = parse_goals(heap, query, symbols);
    let found = heap.var_regs.len() - first_var;
    assert_eq!(found, N, "{query:?} has {found} variables, not {N}");
    (goals, std::array::from_fn(|index| first_var + index))
}

/// [`parse_term`], also returning the id of each of the term's variables
/// as [`parse_goals_vars`] does.
pub(crate) fn parse_term_vars<const N: usize>(
    heap: &mut QueryHeap,
    term: &str,
    symbols: &SymbolDB,
) -> (usize, [usize; N]) {
    let (goals, var_ids) = parse_goals_vars(heap, term, symbols);
    assert_eq!(goals.len(), 1, "{term:?} is not one term");
    (goals[0], var_ids)
}

/// Debug printers for a heap, for use while writing a test.
// Nothing calls them once the test is written.
#[allow(dead_code)]
pub(crate) trait HeapDebug: TermPrint {
    ///Debug function for printing formatted string of current heap state
    fn _print_heap(&self, symbols: &SymbolDB) {
        self._print_heap_from(0, symbols);
    }

    ///Debug function for printing formatted string of current heap state
    fn _print_heap_from(&self, from: usize, symbols: &SymbolDB) {
        let w = 6;
        for i in from..self.heap_len() {
            let (tag, value) = self[i];
            match tag {
                Con => {
                    println!("[{i:3}]|{tag:w$}|{:w$}|", const_string(value, symbols))
                }
                Lis => println!("[{i:3}]|{tag:w$}|{value:w$}|"),
                ELis => println!("[{i:3}]|{tag:w$}|{:w$}|", "[]"),
                Var | Arg => {
                    println!(
                        "[{i:3}]|{tag:w$?}|{value:w$}|:({})",
                        self.term_string(i, symbols)
                    )
                }
                Int => {
                    let value = int_value(value);
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Flt => {
                    let value = flt_value(value);
                    println!("[{i:3}]|{tag:w$?}|{value:w$}|")
                }
                Tup => println!("[{i:3}]| Tup |{value:w$}| {}", self.term_string(i, symbols)),
                Set => println!("[{i:3}]| Set |{value:w$}| {}", self.term_string(i, symbols)),
                Stri => println!(
                    "[{i:3}]|Stri |{value:w$}| \"{}\"",
                    symbols.get_string(value)
                ),
                _ => println!("[{i:3}]|{tag:w$?}|{value:w$}|"),
            };
            println!("{:-<w$}--------{:-<w$}", "", "");
        }
    }
}

impl<H: Heap> HeapDebug for H {}

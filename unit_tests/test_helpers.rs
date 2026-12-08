//! Helpers shared by unit tests across the crate.

use crate::{app::App, app::Solution, predicate_modules::PredicateModule, ResolutionConfig};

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
pub(crate) fn test_symbols() -> &'static crate::app::SymbolDB {
    static SYMBOLS: std::sync::OnceLock<crate::app::SymbolDB> = std::sync::OnceLock::new();
    SYMBOLS.get_or_init(crate::app::SymbolDB::new)
}

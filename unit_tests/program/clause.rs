use crate::utils::BitFlag;

/// Observers only the tests need of a clause.
impl super::Clause {
    pub(crate) fn meta_var(&self, arg_id: usize) -> Result<bool, &'static str> {
        if let Some(meta_data) = &self.meta_data {
            Ok(arg_id >= meta_data.meta_var_threshold)
        } else {
            Err("Clause is not a meta clause")
        }
    }

    pub(crate) fn constrained_var(&self, arg_id: usize) -> bool {
        if let Some(meta_data) = &self.meta_data {
            arg_id
                .checked_sub(meta_data.meta_var_threshold)
                .is_some_and(|idx| meta_data.constrained_meta_vars.get(idx))
        } else {
            false
        }
    }

    /// See [`MetaData::constrained_meta_vars`]. `None` if this is not a
    /// meta clause.
    pub(crate) fn constrained_meta_vars(&self) -> Option<super::BitFlag64> {
        self.meta_data
            .as_ref()
            .map(|meta_data| meta_data.constrained_meta_vars)
    }
}

mod program_symbol_isolation {
    use crate::app::SymbolDB;
    use crate::{heap::ProgramHeap, test_helpers::parse_clause};

    /// Two programs name their own clause variables.
    ///
    /// This is what a global symbol table actually broke. A program `Arg`
    /// cell is named through `get_var(address, 0)` -- keyed on the cell's
    /// address, with 0 standing for "a program heap" -- and every program
    /// starts at address 0. With one shared map, loading the second clause
    /// overwrote the first's names, and the first clause then rendered as
    /// `p(Alpha,Beta):-q(Alpha,Beta)`.
    ///
    /// Resolution never consulted those names, so the damage was confined to
    /// anything that printed a program clause. That is why it goes unnoticed
    /// in a query and has to be asserted on the rendered clause.
    #[test]
    fn two_programs_keep_their_own_clause_var_names() {
        let mut first = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let clause = parse_clause(&mut first, "p(X,Y):-q(X,Y).", symbols);

        let mut second = ProgramHeap::new();
        let other = &SymbolDB::new();
        let _ = parse_clause(&mut second, "p(Alpha,Beta):-q(Alpha,Beta).", other);

        assert_eq!(clause.to_string(&first, symbols), "p(X,Y):-q(X,Y).");
    }
}

/// The compiler's pre-ordering is what lets one threshold stand in for the
/// old 64-bit flag set, so it is worth pinning against the real parser
/// rather than against hand-built fixtures.
mod meta_var_threshold {
    use crate::app::SymbolDB;
    use crate::{heap::ProgramHeap, test_helpers::parse_clause};

    /// Compile `src` and return `(threshold, arg_count)`.
    fn compile(src: &str) -> (usize, usize) {
        let mut prog = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let clause = parse_clause(&mut prog, src, symbols);
        (
            clause.meta_threshold().expect("a meta clause"),
            clause.arg_count,
        )
    }

    /// `build_clause` inserts the non-meta variables into `var_values` first,
    /// so they take the low ids and the meta variables are left with the
    /// contiguous top run. Each case states the arity it expects, because an
    /// off-by-one here would silently turn a predicate variable into an
    /// ordinary one.
    #[test]
    fn meta_vars_are_the_contiguous_top_run() {
        // X,Y -> 0,1; P,Q -> 2,3.
        assert_eq!(compile("P(X,Y):-Q(X,Y),{P,Q}."), (2, 4));
        // X,Y -> 0,1; P,Q,R -> 2,3,4.
        assert_eq!(compile("P(X,Y):-Q(X),R(Y),{P,Q,R}."), (2, 5));
        // Only the head predicate is second order: X,Y -> 0,1; P -> 2.
        assert_eq!(compile("P(X,Y):-q(X,Y),{P}."), (2, 3));
        // A body predicate variable is still part of the top run, even though
        // the head's predicate is an ordinary constant.
        assert_eq!(compile("p(X):-Q(X),{Q}."), (1, 2));
    }

    /// Every arg at or above the threshold must answer `meta_var`, and every
    /// arg below it must not -- the property `build` and `MetaSub` rely on.
    #[test]
    fn meta_var_agrees_with_the_threshold_either_side() {
        let mut prog = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let clause = parse_clause(&mut prog, "P(X,Y):-Q(X),R(Y),{P,Q,R}.", symbols);
        let threshold = clause.meta_threshold().unwrap();

        for arg_id in 0..clause.arg_count {
            assert_eq!(
                clause.meta_var(arg_id).unwrap(),
                arg_id >= threshold,
                "arg {arg_id} is on the wrong side of threshold {threshold}"
            );
        }
    }

    /// An ordinary clause has no metadata at all, so it has no threshold and
    /// `meta_var` refuses rather than answering against a default.
    ///
    /// The `unwrap_or(arg_count)` fallback in `Clause::new` -- a meta clause
    /// whose variable set is empty -- is not reachable through the parser,
    /// since `{}` does not parse. It stays as a total definition of the
    /// threshold rather than as behaviour under test here.
    #[test]
    fn an_ordinary_clause_has_no_threshold() {
        let mut prog = ProgramHeap::new();
        let symbols = &SymbolDB::new();
        let clause = parse_clause(&mut prog, "p(X,Y).", symbols);
        assert!(
            clause.meta_threshold().is_none(),
            "an ordinary clause is not a meta clause"
        );
        assert!(clause.meta_var(0).is_err());
    }
}

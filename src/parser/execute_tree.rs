//! AST execution: encodes parsed terms onto the heap and populates the predicate table.

use crate::app::SymbolDB;
use crate::term_utils::*;
use std::collections::HashMap;

use super::{
    build_tree::TreeClause,
    symmetry::{symmetries, Rule},
    term::{
        Str::*,
        Term::{self, *},
    },
};
use crate::{
    heap::Heap,
    parser::{tokenise, ParserError, TokenStream},
    program::{
        PredicateTable, {Clause, MAX_ARG},
    },
    Error,
};

pub(crate) fn build_clause(
    literals: Vec<Term>,
    meta_vars: Option<(Vec<String>, Vec<String>)>,
    heap: &mut impl Heap,
    query: bool,
    symbols: &SymbolDB,
) -> Clause {
    let mut var_values = HashMap::new();

    //Pre order var_values so meta_rule instantiation arg ids are normalised
    if let Some((meta_vars, _)) = &meta_vars {
        let mut vars = Vec::new();
        for literal in &literals {
            literal.extract_vars(&mut vars);
        }
        for non_meta_var in vars.into_iter().filter(|var| !meta_vars.contains(var)) {
            let v = var_values.len();
            var_values.insert(non_meta_var, v);
        }
    }

    // Found on the terms, before encoding consumes them.
    let symmetry = meta_vars.as_ref().map(|(meta_vars, _)| {
        let rule = Rule {
            literals: &literals,
            meta_vars,
            namespaced: &[],
        };
        (rule.slots(), symmetries(&rule))
    });

    let literals: Vec<usize> = literals
        .into_iter()
        .map(|term| term.encode(heap, &mut var_values, query, symbols))
        .collect();

    // A query's variables are heap variables, which have no such limit.
    assert!(
        query || var_values.len() <= MAX_ARG,
        "a clause of more than {MAX_ARG} variables reached the encoder unchecked"
    );

    let meta_vars = meta_vars.map(|vars| {
        (
            vars.0
                .into_iter()
                .map(|var| *var_values.get(&var).unwrap())
                .collect::<Vec<usize>>(),
            vars.1
                .into_iter()
                .map(|var| *var_values.get(&var).unwrap())
                .collect::<Vec<usize>>(),
        )
    });

    let clause = Clause::new(literals, meta_vars, var_values.len()).with_pred_vars(heap);
    let Some((slots, symmetries)) = symmetry else {
        return clause;
    };
    // The symmetries index the meta variables by order of first appearance,
    // which must be the order they were numbered in.
    let threshold = clause.meta_threshold().expect("a meta clause");
    assert!(
        slots
            .iter()
            .enumerate()
            .all(|(slot, var)| var_values[var] == threshold + slot),
        "meta variables {slots:?} are not numbered in order of first appearance"
    );
    clause.with_symmetries(&symmetries)
}

/// Namespace name to the predicate symbols a meta variable in it may take.
pub(crate) type Namespaces = HashMap<String, Vec<String>>;

fn malformed(detail: impl Into<String>) -> ParserError {
    ParserError::MalformedMetaRule {
        detail: detail.into(),
    }
}

/// Extract variable names from a Set
fn extract_var_names_from_set(term: Term) -> Result<Vec<String>, ParserError> {
    let Str(Set, set_terms) = term else {
        return Err(malformed("expected a set of meta variables, as in `{P,Q}`"));
    };
    set_terms
        .into_iter()
        .map(|term| match term {
            Variable(symbol) => Ok(symbol),
            other => Err(malformed(format!(
                "a meta variable set may only contain variables, found `{other:?}`"
            ))),
        })
        .collect()
}

/// Extract variable names from a List (must be a flat list with EmptyList tail)
fn extract_var_names_from_list(term: Term) -> Result<Vec<String>, ParserError> {
    let List(list_terms, tail) = term else {
        return Err(malformed(
            "expected a list of unconstrained meta variables, as in `[Q,R]`",
        ));
    };
    if !matches!(*tail, EmptyList) {
        return Err(malformed(
            "an unconstrained meta variable list may not have a tail",
        ));
    }
    list_terms
        .into_iter()
        .map(|term| match term {
            Variable(symbol) => Ok(symbol),
            other => Err(malformed(format!(
                "an unconstrained meta variable list may only contain variables, \
                 found `{other:?}`"
            ))),
        })
        .collect()
}

/// Extract meta_vars and constrained_vars from a MetaRule's trailing terms.
///
/// Handles three cases:
/// - `...{P,Q,R}.` → meta_vars = {P,Q,R}, constrained_vars = None (defaults to all)
/// - `...{P},[Q1,Q2].` → meta_vars = {P,Q1,Q2}, constrained_vars = Some({P})
/// - `...[Q1,Q2].` → meta_vars = {Q1,Q2}, constrained_vars = Some({}) (empty)
pub(super) fn extract_meta_rule_vars(
    terms: &mut Vec<Term>,
) -> Result<(Vec<String>, Vec<String>), ParserError> {
    let Some(last) = terms.pop() else {
        return Err(malformed("a meta rule must declare its meta variables"));
    };
    match last {
        // Case 1: last is {P,Q,R}
        Str(Set, _) => {
            let meta_vars = extract_var_names_from_set(last)?;
            Ok((meta_vars.clone(), meta_vars))
        }
        // Case 2 or 3: last is [Q1,Q2]
        List(_, _) => {
            let unconstrained = extract_var_names_from_list(last)?;
            // Check if the new last element is a Set (Case 2: {P},[Q1,Q2])
            let constrained = if matches!(terms.last(), Some(Str(Set, _))) {
                let set = terms.pop().expect("just matched on the last element");
                extract_var_names_from_set(set)?
            } else {
                // Case 3: [Q1,Q2] only — no constrained vars
                Vec::new()
            };
            let mut meta_vars = constrained.clone();
            meta_vars.extend(unconstrained);
            Ok((meta_vars, constrained))
        }
        other => Err(malformed(format!(
            "a meta rule must end in a set or list of meta variables, found `{other:?}`"
        ))),
    }
}

/// The variables of a clause, or an error if it has more than
/// [`build_clause`] has argument registers for.
fn check_variable_count(literals: &[Term]) -> Result<Vec<String>, ParserError> {
    let mut variables = Vec::new();
    for literal in literals {
        literal.extract_vars(&mut variables);
    }
    if variables.len() > MAX_ARG {
        return Err(ParserError::TooManyVariables {
            count: variables.len(),
        });
    }
    Ok(variables)
}

/// Check what [`build_clause`] assumes about a meta rule before it encodes it.
///
/// `build_clause` looks every declared meta variable up in the map it builds
/// while encoding the literals, and indexes argument registers by the number
/// of variables. Both are invariants of the *source*, so they are checked
/// here, where the meta rule is still in hand and the failure can name it,
/// rather than surfacing as a panic from inside the encoder.
fn check_meta_rule_vars(literals: &[Term], meta_vars: &[String]) -> Result<(), ParserError> {
    let declared = check_variable_count(literals)?;

    for meta_var in meta_vars {
        if !declared.contains(meta_var) {
            return Err(malformed(format!(
                "meta variable `{meta_var}` is declared but does not appear in the rule"
            )));
        }
    }
    Ok(())
}

/// Replace each `P:namespace` in a meta variable set or list with `P`,
/// returning the (variable, namespace) pairs removed.
pub(super) fn strip_namespaces(declaration: &mut Term) -> Vec<(String, String)> {
    let (Str(Set, terms) | List(terms, _)) = declaration else {
        return Vec::new();
    };
    let mut namespaced = Vec::new();
    for term in terms {
        let Str(Comp, parts) = term else { continue };
        if let [Constant(op), Variable(var), Constant(namespace)] = &parts[..] {
            if op == ":" {
                namespaced.push((var.clone(), namespace.clone()));
                *term = Variable(var.clone());
            }
        }
    }
    namespaced
}

/// True if `var` occurs anywhere but as the predicate symbol of a literal.
fn outside_predicate_position(term: &Term, var: &str) -> bool {
    match term {
        Variable(symbol) => symbol == var,
        Str(Comp, terms) => terms[1..]
            .iter()
            .any(|term| outside_predicate_position(term, var)),
        Str(_, terms) => terms
            .iter()
            .any(|term| outside_predicate_position(term, var)),
        List(head, tail) => {
            head.iter()
                .any(|term| outside_predicate_position(term, var))
                || outside_predicate_position(tail, var)
        }
        _ => false,
    }
}

fn substitute(term: &mut Term, var: &str, symbol: &str) {
    match term {
        Variable(name) if name == var => *term = Constant(symbol.to_string()),
        Str(_, terms) => terms
            .iter_mut()
            .for_each(|term| substitute(term, var, symbol)),
        List(head, tail) => {
            head.iter_mut()
                .for_each(|term| substitute(term, var, symbol));
            substitute(tail, var, symbol);
        }
        _ => (),
    }
}

type MetaVars = (Vec<String>, Vec<String>);

/// Compile a meta rule with namespaced meta variables into one variant per
/// assignment of namespace members to those variables.
///
/// Namespaced variables in the constrained set take pairwise different
/// members, as constrained meta variables may not take the same value.
/// Assignments that give the same clause with its body literals in another
/// order are compiled once.
fn expand_namespaces(
    literals: Vec<Term>,
    (meta_vars, constrained): MetaVars,
    namespaced: Vec<(String, String)>,
    namespaces: &Namespaces,
) -> crate::Result<Vec<(Vec<Term>, Option<MetaVars>)>> {
    if namespaced.is_empty() {
        return Ok(vec![(literals, Some((meta_vars, constrained)))]);
    }

    let mut members = Vec::with_capacity(namespaced.len());
    for (i, (var, namespace)) in namespaced.iter().enumerate() {
        if namespaced[..i].iter().any(|(earlier, _)| earlier == var) {
            return Err(malformed(format!(
                "meta variable `{var}` is given more than one namespace"
            ))
            .into());
        }
        if literals
            .iter()
            .any(|literal| outside_predicate_position(literal, var))
        {
            return Err(malformed(format!(
                "namespaced meta variable `{var}` may only be used as a predicate symbol"
            ))
            .into());
        }
        members.push(namespaces.get(namespace).ok_or_else(|| {
            Error::NameSpace(format!(
                "meta variable `{var}` uses the namespace `{namespace}`, which does not exist"
            ))
        })?);
    }

    let is_namespaced = |var: &String| namespaced.iter().any(|(name, _)| name == var);
    let is_constrained: Vec<bool> = namespaced
        .iter()
        .map(|(var, _)| constrained.contains(var))
        .collect();
    let remaining: MetaVars = (
        meta_vars
            .iter()
            .filter(|v| !is_namespaced(v))
            .cloned()
            .collect(),
        constrained
            .iter()
            .filter(|v| !is_namespaced(v))
            .cloned()
            .collect(),
    );
    // With no meta variables left a variant is an ordinary clause.
    let remaining = (!remaining.0.is_empty()).then_some(remaining);

    // Each symmetry of the rule as the namespaced variable every namespaced
    // variable becomes. An assignment and its image under one give the same
    // clause with its body reordered. A symmetry that swaps a constrained
    // variable with an unconstrained one is left out, as the two variants
    // would then be constrained differently.
    let rule = Rule {
        literals: &literals,
        meta_vars: &meta_vars,
        namespaced: &namespaced,
    };
    let slots = rule.slots();
    let position = |slot: &String| namespaced.iter().position(|(var, _)| var == slot);
    let swaps: Vec<Vec<usize>> = symmetries(&rule)
        .into_iter()
        .filter(|symmetry| {
            symmetry.iter().enumerate().all(|(from, &to)| {
                constrained.contains(&slots[from]) == constrained.contains(&slots[to as usize])
            })
        })
        .map(|symmetry| {
            namespaced
                .iter()
                .map(|(var, _)| {
                    let slot = slots.iter().position(|slot| slot == var).unwrap();
                    position(&slots[symmetry[slot] as usize])
                        .expect("a namespaced variable only becomes another")
                })
                .collect()
        })
        .collect();

    let mut variants = Vec::new();
    let mut choice = vec![0; namespaced.len()];
    if members.iter().any(|members| members.is_empty()) {
        return Ok(variants);
    }
    loop {
        let repeated = (0..choice.len()).any(|i| {
            is_constrained[i]
                && (0..i)
                    .any(|j| is_constrained[j] && members[i][choice[i]] == members[j][choice[j]])
        });
        // Of the assignments that give the same clause, keep the first.
        let reordering = swaps.iter().any(|swap| {
            let image = swap.iter().map(|&i| choice[i]);
            image.lt(choice.iter().copied())
        });
        if !repeated && !reordering {
            let mut variant = literals.clone();
            for (i, (var, _)) in namespaced.iter().enumerate() {
                for literal in &mut variant {
                    substitute(literal, var, &members[i][choice[i]]);
                }
            }
            variants.push((variant, remaining.clone()));
        }
        // Step to the next assignment, last variable fastest.
        let mut i = choice.len();
        loop {
            if i == 0 {
                return Ok(variants);
            }
            i -= 1;
            choice[i] += 1;
            if choice[i] < members[i].len() {
                break;
            }
            choice[i] = 0;
        }
    }
}

/// Encode every parsed clause onto the heap and register it.
///
/// A meta rule with namespaced meta variables (`{P,Q:name}`) is compiled
/// once for each assignment of the members of `namespaces[name]`.
///
/// # Errors
///
/// Returns [`ParserError::MalformedMetaRule`] if a meta rule's trailing meta
/// variable declaration is missing, is not a set or list, contains anything
/// other than variables, names a variable the rule does not use, or puts a
/// namespace on a variable that is not a predicate symbol.
///
/// Returns [`Error::NameSpace`] if a meta rule uses a namespace that does not
/// exist.
pub(crate) fn execute_tree(
    syntax_tree: Vec<TreeClause>,
    heap: &mut impl Heap,
    pred_table: &mut PredicateTable,
    namespaces: &Namespaces,
    symbols: &SymbolDB,
) -> crate::Result<()> {
    for clause in syntax_tree {
        let variants = match clause {
            TreeClause::Fact(term) => {
                check_variable_count(std::slice::from_ref(&term))?;
                vec![(vec![term], None)]
            }
            TreeClause::Rule(terms) => {
                check_variable_count(&terms)?;
                vec![(terms, None)]
            }
            TreeClause::MetaRule(mut terms) => {
                let mut namespaced = Vec::new();
                // The declaration is the last term, or the last two: `{P},[Q]`.
                for declaration in terms.iter_mut().rev().take(2) {
                    namespaced.append(&mut strip_namespaces(declaration));
                }
                let vars = extract_meta_rule_vars(&mut terms)?;
                check_meta_rule_vars(&terms, &vars.0)?;
                expand_namespaces(terms, vars, namespaced, namespaces)?
            }
            TreeClause::MetaFact(head, mut meta_data) => {
                let namespaced = strip_namespaces(&mut meta_data);
                let meta_vars = extract_var_names_from_set(meta_data)?;
                let literals = vec![head];
                check_meta_rule_vars(&literals, &meta_vars)?;
                let vars = (meta_vars.clone(), meta_vars);
                expand_namespaces(literals, vars, namespaced, namespaces)?
            }
        };

        for (literals, meta_vars) in variants {
            let clause = build_clause(literals, meta_vars, heap, false, symbols);
            let symbol_arity = heap.symbol_arity(clause[0]);
            pred_table
                .add_clause_to_predicate(clause, symbol_arity)
                .expect("a parsed clause never targets a built-in predicate function");
        }
    }
    Ok(())
}

/// Testing helper
/// Build a single clause on heap without adding to a predicate table
pub(crate) fn _build_clause(heap: &mut impl Heap, clause: &str, symbols: &SymbolDB) -> Clause {
    let clause = TokenStream::new(tokenise(clause).unwrap())
        .parse_clause()
        .unwrap()
        .unwrap();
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

#[cfg(test)]
#[path = "../../unit_tests/parser/execute_tree.rs"]
mod tests;

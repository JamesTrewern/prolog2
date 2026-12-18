//! [`symmetries`]: the reorderings of a meta rule's body literals that give the
//! same clause.
//!
//! It works on the parsed terms, before anything is compiled. `load_tree`
//! stores the result on the `Clause`, where the top set uses it to treat a
//! learned clause and its reordering as one.

use super::term::Term::{self, *};

/// A meta rule as parsed: head then body, with its declared meta variables.
pub(super) struct Rule<'a> {
    pub literals: &'a [Term],
    pub meta_vars: &'a [String],
    pub namespaced: &'a [(String, String)],
}

impl Rule<'_> {
    /// What a variable is declared as: meta or not, and its namespace. A
    /// renaming only pairs variables of the same kind. Whether a meta
    /// variable is constrained is left out, as that only matters during the
    /// proof.
    fn kind(&self, var: &str) -> (bool, Option<&str>) {
        (
            self.meta_vars.iter().any(|v| v == var),
            self.namespaced
                .iter()
                .find(|(v, _)| v == var)
                .map(|(_, namespace)| namespace.as_str()),
        )
    }

    /// The meta variables in slot order: the order `build_clause` numbers
    /// them in, which is the order of a `MetaSub`'s bindings.
    pub(super) fn slots(&self) -> Vec<String> {
        let mut vars = Vec::new();
        for literal in self.literals {
            literal.extract_vars(&mut vars);
        }
        vars.retain(|var| self.meta_vars.contains(var));
        vars
    }
}

/// The backtracking search behind [`symmetries`]: body literals are placed
/// one at a time on literals they can be renamed onto.
struct Search<'a> {
    rule: &'a Rule<'a>,
    /// Each variable met so far with the variable it becomes.
    renaming: Vec<(&'a str, &'a str)>,
    /// The body literals already taken as the image of an earlier one.
    taken: Vec<usize>,
    /// The renaming of every reordering found.
    found: Vec<Vec<(&'a str, &'a str)>>,
}

impl<'a> Search<'a> {
    /// Pair `x` with `y`, keeping the renaming one to one.
    fn bind(&mut self, x: &'a str, y: &'a str) -> bool {
        for &(from, to) in &self.renaming {
            if from == x || to == y {
                return from == x && to == y;
            }
        }
        if self.rule.kind(x) != self.rule.kind(y) {
            return false;
        }
        self.renaming.push((x, y));
        true
    }

    /// Extend the renaming so that `x` becomes `y`. On failure the renaming
    /// is left part extended, for the caller to cut back.
    fn rename(&mut self, x: &'a Term, y: &'a Term) -> bool {
        match (x, y) {
            (Variable(x), Variable(y)) => self.bind(x, y),
            (Compound(kind_x, xs), Compound(kind_y, ys)) => {
                kind_x == kind_y && self.rename_all(xs, ys)
            }
            (List(xs, x_tail), List(ys, y_tail)) => {
                self.rename_all(xs, ys) && self.rename(x_tail, y_tail)
            }
            _ => x == y,
        }
    }

    fn rename_all(&mut self, xs: &'a [Term], ys: &'a [Term]) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.rename(x, y))
    }

    /// Place body literal `idx`, and those after it, on body literals not yet
    /// taken.
    fn place(&mut self, idx: usize) {
        let body = &self.rule.literals[1..];
        if idx == body.len() {
            self.found.push(self.renaming.clone());
            return;
        }
        for j in 0..body.len() {
            if self.taken.contains(&j) {
                continue;
            }
            let checkpoint = self.renaming.len();
            if self.rename(&body[idx], &body[j]) {
                self.taken.push(j);
                self.place(idx + 1);
                self.taken.pop();
            }
            self.renaming.truncate(checkpoint);
        }
    }
}

/// The symmetries of a meta rule: each reordering of its body that gives
/// the same clause, as a permutation of the meta variable slots.
///
/// For a permutation `p`, a `MetaSub` with `bindings` and one with
/// `permuted[i] = bindings[p[i]]` give the same clause. The identity is left
/// out.
///
/// A reordering counts when the variables can be renamed one to one, each
/// onto a variable of the same kind, so that every body literal becomes the
/// one in its new place. Head variables keep their names.
pub(super) fn symmetries(rule: &Rule) -> Vec<Vec<u8>> {
    let mut search = Search {
        rule,
        renaming: Vec::new(),
        taken: Vec::new(),
        found: Vec::new(),
    };
    // Renaming the head onto itself fixes its variables.
    let head = &rule.literals[0];
    if search.rename(head, head) {
        search.place(0);
    }

    let slots = rule.slots();
    let mut permutations: Vec<Vec<u8>> = Vec::new();
    for renaming in search.found {
        let permutation: Vec<u8> = slots
            .iter()
            .map(|slot| {
                // A meta variable the renaming never met stays where it is.
                let target = renaming
                    .iter()
                    .find(|(from, _)| from == slot)
                    .map_or(slot.as_str(), |(_, to)| to);
                slots.iter().position(|slot| slot == target).unwrap() as u8
            })
            .collect();
        let identity = permutation
            .iter()
            .enumerate()
            .all(|(i, &p)| i == p as usize);
        if !identity && !permutations.contains(&permutation) {
            permutations.push(permutation);
        }
    }
    permutations
}

#[cfg(test)]
#[path = "../../unit_tests/parser/symmetry.rs"]
mod tests;

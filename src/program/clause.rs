//! Clause representation and metadata.
use crate::app::SymbolDB;
use crate::term_utils::*;
use crate::{
    heap::{Heap, Tag},
    utils::BitFlag,
    LITERALS_DEFAULT_SIZE,
};
use smallvec::SmallVec;
use std::{
    ops::{Deref, DerefMut},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
use thin_dst::ThinBox;

pub(crate) const MAX_ARG: usize = 64;

/// The variables of a clause, a bit each: used to mark those that are
/// constrained and those that stand for a predicate.
pub(crate) type BitFlag64 = u64;

/// The flags of `vars`.
///
/// # Panics
///
/// If a variable index is [`MAX_ARG`] or more.
fn flags(vars: Vec<usize>) -> BitFlag64 {
    for &var in &vars {
        assert!(
            var < MAX_ARG,
            "meta clause cannot have more than {MAX_ARG} variables (variable index {var} exceeds limit)"
        );
    }
    BitFlag64::from_indices(vars)
}

static META_CLAUSE_COUNT: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct MetaData {
    /// The lowest arg id that is a meta variable.
    ///
    /// Equivalent to the bit set it replaces, because the compiler packs a
    /// meta rule's *non*-meta variables into the lower ids before encoding
    /// its literals -- see the pre-ordering in `build_clause`. So the meta
    /// variables are always the contiguous run
    /// `meta_var_threshold..max_arg`, and one bound says everything the
    /// bit set did while turning the substitution extraction into a slice
    /// copy.
    ///
    /// Equal to `max_arg` when nothing is meta.
    pub meta_var_threshold: usize,
    /// Which meta variables may not take the same value, a bit each. Bit
    /// `i` is meta variable `meta_var_threshold + i`: index `i` of a
    /// `MetaSub`'s bindings.
    pub constrained_meta_vars: BitFlag64,
    /// Arg ids of the meta variables in a predicate position: the functor of
    /// a literal. Set by [`Clause::with_pred_vars`].
    pub pred_vars: BitFlag64,
    /// Whether the head's functor is one of them. Not derivable from
    /// `pred_vars`: a constant-headed rule with a meta-variable body functor
    /// also has its first predicate variable at the threshold.
    pub head_pred: bool,
    pub id: usize,
}

/// A meta clause's [`MetaData`] and its symmetries, in one allocation behind
/// a one word pointer.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct MetaBox(ThinBox<MetaData, u8>);

impl MetaBox {
    fn new(meta_data: MetaData, symmetries: Vec<u8>) -> Self {
        MetaBox(ThinBox::new(meta_data, symmetries))
    }

    /// The symmetries end to end, each as long as the clause has meta
    /// variables. See [`Clause::symmetries`].
    fn symmetries(&self) -> &[u8] {
        &self.0.slice
    }
}

impl Deref for MetaBox {
    type Target = MetaData;

    fn deref(&self) -> &MetaData {
        &self.0.head
    }
}

impl DerefMut for MetaBox {
    fn deref_mut(&mut self) -> &mut MetaData {
        &mut self.0.head
    }
}

/// A compiled clause: a list of literal heap addresses with metadata
/// about which variables are second-order (meta) and which are constrained.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Clause {
    pub literals: SmallVec<[usize; LITERALS_DEFAULT_SIZE]>,
    pub max_arg: usize,
    pub meta_data: Option<MetaBox>,
}

impl Clause {
    pub fn new(
        literals: Vec<usize>,
        meta_constrained_vars: Option<(Vec<usize>, Vec<usize>)>,
        max_arg: usize,
    ) -> Self {
        let meta_data = meta_constrained_vars.map(|(mvs, cvs)| {
            let meta_var_threshold = mvs.iter().copied().min().unwrap_or(max_arg);
            debug_assert!(
                {
                    let mut sorted = mvs.clone();
                    sorted.sort_unstable();
                    sorted.dedup();
                    sorted.iter().copied().eq(meta_var_threshold..max_arg)
                },
                "meta variables {mvs:?} of a clause with {max_arg} variables are not the \
                 contiguous top run {meta_var_threshold}..{max_arg}. A single threshold \
                 can only stand in for the bit set while the compiler keeps packing \
                 non-meta variables into the lower ids.",
            );
            let meta_data = MetaData {
                meta_var_threshold,
                constrained_meta_vars: flags(
                    cvs.into_iter()
                        .map(|var| {
                            var.checked_sub(meta_var_threshold)
                                .expect("a constrained variable is a meta variable")
                        })
                        .collect(),
                ),
                pred_vars: BitFlag64::default(),
                head_pred: false,
                id: META_CLAUSE_COUNT.fetch_add(1, Relaxed),
            };
            MetaBox::new(meta_data, Vec::new())
        });

        let literals: SmallVec<[usize; LITERALS_DEFAULT_SIZE]> = SmallVec::from_vec(literals);
        Clause {
            literals,
            max_arg,
            meta_data,
        }
    }

    /// Record the clause's symmetries: the reorderings of its body that give
    /// the same clause, each a permutation of the meta variable slots. A
    /// no-op for a clause that is not meta.
    pub fn with_symmetries(mut self, symmetries: &[Vec<u8>]) -> Self {
        if let Some(meta_data) = self.meta_data.take() {
            let slots = self.max_arg - meta_data.meta_var_threshold;
            debug_assert!(symmetries.iter().all(|symmetry| symmetry.len() == slots));
            self.meta_data = Some(MetaBox::new(*meta_data, symmetries.concat()));
        }
        self
    }

    /// The reorderings of the body that give the same clause, the identity
    /// left out. For a permutation `p`, a `MetaSub` with `bindings` and one
    /// with `permuted[i] = bindings[p[i]]` build the same clause.
    pub fn symmetries(&self) -> impl Iterator<Item = &[u8]> {
        let (symmetries, slots) = match &self.meta_data {
            Some(meta_data) => (
                meta_data.symmetries(),
                self.max_arg - meta_data.meta_var_threshold,
            ),
            None => (&[][..], 0),
        };
        symmetries.chunks_exact(slots.max(1))
    }

    /// Record which meta variables are literal functors, read from the
    /// encoded literals on `heap`. A no-op for a clause that is not meta.
    pub fn with_pred_vars(mut self, heap: &impl Heap) -> Self {
        let Some(meta_data) = &mut self.meta_data else {
            return self;
        };
        let threshold = meta_data.meta_var_threshold;
        for (i, &addr) in self.literals.iter().enumerate() {
            // A literal with no arguments is its own functor.
            let functor = if heap[addr].0 == Tag::Comp {
                addr + 1
            } else {
                addr
            };
            if let (Tag::Arg, arg_id) = heap[functor] {
                if arg_id >= threshold {
                    meta_data.pred_vars.set(arg_id);
                    if i == 0 {
                        debug_assert_eq!(
                            arg_id, threshold,
                            "the head functor is encoded first, so it is the lowest meta variable"
                        );
                        meta_data.head_pred = true;
                    }
                }
            }
        }
        self
    }

    /// Index into a `MetaSub`'s `bindings` of the predicate this clause defines,
    /// or `None` if its head functor is a constant. Always 0 when there is
    /// one: the head functor is the lowest meta variable.
    pub fn head_pred_sub_index(&self) -> Option<usize> {
        self.meta_data
            .as_ref()
            .and_then(|meta_data| meta_data.head_pred.then_some(0))
    }

    /// Indices into a `MetaSub`'s `bindings` of the predicates this clause calls.
    pub fn body_pred_sub_indices(&self) -> impl Iterator<Item = usize> + '_ {
        let (threshold, pred_vars, head_pred) = match &self.meta_data {
            Some(meta_data) => (
                meta_data.meta_var_threshold,
                meta_data.pred_vars,
                meta_data.head_pred,
            ),
            None => (self.max_arg, BitFlag64::default(), false),
        };
        (threshold..self.max_arg)
            .filter(move |&arg_id| pred_vars.get(arg_id))
            .map(move |arg_id| arg_id - threshold)
            .skip(usize::from(head_pred))
    }

    pub fn head(&self) -> usize {
        self[0]
    }

    pub fn body(&self) -> &[usize] {
        &self[1..]
    }

    pub fn meta(&self) -> bool {
        self.meta_data.is_some()
    }

    pub fn meta_var(&self, arg_id: usize) -> Result<bool, &'static str> {
        if let Some(meta_data) = &self.meta_data {
            Ok(arg_id >= meta_data.meta_var_threshold)
        } else {
            Err("Clause is not a meta clause")
        }
    }

    pub fn constrained_var(&self, arg_id: usize) -> bool {
        if let Some(meta_data) = &self.meta_data {
            arg_id
                .checked_sub(meta_data.meta_var_threshold)
                .is_some_and(|index| meta_data.constrained_meta_vars.get(index))
        } else {
            false
        }
    }

    /// The lowest arg id that is a meta variable, or `None` if this is not a
    /// meta clause. See [`MetaData::meta_var_threshold`].
    pub fn meta_threshold(&self) -> Option<usize> {
        self.meta_data
            .as_ref()
            .map(|meta_data| meta_data.meta_var_threshold)
    }

    /// See [`MetaData::constrained_meta_vars`]. `None` if this is not a
    /// meta clause.
    pub fn constrained_meta_vars(&self) -> Option<BitFlag64> {
        self.meta_data
            .as_ref()
            .map(|meta_data| meta_data.constrained_meta_vars)
    }

    /// Shift every literal's heap address by `offset`. Used when appending a
    /// clause -- and the heap region it was extracted into -- onto a larger,
    /// already-populated heap.
    pub fn shift_literals(&mut self, offset: usize) {
        for literal in self.literals.iter_mut() {
            *literal += offset;
        }
    }

    pub fn to_string(&self, heap: &impl Heap, symbols: &SymbolDB) -> String {
        if self.len() == 1 {
            return heap.term_string(self.head(), symbols) + ".";
        }
        let mut buffer = format!("{}:-", heap.term_string(self.head(), symbols));
        for body_literal in self.body() {
            buffer += &heap.term_string(*body_literal, symbols);
            buffer += ","
        }
        buffer.pop();
        buffer += ".";
        buffer
    }
}

impl Deref for Clause {
    type Target = [usize];

    fn deref(&self) -> &[usize] {
        &self.literals
    }
}

impl DerefMut for Clause {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.literals
    }
}

#[cfg(test)]
#[path = "../../unit_tests/program/clause.rs"]
mod tests;

//! Utilities over the terms a heap holds.
//!
//! A [`Heap`](crate::heap::Heap) stores cells and variable bindings. The
//! traits here read whole terms from one: each is implemented for every
//! heap, so `use prolog2::term_utils::*` brings all their methods into
//! scope.

mod compare;
mod copy;
mod inspect;
mod print;
mod walk;

pub use compare::TermCompare;
pub use copy::TermCopy;
pub use inspect::TermInspect;
pub use print::{const_string, TermPrint};
pub(crate) use print::{INVENTED_PREFIX, UNNAMED_VAR_PREFIX};
pub use walk::{TermWalk, Walk};

// Internal: the paired walks belong to unification.
pub(crate) use walk::{DualWalk, SubWalk, WalkSteps};

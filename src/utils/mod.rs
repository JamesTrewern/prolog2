//! Data structures that depend on nothing else in the crate.
//!
//! Sets of small indices held as bits (`BitFlag`), square tables of bits
//! built on them (`BitTable`), and a directed graph held in such a table
//! (`DirGraph`).

mod bitflag;
mod dir_graph;

pub(crate) use bitflag::{BitFlag, BitTable};
pub(crate) use dir_graph::DirGraph;

//! Noise handling: the positives that cannot be entailed within the
//! negative noise bound.
//!
//! [`within_tolerance`] leaves them out of the examples when the positive
//! noise bound allows, and otherwise gives a report on why they cannot be
//! entailed, to print and to write to a file.

mod report;
mod tolerance;

pub(super) use tolerance::within_tolerance;

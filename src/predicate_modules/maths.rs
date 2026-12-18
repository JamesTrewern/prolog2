//! The maths predicate module, [`MATHS`]: `is/2`, the arithmetic functions it
//! evaluates, and the numeric comparisons.
//!
//! An expression is evaluated recursively to a `Number`; the functions are
//! looked up by symbol id in a table, their ids being those the `SymbolDB`
//! preloads. `=~=` compares within the tolerance set by
//! `App::approx_tolerance`. Part of `STANDARD_MODULES`.

use crate::app::AppState;
use std::sync::atomic::{AtomicU8, Ordering};

use super::{PredReturn, PredicateModule};
use crate::{
    heap::{
        flt_cell, flt_value, int_cell, int_value, Cell, Heap, QueryHeap,
        Tag::{self, *},
    },
    hypothesis::ActiveHypothesis,
    predicate_modules::utils::{goal_arg, resolve_to_cell_and_addr},
};

use fsize::fsize;

/// Tolerance for the `=~=` (approximately-equal) operator, stored as an
/// integer percentage (e.g. `10` means within 10 %).
///
/// The relative difference formula used is:
/// `|a − b| ≤ (pct / 100) × max(|a|, |b|)`
/// (exact equality passes when both values are zero).
///
/// Updated by [`set_approx_tolerance`] or from `config.json`.
static APPROX_TOLERANCE_PCT: AtomicU8 = AtomicU8::new(10);

/// Update the global approximate-equality tolerance.
///
/// `pct` is an integer percentage — `5` means "within 5 %". The change takes
/// effect immediately for all subsequent `=~=` queries in the same process.
/// The default is `10`.
pub(crate) fn set_approx_tolerance(pct: u8) {
    APPROX_TOLERANCE_PCT.store(pct, Ordering::Relaxed);
}

/// An arithmetic function in the [`FUNCTIONS`] table, by how it takes its
/// arguments.
#[derive(Clone, Copy)]
enum MathFn {
    /// Two numbers.
    Binary(fn(Number, Number) -> Number),
    /// One number, keeping its numeric type.
    Unary(fn(Number) -> Number),
    /// One number as a float, giving a float.
    Float(fn(fsize) -> fsize),
}
use MathFn::*;

/// Each arithmetic function as (symbol id, number of arguments, function).
///
/// The ids are those of `KNOWN_SYMBOLS` in `symbol_db.rs`:
/// 0: false, 1: true, 2: +, 3: -, 4: *, 5: /, 6: **
/// 7: cos, 8: sin, 9: tan, 10: acos, 11: asin, 12: atan
/// 13: log, 14: abs, 15: round, 16: sqrt, 17: to_degrees, 18: to_radians
const FUNCTIONS: [(usize, usize, MathFn); 19] = [
    (2, 2, Binary(|lhs, rhs| lhs + rhs)),
    (3, 2, Binary(|lhs, rhs| lhs - rhs)),
    (3, 1, Unary(Number::negate)),
    (4, 2, Binary(|lhs, rhs| lhs * rhs)),
    (5, 2, Binary(|lhs, rhs| lhs / rhs)),
    (6, 2, Binary(Number::power)),
    (7, 1, Float(fsize::cos)),
    (8, 1, Float(fsize::sin)),
    (9, 1, Float(fsize::tan)),
    (10, 1, Float(fsize::acos)),
    (11, 1, Float(fsize::asin)),
    (12, 1, Float(fsize::atan)),
    // `log(X)` is the natural logarithm, `log(Base, X)` is in base Base.
    (13, 1, Float(fsize::ln)),
    (13, 2, Binary(Number::log_of)),
    (14, 1, Unary(Number::abs)),
    (15, 1, Unary(Number::round)),
    (16, 1, Float(fsize::sqrt)),
    (17, 1, Float(fsize::to_degrees)),
    (18, 1, Float(fsize::to_radians)),
];

/// A number read from an `Int` or `Flt` cell, with arithmetic that
/// promotes to float when either side is one.
#[derive(Debug, Clone, Copy)]
pub enum Number {
    Flt(fsize),
    Int(isize),
}

impl Number {
    fn float(self) -> fsize {
        match self {
            Number::Flt(v) => v,
            Number::Int(v) => v as fsize,
        }
    }

    fn to_cell(self) -> Cell {
        match self {
            Number::Flt(value) => flt_cell(value),
            Number::Int(value) => int_cell(value),
        }
    }

    pub fn power(self, rhs: Self) -> Number {
        match (self, rhs) {
            // An integer power that does not fit is given as a float, as
            // the other integer operators do.
            (Number::Int(v1), Number::Int(v2)) if v2 > 0 => u32::try_from(v2)
                .ok()
                .and_then(|exponent| v1.checked_pow(exponent))
                .map_or_else(|| Number::Flt((v1 as fsize).powf(v2 as fsize)), Number::Int),
            (lhs, rhs) => Number::Flt(lhs.float().powf(rhs.float())),
        }
    }

    fn negate(self) -> Number {
        match self {
            Number::Int(value) => Number::Int(-value),
            Number::Flt(value) => Number::Flt(-value),
        }
    }

    /// The logarithm of `value` in base `self`.
    fn log_of(self, value: Self) -> Number {
        Number::Flt(value.float().log(self.float()))
    }

    pub fn abs(self) -> Number {
        match self {
            Number::Flt(value) => Number::Flt(value.abs()),
            Number::Int(value) => Number::Int(value.abs()),
        }
    }

    pub fn round(self) -> Number {
        match self {
            Number::Flt(value) => Number::Int(value.round() as isize),
            Number::Int(value) => Number::Int(value),
        }
    }

    /// Convert a heap cell known to be `Int` or `Flt` into a `Number`.
    ///
    /// # Panics
    ///
    /// This is an internal helper and should only ever be called with a cell
    /// whose tag is `Int` or `Flt`. Calling it with any other tag is a
    /// programmer error and will hit the `unreachable!` branch.
    pub fn from_cell((tag, value): Cell) -> Self {
        match tag {
            Flt => Self::flt_from_value(value),
            Int => Self::int_from_value(value),
            _ => unreachable!("from_cell called with non-numeric tag {:?}", tag),
        }
    }

    pub fn flt_from_value(value: usize) -> Self {
        Number::Flt(flt_value(value))
    }

    pub fn int_from_value(value: usize) -> Self {
        Number::Int(int_value(value))
    }
}

impl TryFrom<Cell> for Number {
    type Error = Tag;

    fn try_from(value: Cell) -> Result<Self, Self::Error> {
        match value.0 {
            Flt => Ok(Self::flt_from_value(value.1)),
            Int => Ok(Self::int_from_value(value.1)),
            tag => Err(tag),
        }
    }
}

impl std::ops::Add for Number {
    type Output = Number;
    fn add(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Number::Int(v1), Number::Int(v2)) => match v1.checked_add(v2) {
                Some(result) => Number::Int(result),
                None => Number::Flt(v1 as f64 + v2 as f64),
            },
            (lhs, rhs) => Number::Flt(lhs.float() + rhs.float()),
        }
    }
}

impl std::ops::Sub for Number {
    type Output = Number;
    fn sub(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Number::Int(v1), Number::Int(v2)) => match v1.checked_sub(v2) {
                Some(result) => Number::Int(result),
                None => Number::Flt(v1 as f64 - v2 as f64),
            },
            (lhs, rhs) => Number::Flt(lhs.float() - rhs.float()),
        }
    }
}

impl std::ops::Mul for Number {
    type Output = Number;
    fn mul(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Number::Int(v1), Number::Int(v2)) => match v1.checked_mul(v2) {
                Some(result) => Number::Int(result),
                None => Number::Flt(v1 as f64 * v2 as f64),
            },
            (lhs, rhs) => Number::Flt(lhs.float() * rhs.float()),
        }
    }
}

impl std::ops::Div for Number {
    type Output = Number;
    fn div(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Number::Int(v1), Number::Int(v2)) => {
                if v2 == 0 {
                    Number::Flt(f64::NAN)
                } else {
                    Number::Int(v1 / v2)
                }
            }
            (lhs, rhs) => Number::Flt(lhs.float() / rhs.float()),
        }
    }
}

impl PartialEq for Number {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Number::Int(v1), Number::Int(v2)) => v1 == v2,
            (lhs, rhs) => lhs.float() == rhs.float(),
        }
    }
}

impl PartialOrd for Number {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        match (self, other) {
            (Number::Int(v1), Number::Int(v2)) => Some(v1.cmp(v2)),
            _ => self.float().partial_cmp(&other.float()),
        }
    }
}

/// Evaluate a functor structure as an arithmetic expression.
/// Returns `None` if the functor is not a known arithmetic operator of that
/// many arguments.
fn evaluate_compound(addr: usize, heap: &QueryHeap) -> Option<Number> {
    let symbol = heap[addr + 1].1;
    // A compound's length counts its functor.
    let args = heap[addr].1 - 1;
    let (_, _, function) = FUNCTIONS
        .iter()
        .find(|&&(id, arity, _)| id == symbol && arity == args)?;
    // `None` from an argument fails the whole expression.
    let arg = |n| evaluate_term(goal_arg(heap, addr, n), heap);
    Some(match *function {
        Binary(op) => op(arg(0)?, arg(1)?),
        Unary(op) => op(arg(0)?),
        Float(op) => Number::Flt(op(arg(0)?.float())),
    })
}

/// Evaluate a heap term as an arithmetic expression.
/// Returns `None` if the term is not a number or a known arithmetic expression.
fn evaluate_term(addr: usize, heap: &QueryHeap) -> Option<Number> {
    let (cell, addr) = resolve_to_cell_and_addr(heap, addr);
    match cell {
        (Func, _) => evaluate_compound(addr, heap),
        (tag @ (Int | Flt), value) => Some(Number::from_cell((tag, value))),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Shared helper for comparison predicates
// ---------------------------------------------------------------------------

/// Resolve the goal to its functor address and evaluate both arguments as numbers.
/// Returns `None` if the goal is malformed or either argument is not a valid
/// arithmetic expression — the caller should treat this as failure.
fn eval_comparison(heap: &QueryHeap, goal: usize) -> Option<(Number, Number)> {
    let ((Func, 3), _) = resolve_to_cell_and_addr(heap, goal) else {
        return None;
    };

    Some((
        evaluate_term(goal_arg(heap, goal, 0), heap)?,
        evaluate_term(goal_arg(heap, goal, 1), heap)?,
    ))
}

/// A comparison predicate: evaluate both sides and apply `test`. Fails if
/// either side is not arithmetic.
fn compare(heap: &QueryHeap, goal: usize, test: fn(&Number, &Number) -> bool) -> PredReturn {
    eval_comparison(heap, goal)
        .is_some_and(|(lhs, rhs)| test(&lhs, &rhs))
        .into()
}

// ---------------------------------------------------------------------------
// Predicate functions
// ---------------------------------------------------------------------------

/// `is/2`: evaluate the RHS as an arithmetic expression and unify with the LHS.
///
/// - If LHS is an unbound variable, it is bound to the result.
/// - If LHS is already bound, the predicate succeeds only if LHS equals the result.
/// - Fails (rather than panicking) if either side is not a valid arithmetic expression.
pub fn evaluate_is(
    heap: &mut QueryHeap,
    _hypothesis: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    let ((Func, 3), _) = resolve_to_cell_and_addr(heap, goal) else {
        return false.into();
    };

    let rhs = match resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1)) {
        ((Var, _), _) => return false.into(),
        (_, addr) => match evaluate_term(addr, heap) {
            Some(number) => number,
            None => return false.into(),
        },
    };

    let (cell, lhs_addr) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));

    match cell {
        (Var, var_id) => {
            // LHS is unbound — bind it to the result
            let result_addr = heap.heap_push(rhs.to_cell());
            PredReturn::bind_addr(heap, var_id, result_addr)
        }
        _ => {
            // LHS is already bound — check numeric equality
            match evaluate_term(lhs_addr, heap) {
                Some(lhs) => (lhs == rhs).into(),
                None => PredReturn::False,
            }
        }
    }
}

/// `</2`: succeeds if LHS evaluates to a number strictly less than RHS.
pub fn less_than(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    compare(heap, goal, Number::lt)
}

/// `>/2`: succeeds if LHS evaluates to a number strictly greater than RHS.
pub fn greater_than(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    compare(heap, goal, Number::gt)
}

/// `=</2`: succeeds if LHS evaluates to a number less than or equal to RHS.
pub fn less_or_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    compare(heap, goal, Number::le)
}

/// `>=/2`: succeeds if LHS evaluates to a number greater than or equal to RHS.
pub fn greater_or_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    compare(heap, goal, Number::ge)
}

/// `=:=/2`: succeeds if both sides evaluate to numerically equal values.
///
/// Unlike `is/2`, this never binds variables — both sides must already be
/// ground arithmetic expressions.
pub fn arith_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    compare(heap, goal, Number::eq)
}

/// `=~=/2`: succeeds if both sides evaluate to approximately equal values.
///
/// "Approximately equal" means the relative difference is within the
/// configured tolerance: `|a − b| ≤ (pct / 100) × max(|a|, |b|)`.
/// When both values are zero the predicate always succeeds.
///
/// The tolerance percentage is set globally via `set_approx_tolerance`
/// (default 10 %) or via the `approx_tolerance_pct` field in `config.json`.
pub fn approx_equal(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    _: AppState,
) -> PredReturn {
    let Some((lhs, rhs)) = eval_comparison(heap, goal) else {
        return false.into();
    };
    let pct = APPROX_TOLERANCE_PCT.load(Ordering::Relaxed);
    let tolerance = pct as fsize / 100.0;
    let a = lhs.float();
    let b = rhs.float();
    let diff = (a - b).abs();
    let scale = a.abs().max(b.abs());
    // Both zero → exact equality, always succeeds.
    // Otherwise succeed when the relative difference is within tolerance.
    (scale == 0.0 || diff <= tolerance * scale).into()
}

/// Built-in maths predicates.
pub static MATHS: PredicateModule = (
    &[
        ("is", 2, evaluate_is),
        ("<", 2, less_than),
        (">", 2, greater_than),
        ("=<", 2, less_or_equal),
        (">=", 2, greater_or_equal),
        ("=:=", 2, arith_equal),
        ("=~=", 2, approx_equal),
    ],
    &[include_str!("../../builtins/maths.pl")],
);

#[cfg(test)]
#[path = "../../unit_tests/predicate_modules/maths.rs"]
mod tests;

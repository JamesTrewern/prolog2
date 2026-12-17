//! Built-in string and atom predicates.
//!
//! Prolog² treats constants (`'hello'`) and strings (`"hello"`) as distinct
//! cell types that share the same underlying text.  This module provides
//! predicates for inspecting, converting, and manipulating both.
//!
//! Constants are interned symbols (`Con`); strings are heap-indexed
//! string literals (`Stri`).  Most predicates accept either type for
//! input arguments, always producing the "natural" output type for the
//! predicate (e.g. `atom_concat` always produces a constant, `string_concat`
//! always produces a string).

use crate::app::{AppState, SymbolDB};
use crate::term_utils::*;

use super::{utils::*, FnChoice, PredReturn, PredicateModule};
use crate::bindings::VarBind::Addr;
use crate::{
    heap::{flt_cell, flt_value, int_value, Cell, Heap, QueryHeap, Tag::*},
    hypothesis::ActiveHypothesis,
};
use fsize::fsize;

// ── Internal helpers ──────────────────────────────────────────────────────────

/// Parse a string as `Int` (tried first) or `Flt`, push the result, and
/// return its address, or `None` if the text is not a valid number.
fn parse_and_push_number(heap: &mut QueryHeap, s: &str) -> Option<usize> {
    if let Ok(n) = s.parse::<isize>() {
        Some(push_int(heap, n))
    } else if let Ok(f) = s.parse::<fsize>() {
        Some(push_float(heap, f))
    } else {
        None
    }
}

/// Format a numeric heap cell as a `String`, or `None` for non-numeric cells.
fn number_to_string(heap: &QueryHeap, addr: usize) -> Option<String> {
    match resolve_to_cell(heap, addr) {
        (Int, v) => Some(int_value(v).to_string()),
        (Flt, v) => Some(flt_value(v).to_string()),
        _ => None,
    }
}

// ── Conversion predicates ─────────────────────────────────────────────────────

/// `atom_string/2`: convert between a constant and a string.
///
/// Modes:
/// - `atom_string(+Const, -String)` — produce the string form.
/// - `atom_string(-Const, +String)` — produce the constant form.
/// - `atom_string(+Const, +String)` — check that their texts are identical.
pub fn atom_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let (con_cell, _) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 0));
    let (stri_cell, _) = resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1));
    match (con_cell, stri_cell) {
        ((Con, id), (Stri, idx)) => (const_string(id, symbols) == symbols.get_string(idx)).into(),
        ((Con, id), (Var, var_id)) => {
            let result = push_string(heap, &const_string(id, symbols), symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        ((Var, var_id), (Stri, idx)) => {
            let result = push_const(heap, symbols.get_string(idx), symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        _ => PredReturn::False,
    }
}

/// `atom_number/2`: convert between a constant and a number.
///
/// Modes:
/// - `atom_number(+Const, -Number)` — parse the constant's text as a number.
/// - `atom_number(-Const, +Number)` — format the number as a constant.
/// - `atom_number(+Const, +Number)` — check consistency.
pub fn atom_number_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let const_a = goal_arg(heap, goal, 0);
    let num_a = goal_arg(heap, goal, 1);
    match (resolve_to_cell(heap, const_a), resolve_to_cell(heap, num_a)) {
        ((Con, id), (Var, var_id)) => {
            let text = const_string(id, symbols);
            match parse_and_push_number(heap, &text) {
                Some(result) => {
                    heap.bind(var_id, Addr(result));
                    [var_id].into()
                }
                None => PredReturn::False,
            }
        }
        ((Var, var_id), (Int, _) | (Flt, _)) => {
            let text = number_to_string(heap, num_a).unwrap();
            let result = push_const(heap, &text, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        ((Con, id), (Int, v)) => {
            let text = const_string(id, symbols);
            text.parse::<isize>()
                .map_or(PredReturn::False, |n| (n == int_value(v)).into())
        }
        ((Con, id), (Flt, v)) => {
            let text = const_string(id, symbols);
            text.parse::<fsize>()
                .map_or(PredReturn::False, |f| (flt_cell(f).1 == v).into())
        }
        _ => PredReturn::False,
    }
}

/// `number_string/2`: convert between a number and a string.
///
/// Modes:
/// - `number_string(+Number, -String)` — format the number as a string.
/// - `number_string(-Number, +String)` — parse the string as a number.
/// - `number_string(+Number, +String)` — check consistency.
pub fn number_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let num_a = goal_arg(heap, goal, 0);
    let str_a = goal_arg(heap, goal, 1);
    match (resolve_to_cell(heap, num_a), resolve_to_cell(heap, str_a)) {
        ((Int, _) | (Flt, _), (Var, var_id)) => {
            let text = number_to_string(heap, num_a).unwrap();
            let result = push_string(heap, &text, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        ((Var, var_id), (Stri, idx)) => {
            let text = symbols.get_string(idx);
            match parse_and_push_number(heap, text) {
                Some(result) => {
                    heap.bind(var_id, Addr(result));
                    [var_id].into()
                }
                None => PredReturn::False,
            }
        }
        ((Int, v), (Stri, idx)) => {
            let text = symbols.get_string(idx);
            text.parse::<isize>()
                .map_or(PredReturn::False, |n| (n == int_value(v)).into())
        }
        ((Flt, v), (Stri, idx)) => {
            let text = symbols.get_string(idx);
            text.parse::<fsize>()
                .map_or(PredReturn::False, |f| (flt_cell(f).1 == v).into())
        }
        _ => PredReturn::False,
    }
}

/// `term_string/2`: convert any ground term to its Prolog text representation.
///
/// Only `term_string(+Term, -String)` is supported.
pub fn term_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let term_a = goal_arg(heap, goal, 0);
    let str_a = goal_arg(heap, goal, 1);
    let (Var, var_id) = resolve_to_cell(heap, str_a) else {
        return false.into();
    };
    let text = heap.term_string(term_a, symbols);
    let result = push_string(heap, &text, symbols);
    heap.bind(var_id, Addr(result));
    [var_id].into()
}

/// `char_code/2`: bidirectional conversion between a single-character constant
/// and its Unicode code point (an integer).
///
/// Modes:
/// - `char_code(+Char, -Code)`
/// - `char_code(-Char, +Code)`
/// - `char_code(+Char, +Code)` — check
pub fn char_code_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    let char_a = goal_arg(heap, goal, 0);
    let code_a = goal_arg(heap, goal, 1);

    fn single_char(heap: &QueryHeap, addr: usize, symbols: &SymbolDB) -> Option<char> {
        let (Con, id) = resolve_to_cell(heap, addr) else {
            return None;
        };
        let name = const_string(id, symbols);
        let mut iter = name.chars();
        match (iter.next(), iter.next()) {
            (Some(c), None) => Some(c),
            _ => None,
        }
    }

    match (resolve_to_cell(heap, char_a), resolve_to_cell(heap, code_a)) {
        ((Con, _), (Var, var_id)) => match single_char(heap, char_a, symbols) {
            Some(c) => {
                let int_addr = push_int(heap, c as isize);
                heap.bind(var_id, Addr(int_addr));
                [var_id].into()
            }
            None => PredReturn::False,
        },
        ((Var, var_id), (Int, v)) => match char::from_u32(v as u32) {
            Some(c) => {
                let result = push_const(heap, &c.to_string(), symbols);
                heap.bind(var_id, Addr(result));
                [var_id].into()
            }
            None => PredReturn::False,
        },
        ((Con, _), (Int, v)) => match single_char(heap, char_a, symbols) {
            Some(c) => (c as usize == v).into(),
            None => PredReturn::False,
        },
        _ => PredReturn::False,
    }
}

// ── Length predicates ─────────────────────────────────────────────────────────

/// `atom_length/2`: length (in characters) of a constant's name.
pub fn atom_length_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    length_impl(heap, goal, |cell| matches!(cell, (Con, _)), symbols)
}

/// `string_length/2`: length (in characters) of a string.
pub fn string_length_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    length_impl(heap, goal, |cell| matches!(cell, (Stri, _)), symbols)
}

/// Shared logic for `atom_length` / `string_length`.
///
/// `accepts` keeps each predicate to its own representation: `atom_length`
/// rejects a string and vice versa, even though both are readable as text.
fn length_impl(
    heap: &mut QueryHeap,
    goal: usize,
    accepts: fn(Cell) -> bool,
    symbols: &SymbolDB,
) -> PredReturn {
    let text_arg = goal_arg(heap, goal, 0);
    if !accepts(resolve_to_cell(heap, text_arg)) {
        return PredReturn::False;
    }
    let Some(text) = read_text(heap, text_arg, symbols) else {
        return PredReturn::False;
    };
    unify_with_int(heap, goal_arg(heap, goal, 1), text.chars().count() as isize)
}

// ── Concatenation predicates ──────────────────────────────────────────────────

/// Shared logic for `atom_concat` / `string_concat`.
fn concat_impl(
    heap: &mut QueryHeap,
    goal: usize,
    make_result: fn(&mut QueryHeap, &str, &SymbolDB) -> usize,
    symbols: &SymbolDB,
) -> PredReturn {
    let a = goal_arg(heap, goal, 0);
    let b = goal_arg(heap, goal, 1);
    let c = goal_arg(heap, goal, 2);

    let (a_text, b_text, c_text) = (
        read_text(heap, a, symbols),
        read_text(heap, b, symbols),
        read_text(heap, c, symbols),
    );

    match (a_text, b_text, c_text) {
        (Some(at), Some(bt), None) => {
            let (Var, var_id) = resolve_to_cell(heap, c) else {
                return false.into();
            };
            let result = make_result(heap, &format!("{at}{bt}"), symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        (Some(at), Some(bt), Some(ct)) => (format!("{at}{bt}").as_str() == ct.as_ref()).into(),
        (Some(at), None, Some(ct)) => {
            let (Var, var_id) = resolve_to_cell(heap, b) else {
                return false.into();
            };
            match ct.strip_prefix(at.as_ref()) {
                Some(suffix) => {
                    let result = make_result(heap, suffix, symbols);
                    heap.bind(var_id, Addr(result));
                    [var_id].into()
                }
                None => PredReturn::False,
            }
        }
        (None, Some(bt), Some(ct)) => {
            let (Var, var_id) = resolve_to_cell(heap, a) else {
                return false.into();
            };
            match ct.strip_suffix(bt.as_ref()) {
                Some(prefix) => {
                    let result = make_result(heap, prefix, symbols);
                    heap.bind(var_id, Addr(result));
                    [var_id].into()
                }
                None => PredReturn::False,
            }
        }
        _ => PredReturn::False,
    }
}

/// `atom_concat/3`: concatenate or split constants.
pub fn atom_concat_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    concat_impl(heap, goal, push_const, symbols)
}

/// `string_concat/3`: concatenate or split strings.
pub fn string_concat_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    concat_impl(heap, goal, push_string, symbols)
}

// ── Case-conversion predicates ────────────────────────────────────────────────

fn upcase_impl(
    heap: &mut QueryHeap,
    goal: usize,
    string_mode: bool,
    symbols: &SymbolDB,
) -> PredReturn {
    let in_a = goal_arg(heap, goal, 0);
    let out_a = goal_arg(heap, goal, 1);
    let Some(text) = read_text(heap, in_a, symbols) else {
        return false.into();
    };
    let upper = text.to_uppercase();
    match resolve_to_cell(heap, out_a) {
        (Var, var_id) => {
            let result = if string_mode {
                push_string(heap, &upper, symbols)
            } else {
                push_const(heap, &upper, symbols)
            };
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        _ => read_text(heap, out_a, symbols).map_or(PredReturn::False, |existing| {
            (existing.as_ref() == upper.as_str()).into()
        }),
    }
}

fn downcase_impl(
    heap: &mut QueryHeap,
    goal: usize,
    string_mode: bool,
    symbols: &SymbolDB,
) -> PredReturn {
    let in_a = goal_arg(heap, goal, 0);
    let out_a = goal_arg(heap, goal, 1);
    let Some(text) = read_text(heap, in_a, symbols) else {
        return false.into();
    };
    let lower = text.to_lowercase();
    match resolve_to_cell(heap, out_a) {
        (Var, var_id) => {
            let result = if string_mode {
                push_string(heap, &lower, symbols)
            } else {
                push_const(heap, &lower, symbols)
            };
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        _ => read_text(heap, out_a, symbols).map_or(PredReturn::False, |existing| {
            (existing.as_ref() == lower.as_str()).into()
        }),
    }
}

/// `upcase_atom/2`: convert a constant to upper case.
pub fn upcase_atom_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    upcase_impl(heap, goal, false, symbols)
}

/// `downcase_atom/2`: convert a constant to lower case.
pub fn downcase_atom_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    downcase_impl(heap, goal, false, symbols)
}

/// `upcase_string/2`: convert a string to upper case.
pub fn upcase_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    upcase_impl(heap, goal, true, symbols)
}

/// `downcase_string/2`: convert a string to lower case.
pub fn downcase_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    downcase_impl(heap, goal, true, symbols)
}

// ── Character-list predicates ─────────────────────────────────────────────────

/// Shared logic for `atom_chars` / `string_chars`.
fn chars_impl(
    heap: &mut QueryHeap,
    goal: usize,
    make_result: fn(&mut QueryHeap, &str, &SymbolDB) -> usize,
    symbols: &SymbolDB,
) -> PredReturn {
    let text_a = goal_arg(heap, goal, 0);
    let ((list_tag, list_value), list_addr) =
        resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1));

    match (read_text(heap, text_a, symbols), list_tag) {
        (Some(text), Var) => {
            let var_id = list_value;
            let cells: Vec<Cell> = text
                .chars()
                .map(|c| (Con, symbols.set_const(c.to_string())))
                .collect();
            let result = build_list(heap, &cells, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        (None, Lis) => {
            let (Var, var_id) = resolve_to_cell(heap, text_a) else {
                return false.into();
            };
            let Some(addrs) = read_list_addrs(heap, list_addr) else {
                return false.into();
            };
            let mut buf = String::new();
            for (tag, v) in addrs.into_iter().map(|addr| resolve_to_cell(heap, addr)) {
                let Con = tag else {
                    return false.into();
                };
                let name = const_string(v, symbols);
                let mut iter = name.chars();
                match (iter.next(), iter.next()) {
                    (Some(c), None) => buf.push(c),
                    _ => return false.into(),
                }
            }
            let result = make_result(heap, &buf, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        (Some(text), Lis) => {
            let Some(addrs) = read_list_addrs(heap, list_addr) else {
                return false.into();
            };
            let chars: Vec<char> = text.chars().collect();
            if chars.len() != addrs.len() {
                return false.into();
            }
            for (c, (tag, v)) in chars
                .into_iter()
                .zip(addrs.into_iter().map(|addr| resolve_to_cell(heap, addr)))
            {
                let Con = tag else {
                    return false.into();
                };
                let name = const_string(v, symbols);
                let mut iter = name.chars();
                match (iter.next(), iter.next()) {
                    (Some(c2), None) if c2 == c => {}
                    _ => return false.into(),
                }
            }
            PredReturn::True
        }
        _ => PredReturn::False,
    }
}

/// `atom_chars/2`: convert between a constant and a list of single-character constants.
pub fn atom_chars_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    chars_impl(heap, goal, push_const, symbols)
}

/// `string_chars/2`: convert between a string and a list of single-character constants.
pub fn string_chars_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    chars_impl(heap, goal, push_string, symbols)
}

/// Shared logic for `atom_codes` / `string_codes`.
fn codes_impl(
    heap: &mut QueryHeap,
    goal: usize,
    make_result: fn(&mut QueryHeap, &str, &SymbolDB) -> usize,
    symbols: &SymbolDB,
) -> PredReturn {
    let text_a = goal_arg(heap, goal, 0);
    let ((list_tag, list_value), list_addr) =
        resolve_to_cell_and_addr(heap, goal_arg(heap, goal, 1));

    match (read_text(heap, text_a, symbols), list_tag) {
        (Some(text), Var) => {
            let var_id = list_value;
            let cells: Vec<Cell> = text.chars().map(|c| (Int, c as usize)).collect();
            let result = build_list(heap, &cells, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        (None, Lis) => {
            let (Var, var_id) = resolve_to_cell(heap, text_a) else {
                return false.into();
            };
            let Some(addrs) = read_list_addrs(heap, list_addr) else {
                return false.into();
            };
            let mut buf = String::new();
            for (tag, v) in addrs.into_iter().map(|addr| resolve_to_cell(heap, addr)) {
                let Int = tag else {
                    return false.into();
                };
                match char::from_u32(v as u32) {
                    Some(c) => buf.push(c),
                    None => return false.into(),
                }
            }
            let result = make_result(heap, &buf, symbols);
            heap.bind(var_id, Addr(result));
            [var_id].into()
        }
        (Some(text), Lis) => {
            let Some(addrs) = read_list_addrs(heap, list_addr) else {
                return false.into();
            };
            let chars: Vec<char> = text.chars().collect();
            if chars.len() != addrs.len() {
                return false.into();
            }
            for (c, (tag, v)) in chars
                .into_iter()
                .zip(addrs.into_iter().map(|addr| resolve_to_cell(heap, addr)))
            {
                let Int = tag else {
                    return false.into();
                };
                if c as usize != v {
                    return false.into();
                }
            }
            PredReturn::True
        }
        _ => PredReturn::False,
    }
}

/// `atom_codes/2`: convert between a constant and a list of Unicode code points.
pub fn atom_codes_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    codes_impl(heap, goal, push_const, symbols)
}

/// `string_codes/2`: convert between a string and a list of Unicode code points.
pub fn string_codes_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    let symbols = state.symbols;
    codes_impl(heap, goal, push_string, symbols)
}

// ── Substring predicates ──────────────────────────────────────────────────────

/// One of the position arguments of `sub_atom` / `sub_string`.
enum Position {
    Known(usize),
    /// An unbound variable, to bind to the position.
    Unbound(usize),
    /// `_`: any position, and nothing to bind.
    Any,
}

impl Position {
    /// `None` if the argument is neither a variable nor a non-negative
    /// integer, so cannot be a position.
    fn read(heap: &QueryHeap, addr: usize) -> Option<Self> {
        match resolve_to_cell(heap, addr) {
            (Int, value) => usize::try_from(int_value(value)).ok().map(Self::Known),
            (Var, var_id) => Some(Self::Unbound(var_id)),
            (AVar, _) => Some(Self::Any),
            _ => None,
        }
    }

    fn known(&self) -> Option<usize> {
        match self {
            Self::Known(value) => Some(*value),
            _ => None,
        }
    }

    fn allows(&self, value: usize) -> bool {
        self.known().is_none_or(|known| known == value)
    }
}

/// Add `var_id = value` to `bindings`. False if the variable is already
/// there with another value, as when one variable is given for two positions.
fn bind_position(bindings: &mut Vec<(usize, usize)>, var_id: usize, value: usize) -> bool {
    match bindings.iter().find(|(bound, _)| *bound == var_id) {
        Some((_, held)) => *held == value,
        None => {
            bindings.push((var_id, value));
            true
        }
    }
}

/// Shared logic for `sub_atom` / `sub_string`.
///
/// `Sub` is the `Length` characters of `Whole` that have `Before` characters
/// before them and `After` after. `Whole` has to be bound; any of the others
/// may be, and every way of filling in the rest is an alternative, earliest
/// and then shortest first.
fn sub_impl(
    heap: &mut QueryHeap,
    goal: usize,
    make_result: fn(&mut QueryHeap, &str, &SymbolDB) -> usize,
    symbols: &SymbolDB,
) -> PredReturn {
    let Some(whole) = read_text(heap, goal_arg(heap, goal, 0), symbols) else {
        return PredReturn::False;
    };
    let whole: Vec<char> = whole.chars().collect();
    let total = whole.len();

    let position = |n| Position::read(heap, goal_arg(heap, goal, n));
    let (Some(before), Some(length), Some(after)) = (position(1), position(2), position(3)) else {
        return PredReturn::False;
    };
    let sub_addr = goal_arg(heap, goal, 4);
    let sub_cell = resolve_to_cell(heap, sub_addr);
    let sub: Option<Vec<char>> = match sub_cell {
        (Var | AVar, _) => None,
        _ => match read_text(heap, sub_addr, symbols) {
            Some(text) => Some(text.chars().collect()),
            None => return PredReturn::False,
        },
    };

    // The length is fixed by `Sub`, by `Length`, or by the other two.
    let fixed_length = sub.as_ref().map(Vec::len).or(length.known());
    let starts = match (before.known(), fixed_length, after.known()) {
        (Some(start), _, _) => start..=start,
        (None, Some(len), Some(after)) => match total.checked_sub(len + after) {
            Some(start) => start..=start,
            None => return PredReturn::False,
        },
        _ => 0..=total,
    };

    let mut solutions = Vec::new();
    for start in starts.filter(|start| *start <= total) {
        let rest = total - start;
        let lengths = match (fixed_length, after.known()) {
            (Some(len), _) => len..=len,
            (None, Some(after)) if after <= rest => rest - after..=rest - after,
            (None, Some(_)) => continue,
            (None, None) => 0..=rest,
        };
        for len in lengths.filter(|len| *len <= rest) {
            let found = &whole[start..start + len];
            if length.allows(len)
                && after.allows(rest - len)
                && sub.as_ref().is_none_or(|sub| sub == found)
            {
                solutions.push((start, len));
            }
        }
    }

    let mut alternatives = Vec::new();
    // Last first: the alternatives are taken from the end.
    for (start, len) in solutions.into_iter().rev() {
        let mut positions = Vec::new();
        let consistent = [
            (&before, start),
            (&length, len),
            (&after, total - start - len),
        ]
        .into_iter()
        .all(|(position, value)| match position {
            Position::Unbound(var_id) => bind_position(&mut positions, *var_id, value),
            _ => true,
        });
        // `Sub` may be one of the position variables, which no text is.
        let sub_var = match sub_cell {
            (Var, var_id) if positions.iter().any(|(bound, _)| *bound == var_id) => continue,
            (Var, var_id) => Some(var_id),
            _ => None,
        };
        if !consistent {
            continue;
        }
        let mut bindings: FnChoice = positions
            .into_iter()
            .map(|(var_id, value)| (var_id, Addr(push_int(heap, value as isize))))
            .collect();
        if let Some(var_id) = sub_var {
            let text: String = whole[start..start + len].iter().collect();
            bindings.push((var_id, Addr(make_result(heap, &text, symbols))));
        }
        if bindings.is_empty() {
            // Nothing to bind, so one way of holding is as good as any.
            return PredReturn::True;
        }
        alternatives.push((bindings, Vec::new()));
    }

    if alternatives.is_empty() {
        PredReturn::False
    } else {
        PredReturn::Choices(alternatives)
    }
}

/// `sub_atom(+Whole, ?Before, ?Length, ?After, ?Sub)`: `Sub` is a part of
/// `Whole`, given as a constant. `Whole` has to be bound; every way of
/// filling in the rest is an alternative on backtracking.
pub fn sub_atom_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    sub_impl(heap, goal, push_const, state.symbols)
}

/// `sub_string(+Whole, ?Before, ?Length, ?After, ?Sub)`: `Sub` is a part of
/// `Whole`, given as a string. `Whole` has to be bound; every way of
/// filling in the rest is an alternative on backtracking.
pub fn sub_string_pred(
    heap: &mut QueryHeap,
    _: &ActiveHypothesis,
    goal: usize,
    state: AppState,
) -> PredReturn {
    sub_impl(heap, goal, push_string, state.symbols)
}

// ── Module registration ───────────────────────────────────────────────────────

pub static STRINGS: PredicateModule = (
    &[
        // Conversion
        ("atom_string", 2, atom_string_pred),
        ("atom_number", 2, atom_number_pred),
        ("number_string", 2, number_string_pred),
        ("term_string", 2, term_string_pred),
        ("char_code", 2, char_code_pred),
        // Length
        ("atom_length", 2, atom_length_pred),
        ("string_length", 2, string_length_pred),
        // Concatenation
        ("atom_concat", 3, atom_concat_pred),
        ("string_concat", 3, string_concat_pred),
        // Case
        ("upcase_atom", 2, upcase_atom_pred),
        ("downcase_atom", 2, downcase_atom_pred),
        ("upcase_string", 2, upcase_string_pred),
        ("downcase_string", 2, downcase_string_pred),
        // Character lists
        ("atom_chars", 2, atom_chars_pred),
        ("atom_codes", 2, atom_codes_pred),
        ("string_chars", 2, string_chars_pred),
        ("string_codes", 2, string_codes_pred),
        // Substring
        ("sub_atom", 5, sub_atom_pred),
        ("sub_string", 5, sub_string_pred),
    ],
    &[include_str!("../../builtins/strings.pl")],
);

// ── Tests ─────────────────────────────────────────────────────────────────────

#[cfg(test)]
#[path = "../../unit_tests/predicate_modules/strings.rs"]
mod tests;

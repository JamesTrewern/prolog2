//! The lexer: [`tokenise`] turns Prolog source text into a vector of tokens.
//!
//! It splits on delimiters, drops comments, and joins the pieces of strings,
//! decimal and negative numbers, multi-character symbols and empty brackets
//! into single tokens. Line breaks are kept as tokens so that `build_tree` can
//! report line numbers.

use super::ParserError;

const DELIMITERS: &[char] = &[
    '(', ')', ',', '.', ' ', '\r', '\n', '\t', '\\', ':', '-', '+', '/', '*', '=', '[', ']', '|',
    '>', '<', '{', '}',
];
const MULTI_CHAR_SYMBOLS: &[&str] = &[
    ":-", "==", "=\\=", "\\=", "=:=", "=~=", "**", "=<", ">=", "/*", "*/", "=..",
];

// --------------------------------------------------------------------------------------
// Tokenise File
// --------------------------------------------------------------------------------------

/// Join `open`, any whitespace and `close` into one token, such as `[]`.
/// Line breaks between them are kept, after it, so line counts hold.
fn form_empty_token(tokens: &mut Vec<String>, open: &str, close: &str) {
    let mut idx = 0;
    while tokens.len() > idx + 1 {
        if tokens[idx] == open {
            let mut close_idx = idx + 1;
            let mut new_lines = 0;
            loop {
                match tokens.get(close_idx).map_or("", String::as_str) {
                    " " | "\t" => close_idx += 1,
                    "\n" => {
                        new_lines += 1;
                        close_idx += 1;
                    }
                    token if token == close => {
                        tokens.drain(idx..close_idx + 1);
                        tokens.insert(idx, format!("{open}{close}"));
                        for _ in 0..new_lines {
                            tokens.insert(idx + 1, "\n".into());
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        idx += 1;
    }
}

fn walk_string(
    characters: &[char],
    mut idx: usize,
    mark: char,
) -> Result<(String, usize), ParserError> {
    // TODO: more complex escape character processing
    let mut str = vec![mark];
    while let Some(&c) = characters.get(idx) {
        match c {
            c if c == mark => {
                str.push(c);
                return Ok((str.iter().collect(), idx + 1));
            }
            '\\' => {
                match characters.get(idx + 1) {
                    Some('n') => str.push('\n'),
                    Some('t') => str.push('\t'),
                    Some('\\') => str.push('\\'),
                    Some('"') => str.push('"'),
                    Some('\'') => str.push('\''),
                    Some(_) => return Err(ParserError::InvalidEscapeSequence),
                    None => break,
                }
                idx += 2
            }
            _ => {
                str.push(c);
                idx += 1;
            }
        }
    }
    Err(ParserError::UnclosedStringLiteral { delimiter: mark })
}

fn walk_multi_line_comment(
    characters: &[char],
    mut idx: usize,
) -> Result<(usize, usize), ParserError> {
    let mut newlines = 0;
    while idx <= characters.len() - 2 {
        if characters[idx] == '\n' {
            newlines += 1
        }
        if characters[idx..idx + 2] == ['*', '/'] {
            return Ok((idx + 2, newlines));
        }
        idx += 1;
    }
    Err(ParserError::UnclosedComment)
}

fn walk_single_line_comment(characters: &[char], mut idx: usize) -> Result<usize, ()> {
    while let Some(&c) = characters.get(idx) {
        if c == '\n' {
            return Ok(idx + 1);
        }
        idx += 1;
    }
    Err(())
}

/* If two numerical tokens are split by a '.' char unify into one token
*/
fn join_decimal_nums(tokens: &mut Vec<String>) {
    let mut idx = 0;
    while tokens.len() > idx + 2 {
        idx += 1;
        if tokens[idx] == "."
            && tokens[idx - 1].chars().all(|c| c.is_numeric())
            && tokens[idx + 1].chars().all(|c| c.is_numeric())
        {
            let combined_value = [
                tokens[idx - 1].as_str(),
                tokens[idx].as_str(),
                tokens[idx + 1].as_str(),
            ]
            .concat();
            tokens.remove(idx + 1);
            tokens.remove(idx);
            tokens.remove(idx - 1);
            tokens.insert(idx - 1, combined_value);
        }
    }
}

/* If a substract sign is at the front of number unifiy into one token
*/
fn form_negative_nums(tokens: &mut Vec<String>) {
    let mut idx = 0;
    while tokens.len() > idx + 1 {
        if tokens[idx] == "-" && tokens[idx + 1].chars().all(|c| c.is_numeric() || c == '.') {
            let combined_value = [tokens[idx].as_str(), tokens[idx + 1].as_str()].concat();
            tokens.remove(idx + 1);
            tokens.remove(idx);
            tokens.insert(idx, combined_value);
        }
        idx += 1;
    }
}

fn form_multi_char_symbols(tokens: &mut Vec<String>) {
    let mut idx = 0;
    while idx + 1 < tokens.len() {
        if DELIMITERS.contains(&tokens[idx].chars().next().unwrap()) {
            for &symbol in MULTI_CHAR_SYMBOLS {
                if symbol.len() <= tokens.len() - idx
                    && symbol == tokens[idx..idx + symbol.len()].concat()
                {
                    tokens.drain(idx..idx + symbol.len());
                    tokens.insert(idx, symbol.into());
                }
            }
        }
        idx += 1;
    }
}

pub(crate) fn tokenise(text: impl AsRef<str>) -> Result<Vec<String>, ParserError> {
    let text = text.as_ref();
    let mut tokens = Vec::<String>::new();
    let mut last_i = 0;
    let characters: Vec<char> = text.chars().collect();
    let mut idx = 0;

    while idx < characters.len() {
        let c = characters[idx];
        match c {
            '\'' | '"' => {
                let (token, i2) = walk_string(&characters, idx + 1, c)?;
                tokens.push(token);
                idx = i2;
                last_i = idx;
            }
            '%' => match walk_single_line_comment(&characters, idx + 1) {
                Ok(i2) => {
                    idx = i2;
                    last_i = idx;
                    tokens.push("\n".into());
                }
                Err(_) => {
                    idx = characters.len();
                    last_i = idx;
                    break;
                }
            },
            '/' => {
                if characters.get(idx + 1) == Some(&'*') {
                    let (i2, newlines) = walk_multi_line_comment(&characters, idx + 1)?;
                    idx = i2;
                    last_i = idx;
                    for _ in 0..newlines {
                        tokens.push("\n".into());
                    }
                } else {
                    tokens.push(characters[last_i..idx].iter().collect());
                    tokens.push(c.into());
                    idx += 1;
                    last_i = idx;
                }
            }
            c if DELIMITERS.contains(&c) => {
                tokens.push(characters[last_i..idx].iter().collect());
                tokens.push(c.into());
                idx += 1;
                last_i = idx;
            }
            _ => idx += 1,
        }
    }
    tokens.push(characters[last_i..].iter().collect());
    tokens.retain(|token| !token.is_empty());
    form_multi_char_symbols(&mut tokens);
    join_decimal_nums(&mut tokens);
    form_negative_nums(&mut tokens);
    form_empty_token(&mut tokens, "[", "]");
    form_empty_token(&mut tokens, "{", "}");
    form_empty_token(&mut tokens, "(", ")");
    tokens.retain(|t1| !["\t", " ", "\r"].iter().any(|t2| t1 == t2));
    Ok(tokens)
}

#[cfg(test)]
#[path = "../../unit_tests/parser/tokeniser.rs"]
mod tests;

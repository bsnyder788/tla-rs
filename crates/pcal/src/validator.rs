//! Port of `pcal.Validator`: SANY's check whether a module's PlusCal
//! algorithm or its TLA+ translation changed since the last translation
//! (the checksums in the `\* BEGIN TRANSLATION (chksum(pcal) = ... )` line).
//!
//! The PlusCal parser and translator print their messages through
//! `ToolIO.out` exactly as in `pcal.trans` ("Labels added.", "Unrecoverable
//! error: ..."); [`validate_module`] returns them so that the caller can
//! print them where SANY's `ToolIO.out` goes.

use crate::ast::ast_string;
use crate::charreader::PcalCharReader;
use crate::debug::report_error_e;
use crate::expr::IntPair;
use crate::params::{self, g};
use crate::parse::{self, Parser};
use crate::trans::{
    checksum, checksum_lines, checksum_pattern, find_token_pair, index_of, remove_name_conflicts,
    remove_tabs, translate, FAIR,
};
use std::collections::BTreeSet;

/// `Validator.ValidationResult`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValidationResult {
    /// No PlusCal algorithm exists in the specification.
    NoPlusCalExists,
    /// No translation exists - but there is PlusCal in the specification.
    NoTranslationExists,
    NoTlaChecksumsExist,
    NoPcalChecksumsExist,
    TlaDivergenceExists,
    PcalDivergenceExists,
    /// An error was encountered while attempting to validate.
    ErrorEncountered,
    /// Everything checks out.
    NoDivergence,
}

/// The result of validating one module: the `ValidationResult`s and the
/// messages the PlusCal parser/translator printed to `ToolIO.out` meanwhile.
#[derive(Clone, Debug, Default)]
pub struct Validation {
    pub results: BTreeSet<ValidationResult>,
    pub messages: Vec<String>,
}

/// `Validator.validate(ParseUnit, BufferedReader)`: `file_lines` are the
/// lines of the module's file, `begin_line`..=`end_line` (1-based) the
/// extent of the module's syntax tree (its `----` and `====` lines).
///
/// The translator's global parameters are reset first (in Java they are the
/// defaults of a fresh JVM, `PcalParams`), and its messages are collected
/// instead of printed (see [`Validation::messages`]).
pub fn validate_module(file_lines: &[String], begin_line: usize, end_line: usize) -> Validation {
    let mut lines: Vec<String> = Vec::new();
    let mut seen_algo = false;
    // "algorithm" (BeginAlg without its "--"), found after the line's first char.
    let algo = &params::BEGIN_ALG[2..];
    for (i, line) in file_lines.iter().enumerate() {
        let cnt = i + 1; // Location is 1-indexed.
        if begin_line <= cnt && cnt <= end_line {
            if index_of(line, algo).is_some_and(|c| c > 0) {
                seen_algo = true;
            }
            lines.push(line.clone());
        } else if cnt >= end_line {
            break;
        }
    }
    if !seen_algo {
        // No "algorithm" string in the input => no PlusCal algorithm.
        return Validation {
            results: [ValidationResult::NoPlusCalExists].into_iter().collect(),
            messages: vec![],
        };
    }
    with_collected_messages(|| validate(&lines))
}

/// Runs `f` with the translator in tool mode and fresh parameters, returning
/// its results and the messages printed meanwhile.
fn with_collected_messages(f: impl FnOnce() -> BTreeSet<ValidationResult>) -> Validation {
    let saved = g(|g| {
        let saved = (g.tool_mode, std::mem::take(&mut g.messages));
        g.tool_mode = true;
        g.reset_params();
        saved
    });
    // A `PcalDebug.ReportBug` (Java `Error`) or runtime exception escaping
    // the translator: report the validation as failed.
    let results = match crate::debug::catch_runtime(f) {
        Ok(r) => r,
        Err(_) => [ValidationResult::ErrorEncountered].into_iter().collect(),
    };
    let messages = g(|g| {
        g.tool_mode = saved.0;
        std::mem::replace(&mut g.messages, saved.1)
    });
    Validation { results, messages }
}

/// `Validator.validate(List<String>)`: the module's lines.
pub fn validate(specification_text: &[String]) -> BTreeSet<ValidationResult> {
    let mut de_tabbed = remove_tabs(specification_text);
    let mut search_loc = IntPair::new(0, 0);
    let mut not_done = true;
    while not_done {
        match parse::find_token("PlusCal", &de_tabbed, &mut search_loc, "") {
            Err(_) => not_done = false, // The token "PlusCal" not found.
            Ok(()) => {
                let line = parse::goto_next_non_space(&de_tabbed, &mut search_loc);
                let cl: Vec<char> = line.chars().collect();
                let rest: String = cl[(search_loc.two as usize).min(cl.len())..]
                    .iter()
                    .collect();
                if rest.starts_with("options") && parse::next_non_id_char(&rest, 0) == 7 {
                    g(|g| g.options_in_file = true);
                    parse::process_options(&de_tabbed, &mut search_loc);
                    not_done = false;
                }
            }
        }
    }

    // Search for "--algorithm" or "--fair".
    let mut alg_line: usize = 0;
    let mut alg_col: i32 = -1;
    let mut found_begin = false;
    let mut found_fair_begin = false;
    while alg_line < de_tabbed.len() && !found_begin {
        let line = &de_tabbed[alg_line];
        // TLAConstants.MODULE_CLOSING_REGEX "^[=]+$"
        if !line.is_empty() && line.chars().all(|c| c == '=') {
            break;
        }
        if let Some(c) = index_of(line, params::BEGIN_ALG) {
            alg_col = (c + params::BEGIN_ALG.len()) as i32;
            found_begin = true;
        } else if let Some(c) = index_of(line, params::BEGIN_FAIR_ALG) {
            alg_col = (c + params::BEGIN_FAIR_ALG.len()) as i32;
            found_begin = true;
            found_fair_begin = true;
        } else {
            alg_line += 1;
        }
    }

    let mut res = BTreeSet::new();

    // TLA+ translation
    let translation_line = find_token_pair(
        &de_tabbed,
        0,
        params::BEGIN_XLATION1,
        params::BEGIN_XLATION2,
    );
    if translation_line == -1 {
        res.insert(ValidationResult::NoTranslationExists);
    }
    let end_translation_line = find_token_pair(
        &de_tabbed,
        translation_line + 1,
        params::END_XLATION1,
        params::END_XLATION2,
    );
    if end_translation_line == -1 {
        res.insert(ValidationResult::NoTranslationExists);
    }
    if translation_line == -1 && end_translation_line == -1 {
        return res;
    }

    // PlusCal algorithm
    if !found_begin {
        res.insert(ValidationResult::NoPlusCalExists);
    } else {
        // Get the PlusCal AST by parsing it.
        if let Err(e) = parse::uncomment(&mut de_tabbed, alg_line, alg_col as usize) {
            report_error_e(&e);
            return [ValidationResult::ErrorEncountered].into_iter().collect();
        }
        g(|g| {
            g.alg_column = alg_col;
            g.alg_line = alg_line as i32;
        });
        // Java: `ast` stays a bare `new AST()` (whose `toString()` is
        // `Object.toString()`, never a valid checksum input) when parsing
        // fails; the empty string stands in for it.
        let mut ast_text: Option<String> = None;
        let reader = PcalCharReader::new(
            &de_tabbed,
            alg_line as i32,
            alg_col,
            specification_text.len() as i32,
            0,
        );
        match Parser::new(reader).get_algorithm(found_fair_begin) {
            Err(e) => report_error_e(&e),
            Ok(ast) => {
                // `translate` mutates the AST (PcalTranslate.Explode), and
                // the checksum is computed afterwards, as in trans.java.
                match remove_name_conflicts(&ast).and_then(|mut st| translate(&ast, &mut st)) {
                    Ok(_) => {}
                    Err(e) => report_error_e(&e),
                }
                ast_text = Some(ast_string(&ast));
            }
        }

        // Compare the checksums unless none is given (or they are disabled).
        let line = &de_tabbed[translation_line.max(0) as usize];
        match checksum_pattern().captures(line) {
            Some(m) => {
                if let Some(pcal) = m.name("pcalchecksum") {
                    // Java: `foundFairBegin ? FAIR : "" + ast.toString()`.
                    let chksum_pcal_ast = if found_fair_begin {
                        checksum(FAIR)
                    } else {
                        checksum(ast_text.as_deref().unwrap_or(""))
                    };
                    if pcal.as_str() != chksum_pcal_ast {
                        // Mismatch between the PlusCal algorithm and its checksum.
                        res.insert(ValidationResult::PcalDivergenceExists);
                    }
                }
                if let Some(tla) = m.name("tlachecksum") {
                    let from = (translation_line + 1) as usize;
                    let to = (end_translation_line.max(0) as usize).max(from);
                    let chksum_tla = checksum_lines(&specification_text[from..to]);
                    if tla.as_str() != chksum_tla {
                        // Mismatch between the TLA+ translation and its checksum.
                        res.insert(ValidationResult::TlaDivergenceExists);
                    }
                }
            }
            None => {
                res.insert(ValidationResult::NoPcalChecksumsExist);
            }
        }
    }
    if res.is_empty() {
        [ValidationResult::NoDivergence].into_iter().collect()
    } else {
        res
    }
}

/// `Validator.validate(ParseUnit, InputStream)` as the formatter's
/// `SANYWrapper` uses it: `text` is the whole file, the module spans lines
/// `begin_line..=end_line` (1-based, the location of the parse tree). Unlike
/// [`validate_module`] the translator keeps its current parameters and its
/// messages (`Labels added.`, ...) go to stdout, as in the formatter's JVM.
pub fn validate_file(text: &str, begin_line: i32, end_line: i32) -> Vec<ValidationResult> {
    let mut lines: Vec<String> = vec![];
    let mut seen_algo = false;
    let algo = &params::BEGIN_ALG[2..];
    // BufferedReader.readLine: \n, \r or \r\n terminate a line; `cnt` is
    // 1-based like the location.
    for (cnt, line) in (1..).zip(read_lines(text)) {
        if begin_line <= cnt && cnt <= end_line {
            if index_of(&line, algo).is_some_and(|i| i > 0) {
                seen_algo = true;
            }
            lines.push(line);
        } else if cnt >= end_line {
            break;
        }
    }
    if !seen_algo {
        return vec![ValidationResult::NoPlusCalExists];
    }
    validate(&lines).into_iter().collect()
}

/// `BufferedReader.readLine` over `text`.
fn read_lines(text: &str) -> Vec<String> {
    let mut v = vec![];
    let mut cur = String::new();
    let mut it = text.chars().peekable();
    let mut any = false;
    while let Some(c) = it.next() {
        any = true;
        match c {
            '\n' => {
                v.push(std::mem::take(&mut cur));
                any = false;
            }
            '\r' => {
                if it.peek() == Some(&'\n') {
                    it.next();
                }
                v.push(std::mem::take(&mut cur));
                any = false;
            }
            c => cur.push(c),
        }
    }
    if any {
        v.push(cur);
    }
    v
}

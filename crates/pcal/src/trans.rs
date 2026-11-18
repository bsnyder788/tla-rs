//! Port of `pcal.trans` (the command-line driver) and the checksum parts of
//! `pcal.Validator`.

use crate::ast::{ast_string, Node};
use crate::charreader::PcalCharReader;
use crate::debug::{self, report_error, report_error_e, report_info, PcalError};
use crate::expr::IntPair;
use crate::params::{self, g};
use crate::parse::{self, Parser};
use crate::symtab::PcalSymTab;
use regex::Regex;
use std::path::Path;
use std::sync::OnceLock;

pub const STATUS_OK: i32 = 1;
pub const STATUS_EXIT_WITHOUT_ERROR: i32 = 0;
pub const STATUS_EXIT_WITH_ERRORS: i32 = -1;

fn pcal_translation_comment_line_prefix() -> String {
    format!("\\* {} {}", params::BEGIN_XLATION1, params::BEGIN_XLATION2)
}
fn tla_translation_comment_line_prefix() -> String {
    format!("\\* {} {}", params::END_XLATION1, params::END_XLATION2)
}

// ---------------------------------------------------------------------------
// Validator (checksums)
// ---------------------------------------------------------------------------

pub const FAIR: &str = "fair";

pub fn checksum_template(pcal: &str, tla: &str) -> String {
    format!(
        "(chksum(pcal) = \"{}\" /\\ chksum(tla) = \"{}\")",
        pcal, tla
    )
}

/// `Validator.CHECKSUM_PATTERN`
pub fn checksum_pattern() -> &'static Regex {
    static P: OnceLock<Regex> = OnceLock::new();
    P.get_or_init(|| {
        let s = r"[ \t\n\x0B\x0C\r]";
        let re = format!(
            r#"\\\* BEGIN TRANSLATION{s}+\({s}*((?i-u:ch(ec)?ksum\(p(lus)?cal\))){s}*(={s}*"(?P<pcalchecksum>[0-9A-Fa-f]*)"|\\in{s}*STRING){s}*/\\{s}*((?i-u:ch(ec)?ksum\(tla\+?\))){s}*(={s}*"(?P<tlachecksum>[0-9A-Fa-f]*)"|\\in{s}*STRING){s}*\)"#,
            s = s
        );
        Regex::new(&re).expect("checksum regex")
    })
}

fn crc32(data: &[u8]) -> u32 {
    static TABLE: OnceLock<[u32; 256]> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut t = [0u32; 256];
        for (i, e) in t.iter_mut().enumerate() {
            let mut c = i as u32;
            for _ in 0..8 {
                c = if c & 1 != 0 {
                    0xEDB8_8320 ^ (c >> 1)
                } else {
                    c >> 1
                };
            }
            *e = c;
        }
        t
    });
    let mut crc = 0xFFFF_FFFFu32;
    for b in data {
        crc = table[((crc ^ *b as u32) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc ^ 0xFFFF_FFFF
}

/// `Validator.checksum(String)`: CRC32 as `Long.toHexString`.
pub fn checksum(s: &str) -> String {
    format!("{:x}", crc32(s.as_bytes()))
}

/// `Validator.checksum(Vector<String>)`
pub fn checksum_lines(lines: &[String]) -> String {
    checksum(&lines.concat())
}

// ---------------------------------------------------------------------------
// trans
// ---------------------------------------------------------------------------

/// `trans.runMe`. In tool mode (`ToolIO.TOOL`) messages are collected in
/// the globals instead of being printed and no exit happens.
pub fn run_me(args: &[String]) -> i32 {
    let tool = g(|g| g.tool_mode);
    if !tool {
        report_info(&format!(
            "pcal.trans Version {} of {}",
            params::VERSION,
            params::MOD_DATE
        ));
    }
    g(|g| g.reset_params());
    let status = parse_and_process_arguments(args);
    if status != STATUS_OK {
        return status;
    }
    let input_file = g(|g| g.tla_input_file.clone());
    let tla_name = format!("{}.tla", input_file);
    let input_vec = match file_to_string_vector(&tla_name) {
        Ok(v) => v,
        Err(e) => {
            report_error_e(&e);
            return STATUS_EXIT_WITH_ERRORS;
        }
    };
    let output_vec = match perform_translation(&input_vec) {
        Some(v) => v,
        None => return STATUS_EXIT_WITH_ERRORS,
    };
    if !g(|g| g.no_old) {
        let old = format!("{}.old", input_file);
        if Path::new(&old).exists() {
            let _ = std::fs::remove_file(&old);
        }
        let _ = std::fs::rename(&tla_name, &old);
    }
    if let Err(e) = write_string_vector_to_file(&output_vec, &tla_name) {
        report_error_e(&e);
        return STATUS_EXIT_WITH_ERRORS;
    }
    report_info(&format!("New file {} written.", tla_name));

    let cfg_name = format!("{}.cfg", input_file);
    let cfg_path = Path::new(&cfg_name);
    let mut write_cfg = !g(|g| g.nocfg);
    let mut cfg: Vec<String> = Vec::new();
    if write_cfg && cfg_path.exists() {
        if std::fs::File::open(cfg_path).is_ok() {
            match file_to_string_vector(&cfg_name) {
                Ok(v) => cfg = v,
                Err(e) => {
                    report_error_e(&e);
                    return STATUS_EXIT_WITH_ERRORS;
                }
            }
        } else {
            write_cfg = false;
            report_info(&format!(
                "File {}.cfg is read only, new version not written.",
                input_file
            ));
        }
    } else {
        cfg.push(params::CFG_FILE_DELIMITER.to_string());
    }
    if write_cfg {
        let mut j = 0;
        let mut done = false;
        while !done && cfg.len() > j {
            if !cfg[j].contains(params::CFG_FILE_DELIMITER) {
                j += 1;
            } else {
                done = true;
            }
        }
        if done {
            cfg.drain(0..j);
        } else {
            cfg.insert(0, params::CFG_FILE_DELIMITER.to_string());
        }
        let (tlc_translation, hdi, check_termination) = g(|g| {
            (
                g.tlc_translation(),
                g.has_default_initialization,
                g.check_termination,
            )
        });
        if tlc_translation || hdi {
            cfg.insert(0, "CONSTANT defaultInitValue = defaultInitValue".into());
        }
        if check_termination {
            cfg.insert(0, "PROPERTY Termination".into());
        }
        let mut has_spec = false;
        for line in &cfg {
            if let Some(si) = line.find("SPECIFICATION") {
                match line.find("\\*") {
                    None => {
                        has_spec = true;
                        break;
                    }
                    Some(ci) if ci > si => {
                        has_spec = true;
                        break;
                    }
                    _ => {}
                }
            }
        }
        if has_spec {
            report_info(&format!(
                "File {}.cfg already contains SPECIFICATION statement,\n   so new one not written.",
                input_file
            ));
        } else {
            cfg.insert(0, "SPECIFICATION Spec".into());
        }
        if let Err(e) = write_string_vector_to_file(&cfg, &cfg_name) {
            report_error_e(&e);
            return STATUS_EXIT_WITH_ERRORS;
        }
        report_info(&format!("New file {} written.", cfg_name));
    }
    STATUS_EXIT_WITHOUT_ERROR
}

/// Java `String.indexOf` returning a char (code point) index.
pub(crate) fn index_of(s: &str, pat: &str) -> Option<usize> {
    s.find(pat).map(|b| s[..b].chars().count())
}

/// `trans.performTranslation`
pub fn perform_translation(specification_text: &[String]) -> Option<Vec<String>> {
    let mut untab = remove_tabs(specification_text);
    let mut search_loc = IntPair::new(0, 0);
    let mut not_done = true;
    while not_done {
        match parse::find_token("PlusCal", &untab, &mut search_loc, "") {
            Err(_) => not_done = false,
            Ok(()) => {
                let line = parse::goto_next_non_space(&untab, &mut search_loc);
                let cl: Vec<char> = line.chars().collect();
                let rest: String = cl[(search_loc.two as usize).min(cl.len())..]
                    .iter()
                    .collect();
                if rest.starts_with("options") && parse::next_non_id_char(&rest, 0) == 7 {
                    g(|g| g.options_in_file = true);
                    parse::process_options(&untab, &mut search_loc);
                    not_done = false;
                }
            }
        }
    }
    let mut output: Vec<String> = specification_text.to_vec();
    let mut translation_line =
        find_token_pair(&untab, 0, params::BEGIN_XLATION1, params::BEGIN_XLATION2);
    if translation_line != -1 {
        let end_translation_line = find_token_pair(
            &untab,
            translation_line + 1,
            params::END_XLATION1,
            params::END_XLATION2,
        );
        if end_translation_line == -1 {
            report_error(&format!(
                "No line containing `{} {}",
                params::END_XLATION1,
                params::END_XLATION2
            ));
            return None;
        }
        let mut etl = end_translation_line - 1;
        while translation_line < etl {
            output.remove(etl as usize);
            untab.remove(etl as usize);
            etl -= 1;
        }
    }
    let mut alg_line: usize = 0;
    let mut alg_col: i32 = -1;
    let mut found_begin = false;
    let mut found_fair_begin = false;
    while alg_line < untab.len() && !found_begin {
        let line = &untab[alg_line];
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
    if !found_begin {
        report_error(&format!(
            "Beginning of algorithm string {} not found.",
            params::BEGIN_ALG
        ));
        return None;
    }
    g(|g| {
        g.alg_column = alg_col;
        g.alg_line = alg_line as i32;
    });
    if translation_line == -1 {
        let mut depth = 1;
        let mut ec_line = alg_line;
        let mut ec_col = alg_col as usize;
        let mut not_found = true;
        while not_found && ec_line < untab.len() {
            let line: Vec<char> = untab[ec_line].chars().collect();
            while not_found && ec_col + 1 < line.len() {
                let ch = line[ec_col];
                let ch2 = line[ec_col + 1];
                if ch == '(' && ch2 == '*' {
                    depth += 1;
                    ec_col += 2;
                } else if ch == '*' && ch2 == ')' {
                    depth -= 1;
                    ec_col += 2;
                    if depth == 0 {
                        not_found = false;
                    }
                } else {
                    ec_col += 1;
                }
            }
            if not_found {
                ec_line += 1;
                ec_col = 0;
            }
        }
        if not_found {
            report_error("Algorithm not in properly terminated comment");
            return None;
        }
        let cl: Vec<char> = untab[ec_line].chars().collect();
        let end_stuff: String = cl[ec_col.min(cl.len())..].iter().collect::<String>();
        let end_stuff = java_trim(&end_stuff);
        if !end_stuff.is_empty() && !end_stuff.starts_with("\\*") {
            report_error(
                "Text on same line following `*)' that ends the \n   comment containing the algorithm.",
            );
            return None;
        }
        output.insert(
            ec_line + 1,
            format!(
                "{} {}",
                pcal_translation_comment_line_prefix(),
                checksum_template("ffffffff", "ffffffff")
            ),
        );
        untab.insert(ec_line + 1, pcal_translation_comment_line_prefix());
        output.insert(
            ec_line + 2,
            format!("{} ", tla_translation_comment_line_prefix()),
        );
        untab.insert(ec_line + 2, tla_translation_comment_line_prefix());
        translation_line = ec_line as i32 + 1;
    }
    let tla_start_line = translation_line + 1;
    if let Err(e) = parse::uncomment(&mut untab, alg_line, alg_col as usize) {
        report_error_e(&e);
        return None;
    }
    let reader = PcalCharReader::new(&untab, alg_line as i32, alg_col, output.len() as i32, 0);
    let mut parser = Parser::new(reader);
    let ast = match parser.get_algorithm(found_fair_begin) {
        Ok(a) => a,
        Err(e) => {
            report_error_e(&e);
            return None;
        }
    };
    report_info("Parsing completed.");
    if g(|g| g.write_ast_flag) {
        write_ast(&ast);
        return None;
    }
    let mut st = match remove_name_conflicts(&ast) {
        Ok(st) => st,
        Err(e) => {
            report_error_e(&e);
            return None;
        }
    };
    let translation = if g(|g| g.tlc_translation()) {
        match tlc_translate(&ast) {
            Ok(t) => t,
            Err(e) => {
                report_error_e(&e);
                return None;
            }
        }
    } else {
        match translate(&ast, &mut st) {
            Ok(t) => t,
            Err(e) => {
                report_error_e(&e);
                return None;
            }
        }
    };
    let idx = (tla_start_line - 1) as usize;
    let line = output[idx].clone();
    if let Some(caps) = checksum_pattern().captures(&line) {
        let mut new_line = line.clone();
        if let Some(m) = caps.name("tlachecksum") {
            new_line = format!(
                "{}{}{}",
                &new_line[..m.start()],
                checksum_lines(&translation),
                &new_line[m.end()..]
            );
        }
        if let Some(m) = caps.name("pcalchecksum") {
            let ck = if found_fair_begin {
                checksum(FAIR)
            } else {
                checksum(&ast_string(&ast))
            };
            new_line = format!("{}{}{}", &new_line[..m.start()], ck, &new_line[m.end()..]);
        }
        output[idx] = new_line;
    }
    for (i, t) in translation.iter().enumerate() {
        output.insert(i + translation_line as usize + 1, t.clone());
    }
    report_info("Translation completed.");
    Some(output)
}

/// `PCalTLAGenerator.removeNameConflicts`
pub(crate) fn remove_name_conflicts(ast: &Node) -> Result<PcalSymTab, PcalError> {
    let mut st = PcalSymTab::new(ast).map_err(|e| e.msg_only())?;
    st.disambiguate();
    if !st.disambiguate_report.is_empty() {
        debug::report_warning("symbols were renamed.");
    }
    if !st.error_report.is_empty() {
        return Err(PcalError::new(st.error_report.clone()));
    }
    crate::fixids::fix(ast, &mut st).map_err(|e| e.msg_only())?;
    Ok(st)
}

/// `PCalTLAGenerator.translate`
pub(crate) fn translate(ast: &Node, st: &mut PcalSymTab) -> Result<Vec<String>, PcalError> {
    let report: Vec<String> = st.disambiguate_report.clone();
    let xast = crate::translate::Translator::explode(ast, st)?;
    let gen = crate::tlagen::PcalTLAGen::new(st);
    let result = gen.generate(&xast, &report)?;
    if g(|g| g.has_default_initialization) {
        st.check_for_default_init_value()
            .map_err(|e| e.msg_only())?;
    }
    Ok(result)
}

/// `trans.WriteAST`
fn write_ast(ast: &Node) -> bool {
    let fo = g(|g| g.fairness_option.clone());
    let ast_file = vec![
        "------ MODULE AST -------".to_string(),
        "EXTENDS TLC".to_string(),
        format!("fairness == \"{}\"", fo),
        " ".to_string(),
        "ast == ".to_string(),
        ast_string(ast),
        "==========================".to_string(),
    ];
    if let Err(e) = write_string_vector_to_file(&ast_file, "AST.tla") {
        report_error_e(&e);
        return false;
    }
    report_info("Wrote file AST.tla.");
    true
}

/// `trans.TLCTranslate`: the Java version runs `java tlc2.TLC` on a PlusCal
/// semantics spec; the resource specs are not shipped in tla2tools.jar, and
/// running Java TLC is out of scope for the port.
fn tlc_translate(ast: &Node) -> Result<Vec<String>, PcalError> {
    write_ast(ast);
    let (spec, spec2, spec_file) = g(|g| (g.spec_option, g.spec2_option, g.spec_file.clone()));
    if spec || spec2 {
        return Err(PcalError::new(format!(
            "Could not find resource file {}.tla.\n    There is probably something wrong with the way\n    the +cal translator is installed",
            spec_file
        )));
    }
    report_info("Running TLC2.");
    Err(PcalError::new("Error reading output of TLC"))
}

fn write_string_vector_to_file(input: &[String], file_name: &str) -> Result<(), PcalError> {
    let mut s = String::new();
    for l in input {
        s.push_str(l);
        s.push('\n');
    }
    std::fs::write(file_name, s)
        .map_err(|_| PcalError::new(format!("Could not write file {}", file_name)))
}

/// `Files.readAllLines` (UTF-8; lines end at `\n`, `\r` or `\r\n`).
fn file_to_string_vector(file_name: &str) -> Result<Vec<String>, PcalError> {
    let bytes = match std::fs::read(file_name) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(PcalError::new(format!(
                "Input file {} not found",
                file_name
            )))
        }
        Err(_) => return Err(PcalError::new(format!("Error reading file {}.", file_name))),
    };
    let s = match String::from_utf8(bytes) {
        Ok(s) => s,
        Err(_) => return Err(PcalError::new(format!("Error reading file {}.", file_name))),
    };
    Ok(read_lines(&s))
}

/// Java `BufferedReader.readLine` splitting.
pub fn read_lines(s: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut cur = String::new();
    let mut chars = s.chars().peekable();
    let mut pending = false;
    while let Some(c) = chars.next() {
        pending = true;
        match c {
            '\n' => {
                lines.push(std::mem::take(&mut cur));
                pending = false;
            }
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                lines.push(std::mem::take(&mut cur));
                pending = false;
            }
            _ => cur.push(c),
        }
    }
    if pending {
        lines.push(cur);
    }
    lines
}

/// Java `String.trim()`
fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// `trans.parseAndProcessArguments`
pub fn parse_and_process_arguments(args: &[String]) -> i32 {
    let in_file = g(|g| g.options_in_file);
    let not_in_file = !in_file;
    let mut first_fairness = in_file;
    let mut explicit_nof = false;
    let mut next_arg: usize = 0;
    if args.is_empty() {
        return command_line_error("No arguments specified");
    }
    let max_arg = args.len() - 1;
    if not_in_file && args[max_arg].starts_with('-') {
        return if output_help_message() {
            STATUS_EXIT_WITHOUT_ERROR
        } else {
            STATUS_EXIT_WITH_ERRORS
        };
    }
    let fairness_conflict =
        || command_line_error("Can only have one of -wf, -sf, -wfNext, and -nof options");
    while next_arg < max_arg {
        let option = args[next_arg].as_str();
        let opt = |name: &str| option == format!("-{}", name) || (in_file && option == name);
        if not_in_file && option == "-help" {
            return if output_help_message() {
                STATUS_EXIT_WITHOUT_ERROR
            } else {
                STATUS_EXIT_WITH_ERRORS
            };
        } else if not_in_file && option == "-writeAST" {
            g(|g| g.write_ast_flag = true);
            if check_for_conflicting_spec_options() {
                return STATUS_EXIT_WITH_ERRORS;
            }
        } else if opt("spec") || opt("myspec") {
            if opt("spec") {
                g(|g| g.spec_option = true);
            } else {
                g(|g| g.myspec_option = true);
            }
            if check_for_conflicting_spec_options() {
                return STATUS_EXIT_WITH_ERRORS;
            }
            next_arg += 1;
            if next_arg == max_arg {
                return command_line_error(if opt("spec") {
                    "Specification name must follow `-spec' option"
                } else {
                    "Specification name must follow `-myspec' option"
                });
            }
            let f = args[next_arg].clone();
            g(|g| g.spec_file = f);
        } else if not_in_file && (option == "-spec2" || option == "-myspec2") {
            if option == "-spec2" {
                g(|g| g.spec2_option = true);
            } else {
                g(|g| g.myspec2_option = true);
            }
            if check_for_conflicting_spec_options() {
                return STATUS_EXIT_WITH_ERRORS;
            }
            next_arg += 1;
            if next_arg == max_arg {
                return command_line_error(if option == "-spec2" {
                    "Specification name must follow `-spec' option"
                } else {
                    "Specification name must follow `-myspec' option"
                });
            }
            let f = args[next_arg].clone();
            g(|g| g.spec_file = f);
        } else if not_in_file && option == "-debug" {
            g(|g| g.debug = true);
        } else if not_in_file && option == "-unixEOL" {
            // line.separator is always "\n" in the port.
        } else if opt("termination") {
            g(|g| g.check_termination = true);
        } else if option == "-noold" {
            g(|g| g.no_old = true);
        } else if option == "-nocfg" {
            g(|g| g.nocfg = true);
        } else if opt("noDoneDisjunct") {
            g(|g| g.no_done_disjunct = true);
        } else if opt("wf") || opt("sf") || opt("wfNext") || opt("nof") {
            let val = if opt("wf") {
                "wf"
            } else if opt("sf") {
                "sf"
            } else if opt("wfNext") {
                "wfNext"
            } else {
                "nof"
            };
            if first_fairness {
                g(|g| g.fairness_option = String::new());
                first_fairness = false;
            }
            if !g(|g| g.fairness_option.is_empty()) {
                return fairness_conflict();
            }
            g(|g| g.fairness_option = val.into());
            if val == "nof" {
                explicit_nof = true;
            }
        } else if opt("label") {
            g(|g| g.label_flag = true);
        } else if not_in_file && option == "-reportLabels" {
            g(|g| {
                g.report_labels_flag = true;
                g.label_flag = true;
            });
        } else if opt("labelRoot") {
            next_arg += 1;
            if next_arg == max_arg {
                return command_line_error("Label root must follow `-labelRoot' option");
            }
            let root = args[next_arg].clone();
            if !is_valid_label_root(&root) {
                return command_line_error("Label root must be a valid PlusCal identifier (must start with a letter and contain only letters, numbers, and underscores)");
            }
            g(|g| g.label_root = root);
        } else if opt("version") {
            next_arg += 1;
            if next_arg == max_arg {
                return command_line_error("Version number must follow `-version' option");
            }
            if !params::process_version(&args[next_arg]) {
                return command_line_error("Bad version number");
            }
        } else if option == "-lineWidth" {
            next_arg += 1;
            let ok = if next_arg == max_arg {
                None
            } else {
                parse_java_int(&args[next_arg]).filter(|a| *a >= 60)
            };
            match ok {
                None => {
                    return command_line_error(
                        "Integer value at least 60 must follow `-lineWidth' option",
                    )
                }
                Some(a) => g(|g| {
                    g.wrap_column = a;
                    g.ss_wrap_column = a - 33;
                }),
            }
        } else if not_in_file {
            return command_line_error(&format!("Unknown command-line option: {}", option));
        } else {
            return command_line_error(&format!(
                "Unknown or illegal option in options statement: {}",
                option
            ));
        }
        next_arg += 1;
    }
    if next_arg > max_arg {
        return command_line_error("No input file specified");
    }
    g(|g| {
        if g.fairness_option == "-nof" {
            g.fairness_option = String::new();
        }
        if g.check_termination && g.fairness_option.is_empty() && !explicit_nof {
            g.fairness_option = "wf".into();
        }
    });
    if in_file {
        return STATUS_OK;
    }
    let path = normalize_java_path(&args[max_arg]);
    let name = match path.rfind('/') {
        Some(i) => &path[i + 1..],
        None => path.as_str(),
    };
    if !name.contains('.') {
        g(|g| g.tla_input_file = path.clone());
    } else if name.to_lowercase().ends_with(".tla") {
        let i = path.rfind('.').unwrap();
        let base = path[..i].to_string();
        g(|g| g.tla_input_file = base);
    } else {
        return command_line_error("Input file has extension other than tla");
    }
    STATUS_OK
}

/// `java.io.File.getPath()` normalization (Unix): collapse duplicate
/// separators and drop a trailing separator.
fn normalize_java_path(p: &str) -> String {
    let mut out = String::new();
    let mut prev_slash = false;
    for c in p.chars() {
        if c == '/' {
            if !prev_slash {
                out.push(c);
            }
            prev_slash = true;
        } else {
            out.push(c);
            prev_slash = false;
        }
    }
    if out.len() > 1 && out.ends_with('/') {
        out.pop();
    }
    out
}

/// `Integer.parseInt`
fn parse_java_int(s: &str) -> Option<i32> {
    if s.is_empty() {
        return None;
    }
    let (neg, digits) = match s.as_bytes()[0] {
        b'-' => (true, &s[1..]),
        b'+' => (false, &s[1..]),
        _ => (false, s),
    };
    if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let v: i64 = digits.parse().ok()?;
    let v = if neg { -v } else { v };
    if v < i32::MIN as i64 || v > i32::MAX as i64 {
        return None;
    }
    Some(v as i32)
}

fn is_valid_label_root(s: &str) -> bool {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

const HELP: &str = include_str!("help.txt");

fn output_help_message() -> bool {
    for l in read_lines(HELP) {
        debug::println(&l);
    }
    true
}

fn check_for_conflicting_spec_options() -> bool {
    let n = g(|g| {
        [
            g.spec_option,
            g.myspec_option,
            g.spec2_option,
            g.myspec2_option,
            g.write_ast_flag,
        ]
        .iter()
        .filter(|b| **b)
        .count()
    });
    if n > 1 {
        command_line_error(
            "\nCan have at most one of the options -spec, -myspec, -spec2, -myspec2, writeAST",
        );
        return true;
    }
    false
}

fn command_line_error(msg: &str) -> i32 {
    report_error(&format!("Command-line error: {}.", msg));
    STATUS_EXIT_WITH_ERRORS
}

/// `trans.findTokenPair`
pub fn find_token_pair(vec: &[String], line_num: i32, tok1: &str, tok2: &str) -> i32 {
    let mut i = line_num.max(0) as usize;
    while i < vec.len() {
        let line: Vec<char> = vec[i].chars().collect();
        let ls = &vec[i];
        if let Some(col) = index_of(ls, tok1) {
            let mut nextcol = col + tok1.chars().count();
            while nextcol < line.len() && line[nextcol] == ' ' {
                nextcol += 1;
            }
            if nextcol < line.len() && Some(nextcol) == index_of(ls, tok2) {
                return i as i32;
            }
        }
        i += 1;
    }
    -1
}

/// `trans.removeTabs`
pub fn remove_tabs(input: &[String]) -> Vec<String> {
    let mut v = Vec::with_capacity(input.len());
    for old in input {
        let mut new_line = String::new();
        let mut len = 0usize;
        for c in old.chars() {
            if c == '\t' {
                let mut to_add = 8 - (len % 8);
                while to_add > 0 {
                    new_line.push(' ');
                    len += 1;
                    to_add -= 1;
                }
            } else {
                new_line.push(c);
                len += 1;
            }
        }
        new_line.push(' ');
        v.push(new_line);
    }
    v
}

//! Port of `pcal.PcalParams` plus the other static fields of the Java
//! translator that are read across classes (`PcalTLAGen.wrapColumn`,
//! `ParseAlgorithm.omitPC`, ...) and `util.ToolIO` output capture.
//!
//! Java keeps all of these in static fields; the port keeps them in a
//! thread-local so that concurrent translations on different threads (e.g.
//! the test harness) do not interfere.

use std::cell::RefCell;

pub const MOD_DATE: &str = "01 July 2024";
pub const VERSION_WEIGHT: i32 = 1903;
pub const VERSION: &str = "1.12";

pub const BEGIN_ALG: &str = "--algorithm";
pub const BEGIN_FAIR_ALG: &str = "--fair";
pub const BEGIN_FAIR_ALG2: &str = "algorithm";
pub const BEGIN_XLATION1: &str = "BEGIN";
pub const BEGIN_XLATION2: &str = "TRANSLATION";
pub const END_XLATION1: &str = "END";
pub const END_XLATION2: &str = "TRANSLATION";
pub const CFG_FILE_DELIMITER: &str = "\\* Add statements after this line.";

pub struct Globals {
    // ---- PcalParams ----
    pub debug: bool,
    pub spec_option: bool,
    pub myspec_option: bool,
    pub spec2_option: bool,
    pub myspec2_option: bool,
    pub spec_file: String,
    pub write_ast_flag: bool,
    pub label_flag: bool,
    pub report_labels_flag: bool,
    pub label_root: String,
    pub fairness_option: String,
    pub check_termination: bool,
    pub no_old: bool,
    pub nocfg: bool,
    pub no_done_disjunct: bool,
    pub fair_algorithm: bool,
    pub tla_input_file: String,
    pub options_in_file: bool,
    pub version_option: Option<String>,
    pub input_version_number: i32,
    // ---- PcalTLAGen statics ----
    pub wrap_column: i32,
    pub ss_wrap_column: i32,
    // ---- ParseAlgorithm statics read by other classes ----
    pub omit_pc: bool,
    pub omit_stuttering_when_done: bool,
    pub has_default_initialization: bool,
    // ---- TLAtoPCalMapping fields that influence the AST ----
    pub alg_line: i32,
    pub alg_column: i32,
    // ---- util.ToolIO ----
    /// `ToolIO.getMode() == ToolIO.TOOL`: collect messages instead of printing.
    pub tool_mode: bool,
    pub messages: Vec<String>,
}

impl Globals {
    fn new() -> Self {
        Globals {
            debug: false,
            spec_option: false,
            myspec_option: false,
            spec2_option: false,
            myspec2_option: false,
            spec_file: String::new(),
            write_ast_flag: false,
            label_flag: false,
            report_labels_flag: false,
            label_root: "Lbl_".into(),
            fairness_option: String::new(),
            check_termination: false,
            no_old: false,
            nocfg: false,
            no_done_disjunct: false,
            fair_algorithm: false,
            tla_input_file: String::new(),
            options_in_file: false,
            version_option: None,
            input_version_number: VERSION_WEIGHT,
            wrap_column: 78,
            ss_wrap_column: 45,
            omit_pc: true,
            omit_stuttering_when_done: true,
            has_default_initialization: false,
            alg_line: 0,
            alg_column: 0,
            tool_mode: false,
            messages: Vec::new(),
        }
    }

    /// `PcalParams.resetParams()`
    pub fn reset_params(&mut self) {
        self.debug = false;
        self.spec_option = false;
        self.myspec_option = false;
        self.spec2_option = false;
        self.myspec2_option = false;
        self.spec_file = String::new();
        self.write_ast_flag = false;
        self.label_flag = false;
        self.report_labels_flag = false;
        self.label_root = "Lbl_".into();
        self.fairness_option = String::new();
        self.fair_algorithm = false;
        self.check_termination = false;
        self.no_old = false;
        self.nocfg = false;
        self.no_done_disjunct = false;
        self.options_in_file = false;
        self.version_option = None;
        self.input_version_number = VERSION_WEIGHT;
        self.wrap_column = 78;
        self.ss_wrap_column = 45;
    }

    /// `PcalParams.tlcTranslation()`
    pub fn tlc_translation(&self) -> bool {
        self.spec_option || self.myspec_option || self.spec2_option || self.myspec2_option
    }
}

thread_local! {
    static G: RefCell<Globals> = RefCell::new(Globals::new());
}

/// Access the translator's global state.
pub fn g<R>(f: impl FnOnce(&mut Globals) -> R) -> R {
    G.with(|c| f(&mut c.borrow_mut()))
}

/// `PcalParams.VersionToNumber`
pub fn version_to_number(s: &str) -> i32 {
    let mut error = false;
    let mut result: i32 = 0;
    let mut digits_after_decimal = 0;
    let mut after_decimal = false;
    for c in s.chars() {
        if error {
            break;
        }
        if c.is_ascii_digit() {
            result = result.wrapping_mul(10).wrapping_add(c as i32 - '0' as i32);
            if after_decimal {
                digits_after_decimal += 1;
                if digits_after_decimal > 3 {
                    error = true;
                }
            }
        } else if c == '.' {
            after_decimal = true;
        } else {
            error = true;
        }
    }
    if error {
        return -1;
    }
    for _ in 0..(3 - digits_after_decimal) {
        result = result.wrapping_mul(10);
    }
    result
}

/// `PcalParams.ProcessVersion`
pub fn process_version(ver: &str) -> bool {
    let vnum = version_to_number(ver);
    if vnum < 0 {
        crate::debug::report_error(&format!("Illegal version {} specified.", ver));
        return false;
    }
    if vnum > VERSION_WEIGHT {
        crate::debug::report_error(&format!(
            "Specified version {} later than current version {}",
            ver, VERSION
        ));
        return false;
    }
    g(|g| g.input_version_number = vnum);
    true
}

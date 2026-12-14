//! Command-line driver (port of `tlc2.TLC`): parses the spec and config,
//! builds the model, runs the model checker, and prints TLC's messages.

use crate::checker::{location, split_actions, Checker, Model, Outcome};
use crate::compile::{Compiler, Overrides, Spec};
use crate::config::{self, CfgValue, ModelConfig};
use crate::ec;
use crate::eval::{eval_bool, Ctx, Env, StateView};
use crate::fp64::Fp64;
use crate::ir::*;
use crate::liveness::specproc::{ConfigNames, NameRef};
use crate::liveness::{self, level::has_free_locals, specproc, LiveCheck, LiveTool, TemporalPred};
use crate::mp;
use crate::value::Value;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub const VERSION: &str = "Version 2.20 of Day Month 20?? (rev: rust-port)";

#[derive(Clone, Debug)]
pub struct Options {
    pub spec: PathBuf,
    pub config: Option<PathBuf>,
    pub check_deadlock: bool,
    pub workers: usize,
    pub fp_index: usize,
    pub tool: bool,
    pub quiet_banner: bool,
    pub extra_paths: Vec<PathBuf>,
    /// `-lncheck` strategy (`TLCGlobals.lnCheck`): "default", "final",
    /// "seqfinal" or "off" (no liveness checking at all).
    pub lncheck: String,
    /// `-difftrace`: print only changed variables in traces.
    pub diff_trace: bool,
    pub mode: RunMode,
    /// `-seed` (random seed for RandomElement & co.).
    pub seed: Option<i64>,
    /// Simulation (`-simulate`/`-generate`, `-depth`, `-aril`) and `-dfid` parameters.
    pub sim: SimArgs,
    /// `-continue`: continue after invariant violations.
    pub cont: bool,
    /// `-debugger [nosuspend][,port=N][,nohalt]` (TLC runs with `DebugTool`).
    pub debugger: Option<crate::debug::Options>,
    /// `-view`: print states through the VIEW.
    pub use_view: bool,
    /// `-inv expr` / `-invlevel n`: additional invariants.
    pub invs: Vec<String>,
    /// `-postCondition Module!Op` and `-dumpTrace` (in command-line order).
    pub post_conditions: Vec<ParamOp>,
    /// `-dumpTrace` formats (flags), for the CommunityModules check.
    pub dump_trace_formats: Vec<&'static DumpTraceFormat>,
    /// `-loadTrace`: state constraints (`ParameterizedSpecObj.CONSTRAINTS`).
    pub cli_constraints: Vec<ParamOp>,
    /// `-loadTrace`: the VIEW (`ParameterizedSpecObj.VIEW`), used if the
    /// configuration has none.
    pub cli_view: Option<ParamOp>,
    /// `-dump [dot[,options]] file` (`StateWriter` / `DotStateWriter`).
    pub dump: Option<crate::dump::DumpArgs>,
    /// `-suppressMessages` / `-messagesAsErrors`: the TLC message codes
    /// (`MP.addTlcSuppressed` / `MP.addTlcMessagesAsErrors`).
    pub tlc_suppressed: Vec<i32>,
    pub tlc_messages_as_errors: Vec<i32>,
    /// ... and the SANY codes (`MP.addSanySuppressed` /
    /// `MP.addSanyMessagesAsErrors`).
    pub sany_controls: tla_front::semantic::MessageControls,
    /// `-checkpoint n`: the checkpoint interval in ms (`TLCGlobals.chkptDuration`,
    /// n minutes; 0 disables checkpoints). None: Java's default (30 minutes).
    pub checkpoint: Option<i64>,
    /// `-metadir dir`.
    pub metadir: Option<String>,
    /// `-recover dir`: the checkpoint directory (with a trailing separator,
    /// like Java's `fromChkpt`).
    pub recover: Option<String>,
    /// `-gzip` (`TLCGlobals.useGZIP`).
    pub gzip: bool,
    /// `-generateSpecTE`, `-noGenerateSpecTE`, `-noGenerateSpecTEBin`, `-teSpecOutDir`.
    pub te: crate::spec_te::TeArgs,
    /// `-coverage n`: coverage report interval in minutes (-1: disabled).
    pub coverage: i64,
    /// Operator overrides registered by the program running TLC (Java: the
    /// override classes on the classpath, `tlc2.overrides.TLCOverrides`);
    /// see [`crate::overrides`].
    pub user_overrides: Option<Arc<crate::overrides::UserOverrides>>,
}

/// An operator of a module that TLC adds to the spec for a command-line
/// option (`ParameterizedSpecObj.PostCondition`/`Constraint`/`View`), with
/// the value of one of the module's constants.
#[derive(Clone, Debug)]
pub struct ParamOp {
    pub module: String,
    pub op: String,
    pub constant: Option<(String, String)>,
}

/// `TLC.DumpTraceFormat`: flag, module, operator, file constant, and the
/// first CommunityModules module the format's module needs.
#[derive(Debug)]
pub struct DumpTraceFormat {
    pub flag: &'static str,
    pub module: &'static str,
    pub operator: &'static str,
    pub constant: &'static str,
    pub community_module: Option<&'static str>,
}

pub const DUMP_TRACE_FORMATS: &[DumpTraceFormat] = &[
    DumpTraceFormat {
        flag: "json",
        module: "_JsonTrace",
        operator: "_JsonTrace",
        constant: "_JsonTraceFile",
        community_module: None,
    },
    DumpTraceFormat {
        flag: "tla",
        module: "_TLAPlusCounterExample",
        operator: "_TLAPlusCounterExample",
        constant: "_TLAPlusCounterExampleFile",
        community_module: Some("IOUtils"),
    },
    DumpTraceFormat {
        flag: "tlc",
        module: "_TLCTrace",
        operator: "_TLCTrace",
        constant: "_TLCTraceFile",
        community_module: None,
    },
    DumpTraceFormat {
        flag: "tlcplain",
        module: "_TLCTracePlain",
        operator: "_TLCTrace",
        constant: "_TLCTraceFile",
        community_module: Some("IOUtils"),
    },
    DumpTraceFormat {
        flag: "tlcTESpec",
        module: "_TLCTESpec",
        operator: "_TLCTrace",
        constant: "_TLCTraceFile",
        community_module: Some("IOUtils"),
    },
    DumpTraceFormat {
        flag: "tlcaction",
        module: "_TLCActionTrace",
        operator: "_TLCTrace",
        constant: "_TLCTraceFile",
        community_module: Some("IOUtils"),
    },
    DumpTraceFormat {
        flag: "dot",
        module: "_DotTrace",
        operator: "_DotTrace",
        constant: "_DotTraceFile",
        community_module: Some("GraphViz"),
    },
    DumpTraceFormat {
        flag: "cbor",
        module: "_CBORTrace",
        operator: "_CBORTrace",
        constant: "_CBORTraceFile",
        community_module: Some("CBOR"),
    },
];

/// Simulation / DFID command-line parameters (see `TLC.handleParameters`).
#[derive(Clone, Debug)]
pub struct SimArgs {
    pub depth: i32,
    pub aril: i64,
    pub num: i64,
    pub file: Option<String>,
    pub generate: bool,
    pub dfid_max: i32,
}

impl Default for SimArgs {
    fn default() -> Self {
        SimArgs {
            depth: 100,
            aril: 0,
            num: i64::MAX,
            file: None,
            generate: false,
            dfid_max: -1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunMode {
    ModelCheck,
    Simulate,
    Dfid,
}

impl Options {
    pub fn new(spec: impl Into<PathBuf>) -> Self {
        Options {
            spec: spec.into(),
            config: None,
            check_deadlock: true,
            workers: 1,
            fp_index: 0,
            tool: false,
            quiet_banner: false,
            extra_paths: vec![],
            lncheck: "default".into(),
            diff_trace: false,
            mode: RunMode::ModelCheck,
            seed: None,
            sim: SimArgs::default(),
            cont: false,
            debugger: None,
            use_view: false,
            invs: vec![],
            post_conditions: vec![],
            dump_trace_formats: vec![],
            cli_constraints: vec![],
            cli_view: None,
            dump: None,
            tlc_suppressed: vec![],
            tlc_messages_as_errors: vec![],
            sany_controls: Default::default(),
            checkpoint: None,
            metadir: None,
            recover: None,
            gzip: false,
            te: crate::spec_te::TeArgs::default(),
            coverage: -1,
            user_overrides: None,
        }
    }
}

fn dedup_codes(it: impl Iterator<Item = i32>) -> Vec<i32> {
    let mut v: Vec<i32> = it.collect();
    v.sort();
    v.dedup();
    v
}

fn usage() -> i32 {
    eprintln!("Usage: tlc [-config file.cfg] [-deadlock] [-workers n] [-fp n] [-tool] Spec[.tla]");
    ec::exit_status::ERROR
}

/// `Double.parseDouble`: Java's floating-point literal syntax (optional
/// `d`/`f` suffix, `NaN`, `Infinity`), surrounding whitespace ignored.
fn java_parse_double(s: &str) -> Option<f64> {
    let t = s.trim_matches(|c: char| c <= ' ');
    let unsigned = t.strip_prefix(['+', '-']).unwrap_or(t);
    if unsigned == "NaN" || unsigned == "Infinity" {
        return t.replace("Infinity", "inf").parse().ok();
    }
    let t = t.strip_suffix(['d', 'D', 'f', 'F']).unwrap_or(t);
    if t.chars()
        .any(|c| !(c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-')))
    {
        return None;
    }
    t.parse().ok()
}

pub fn parse_args(args: &[String]) -> Result<Options, String> {
    let mut opts = Options::new("");
    let mut spec = None;
    let mut nowarning = false;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let next = |i: &mut usize| -> Result<String, String> {
            *i += 1;
            args.get(*i)
                .cloned()
                .ok_or_else(|| format!("Error: expect an argument for {}", a))
        };
        match a.as_str() {
            "-config" => {
                let c = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: expect a file name for -config option.".to_string())?;
                i += 1;
                opts.config = Some(PathBuf::from(c));
            }
            "-deadlock" => opts.check_deadlock = false,
            "-workers" => {
                let v = next(&mut i)?;
                let n: i64 = if v.trim().eq_ignore_ascii_case("auto") {
                    // Runtime.getRuntime().availableProcessors()
                    std::thread::available_parallelism().map_or(1, |n| n.get()) as i64
                } else {
                    v.parse::<i32>().map_err(|_| {
                        format!(
                            "Error: worker number or 'auto' required. But encountered {}",
                            v
                        )
                    })? as i64
                };
                if n < 1 {
                    return Err("Error: at least one worker required.".to_string());
                }
                opts.workers = n as usize;
            }
            "-fp" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: expect an integer for -fp option.".to_string())?;
                i += 1;
                let n: i32 = v.parse().map_err(|_| {
                    format!("Error: A number for -fp is required. But encountered {}", v)
                })?;
                if n < 0 || n as usize >= crate::fp64::POLYS.len() {
                    return Err(format!(
                        "Error: The number for -fp must be between 0 and {} (inclusive).",
                        crate::fp64::POLYS.len() - 1
                    ));
                }
                opts.fp_index = n as usize;
            }
            "-tool" => opts.tool = true,
            "-lncheck" => {
                opts.lncheck = args.get(i + 1).map(|s| s.to_lowercase()).ok_or_else(|| {
                    "Error: expect a strategy such as final for -lncheck option.".to_string()
                })?;
                i += 1;
            }
            "-difftrace" => opts.diff_trace = true,
            "-simulate" | "-generate" => {
                opts.mode = RunMode::Simulate;
                opts.sim.generate |= a == "-generate";
                // Optional "num=..,file=..,stats=..,sched=.." argument.
                if let Some(n) = args.get(i + 1) {
                    if ["stats=", "file=", "num=", "sched"]
                        .iter()
                        .any(|k| n.contains(k))
                    {
                        i += 1;
                        for arg in n.split(',') {
                            if let Some(v) = arg.strip_prefix("num=") {
                                opts.sim.num =
                                    v.parse().map_err(|_| format!("Error: bad num= {}", v))?;
                            } else if let Some(v) = arg.strip_prefix("file=") {
                                opts.sim.file = Some(v.to_string());
                            }
                        }
                        if opts.sim.num == i64::MAX && opts.sim.file.is_some() {
                            return Err("Error: You need to specify a 'num' argument when using the 'file' argument, for example: '\"num=5,file=test.txt\"'.".into());
                        }
                    }
                }
            }
            "-depth" => {
                let v = next(&mut i)?;
                opts.sim.depth = v.parse().map_err(|_| {
                    format!(
                        "Error: An integer for trace length required. But encountered {}",
                        v
                    )
                })?;
            }
            "-aril" => {
                let v = next(&mut i)?;
                opts.sim.aril = v.parse().map_err(|_| {
                    format!("Error: An integer for aril required. But encountered {}", v)
                })?;
            }
            "-dfid" => {
                let v = next(&mut i)?;
                let d = v.parse::<i32>().map_err(|_| {
                    "Error: expect a nonnegative integer for -dfid option.".to_string()
                })?;
                if d < 0 {
                    return Err("Error: expect a nonnegative integer for -dfid option.".into());
                }
                opts.sim.dfid_max = d;
                opts.mode = RunMode::Dfid;
            }
            "-debugger" => {
                // TLC.handleParameters: the standard port, suspend and halt
                // unless the system properties tlc2.TLC.nosuspend/nohalt.
                let mut d = crate::debug::Options {
                    port: 4712,
                    suspend: std::env::var("tlc2.TLC.nosuspend")
                        .map_or(true, |v| !v.eq_ignore_ascii_case("true")),
                    halt: std::env::var("tlc2.TLC.nohalt")
                        .map_or(true, |v| !v.eq_ignore_ascii_case("true")),
                };
                if let Some(n) = args.get(i + 1) {
                    if ["port=", "nosuspend", "nohalt", "suspend", "halt"]
                        .iter()
                        .any(|k| n.contains(k))
                    {
                        let lower = n.to_lowercase();
                        d.suspend = !lower.contains("nosuspend");
                        d.halt = !lower.contains("nohalt");
                        // Pattern ".*port=([0-9]{1,5}).*": the last
                        // "port=" followed by 1-5 digits (greedy prefix).
                        let mut port = None;
                        for (pos, _) in n.match_indices("port=") {
                            let digits: String = n[pos + 5..]
                                .chars()
                                .take_while(|c| c.is_ascii_digit())
                                .take(5)
                                .collect();
                            if !digits.is_empty() {
                                port = digits.parse::<u32>().ok();
                            }
                        }
                        if let Some(p) = port {
                            // Integer.parseInt; ServerSocket rejects ports > 65535.
                            d.port = p;
                        }
                        i += 1;
                    }
                }
                opts.debugger = Some(d);
            }
            "-continue" => opts.cont = true,
            "-view" => opts.use_view = true,
            "-inv" => {
                let e = next(&mut i)?;
                opts.invs.push(e);
            }
            "-invlevel" => {
                let v = next(&mut i)?;
                v.parse::<i32>().map_err(|_| {
                    format!(
                        "Error: An integer for -invlevel required. But encountered {}",
                        v
                    )
                })?;
                // Java: "LET _T == INSTANCE TLC _N == INSTANCE Naturals IN
                // _N!<(_T!TLCGet(\"level\"), n)"; built directly as IR.
                opts.invs.push(format!("\u{1}invlevel:{}", v));
            }
            a if a.eq_ignore_ascii_case("-postCondition") => {
                let mb = next(&mut i)?;
                let parts: Vec<&str> = mb.split('!').collect();
                if !mb.contains('!') {
                    return Err(format!(
                        "Module!Operator for postCondition required. Encountered: {}",
                        mb
                    ));
                }
                if parts.len() != 2 {
                    return Err(format!(
                        "Module!Operator for postCondition must be of the form module!operator. Encountered: {}",
                        mb
                    ));
                }
                opts.post_conditions.push(ParamOp {
                    module: parts[0].to_string(),
                    op: parts[1].to_string(),
                    constant: None,
                });
            }
            "-checkpoint" => {
                let v = args
                    .get(i + 1)
                    .cloned()
                    .ok_or_else(|| "Error: checkpoint interval required.".to_string())?;
                i += 1;
                let n = v.parse::<i32>().map_err(|_| {
                    format!(
                        "Error: An integer for checkpoint interval is required. But encountered {}",
                        v
                    )
                })?;
                // Integer.parseInt(arg) * 1000 * 60 (int arithmetic).
                let ms = n.wrapping_mul(1000).wrapping_mul(60);
                if ms < 0 {
                    return Err(
                        "Error: expect a nonnegative integer for -checkpoint option.".into(),
                    );
                }
                opts.checkpoint = Some(ms as i64);
            }
            "-dump" => {
                let n = args
                    .get(i + 1)
                    .cloned()
                    .ok_or_else(|| "Error: A file name for dumping states required.".to_string())?;
                i += 1;
                if n.starts_with("class,") {
                    return Err(format!(
                        "Trying to instantiate a custom IStateWriter implementation {}.",
                        n.trim_start_matches("class,")
                    ));
                }
                if i + 1 < args.len() && n.starts_with("dot") {
                    let file = next(&mut i)?;
                    opts.dump = Some(crate::dump::DumpArgs::dot(&n, &file));
                } else {
                    opts.dump = Some(crate::dump::DumpArgs::plain(&n));
                }
            }
            a if a.eq_ignore_ascii_case("-loadTrace") => {
                if i + 2 >= args.len() {
                    return Err(
                        "Error: A format and a file name for loading traces required.".into(),
                    );
                }
                let fmt = args[i + 1].clone();
                let file = args[i + 2].clone();
                i += 2;
                let (m, c, inp, v) = if fmt.eq_ignore_ascii_case("tlc") {
                    (
                        "_TLCTrace",
                        "_TLCTraceConstraint",
                        "_TLCTraceInputFile",
                        "_TLCTraceView",
                    )
                } else if fmt.eq_ignore_ascii_case("json") {
                    (
                        "_JsonTrace",
                        "_JsonTraceConstraint",
                        "_JsonTraceInputFile",
                        "_JsonTraceView",
                    )
                } else {
                    return Err(format!(
                        "Error: Unknown format {} given to -loadTrace.",
                        fmt
                    ));
                };
                opts.cli_constraints.push(ParamOp {
                    module: m.into(),
                    op: c.into(),
                    constant: Some((inp.into(), file)),
                });
                // params.putIfAbsent(VIEW, ...)
                if opts.cli_view.is_none() {
                    opts.cli_view = Some(ParamOp {
                        module: m.into(),
                        op: v.into(),
                        constant: None,
                    });
                }
            }
            a if a.eq_ignore_ascii_case("-dumpTrace") => {
                if i + 2 >= args.len() {
                    return Err(
                        "Error: A format and a file name for dumping traces required.".into(),
                    );
                }
                let fmt = args[i + 1].clone();
                let file = args[i + 2].clone();
                i += 2;
                let Some(f) = DUMP_TRACE_FORMATS
                    .iter()
                    .find(|f| f.flag.eq_ignore_ascii_case(&fmt))
                else {
                    return Err(format!(
                        "Error: Unknown format {} given to -dumpTrace.",
                        fmt
                    ));
                };
                opts.dump_trace_formats.push(f);
                opts.post_conditions.push(ParamOp {
                    module: f.module.into(),
                    op: f.operator.into(),
                    constant: Some((f.constant.into(), file)),
                });
            }
            "-seed" => {
                let v = next(&mut i)?;
                opts.seed =
                    Some(v.parse::<i64>().map_err(|_| {
                        format!("Error: seed must be a number. But encountered {}", v)
                    })?);
            }
            "-metadir" => {
                let v = args
                    .get(i + 1)
                    .cloned()
                    .ok_or_else(|| "Error: need to specify the metadata directory.".to_string())?;
                i += 1;
                opts.metadir = Some(v);
            }
            "-coverage" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: coverage report interval required.".to_string())?;
                i += 1;
                let n = v.parse::<i32>().map_err(|_| {
                    format!(
                        "Error: An integer for coverage report interval required. But encountered {}",
                        v
                    )
                })?;
                if n.checked_mul(60 * 1000).map_or(true, |x| x < 0) {
                    return Err("Error: expect a nonnegative integer for -coverage option.".into());
                }
                opts.coverage = n as i64;
            }
            // FPSetConfiguration: Rust's fingerprint set has no memory
            // sizing; the arguments are validated like Java's.
            "-fpmem" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: fpset memory size required.".to_string())?;
                i += 1;
                let bad = || {
                    format!(
                        "Error: An positive integer or a fraction for fpset memory size/percentage required. But encountered {}",
                        v
                    )
                };
                let m = java_parse_double(v).ok_or_else(bad)?;
                if m < 0.0 || m.is_nan() {
                    // NaN: FPSetConfiguration.setRatio's Assert.check fails.
                    return Err(bad());
                }
                if m > 1.0 {
                    mp::println("Using -fpmem with an abolute memory value has been deprecated. Please allocate memory for the TLC process via the JVM mechanisms and use -fpmem to set the fraction to be used for fingerprint storage.");
                }
            }
            "-fpbits" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: fpbits required.".to_string())?;
                i += 1;
                let n: i32 = v.parse().map_err(|_| {
                    format!(
                        "Error: An integer for fpbits required. But encountered {}",
                        v
                    )
                })?;
                // FPSet.isValid: 0..MultiFPSet.MAX_FPBITS
                if !(0..=30).contains(&n) {
                    return Err(format!(
                        "Error: Value in interval [0, 30] for fpbits required. But encountered {}",
                        v
                    ));
                }
            }
            "-maxSetSize" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "Error: maxSetSize required.".to_string())?;
                i += 1;
                let n: i32 = v.parse().map_err(|_| {
                    format!(
                        "Error: An integer for maxSetSize required. But encountered {}",
                        v
                    )
                })?;
                // TLCGlobals.isValidSetSize
                if n < 1 {
                    return Err(format!(
                        "Error: Value in interval [0, {}] for maxSetSize required. But encountered {}",
                        i32::MAX,
                        v
                    ));
                }
                crate::value::set_set_bound(n);
            }
            "-userFile" => {
                args.get(i + 1)
                    .ok_or_else(|| "Error: need to specify the full qualified file.".to_string())?;
                i += 1;
            }
            "-suppressMessages" | "-messagesAsErrors" => {
                let suppress = a == "-suppressMessages";
                let list = args.get(i + 1).cloned().ok_or_else(|| {
                    format!(
                        "Error: {} requires a comma-separated list of message codes.",
                        a
                    )
                })?;
                i += 1;
                for c in list.split(',') {
                    let code: i32 = c
                        .trim()
                        .parse()
                        .map_err(|_| format!("Error: For input string: \"{}\"", c.trim()))?;
                    // TLC.classifyMessageCode
                    if ec::is_known_code(code) {
                        if suppress {
                            opts.tlc_suppressed.push(code);
                        } else {
                            opts.tlc_messages_as_errors.push(code);
                        }
                    } else if code >= 0 && tla_front::semantic::is_standard_value(code as u32) {
                        let sc = code as u32;
                        if suppress {
                            if tla_front::semantic::severity(sc)
                                == tla_front::semantic::ErrorLevel::Error
                            {
                                return Err(format!(
                                    "Error: code {} is an error and cannot be suppressed.",
                                    code
                                ));
                            }
                            opts.sany_controls.suppressed.insert(sc);
                        } else {
                            opts.sany_controls.as_errors.insert(sc);
                        }
                    } else {
                        return Err(format!("Error: unknown message code: {}", code));
                    }
                }
            }
            "-gzip" => opts.gzip = true,
            "-recover" => {
                let v = args.get(i + 1).cloned().ok_or_else(|| {
                    "Error: need to specify the metadata directory for recovery.".to_string()
                })?;
                i += 1;
                // fromChkpt = args[index++] + FileUtil.separator
                opts.recover = Some(format!("{}{}", v, std::path::MAIN_SEPARATOR));
                // AbstractChecker.isRecovery(): no TE spec when starting from
                // a checkpoint.
                opts.te.recover = true;
            }
            "-teSpecOutDir" => {
                let p = args.get(i + 1).ok_or_else(|| {
                    "Error: expected a path for -teSpecOutDir option.".to_string()
                })?;
                i += 1;
                opts.te.out = Some(PathBuf::from(p));
            }
            "-generateSpecTE" => {
                opts.te.force = true;
                if args.get(i + 1).map(|s| s.as_str()) == Some("nomonolith") {
                    i += 1;
                }
            }
            "-noGenerateSpecTE" => opts.te.generate = false,
            "-noGenerateSpecTEBin" => opts.te.generate_bin = false,
            a if a.eq_ignore_ascii_case("-noTE") => opts.te.generate = false,
            a if a.eq_ignore_ascii_case("-noTEBin") => opts.te.generate_bin = false,
            "-nowarning" => {
                nowarning = true;
                mp::set_warn(false)
            }
            // TLCGlobals.expand = false: print lazy values symbolically.
            "-terse" => crate::value::set_expand(false),
            "-cleanup" | "-modelcheck" | "-debug" | "-nooutput" | "-h" | "-help" => {}
            "-noTimestamps" => mp::set_no_timestamps(true),
            s if s.starts_with('-') => return Err(format!("Error: unrecognized option: {}", s)),
            s => spec = Some(s.to_string()),
        }
        i += 1;
    }
    // Conflict checks of the per-code message controls.
    if nowarning && (!opts.tlc_suppressed.is_empty() || !opts.sany_controls.suppressed.is_empty()) {
        return Err("Error: -nowarning already suppresses all warnings, making -suppressMessages redundant. Remove -nowarning to suppress only the specified messages, or remove -suppressMessages to suppress all warnings.".into());
    }
    let tlc_both: Vec<i32> = dedup_codes(
        opts.tlc_suppressed
            .iter()
            .filter(|c| opts.tlc_messages_as_errors.contains(c))
            .copied(),
    );
    let sany_both: Vec<i32> = dedup_codes(
        opts.sany_controls
            .suppressed
            .intersection(&opts.sany_controls.as_errors)
            .map(|c| *c as i32),
    );
    for both in [tlc_both, sany_both] {
        if !both.is_empty() {
            let l: Vec<String> = both.iter().map(|c| c.to_string()).collect();
            return Err(format!(
                "Error: The following codes were set to both -suppressMessages and -messagesAsErrors: [{}]",
                l.join(", ")
            ));
        }
    }
    let spec = spec.ok_or_else(|| "Error: Missing input TLA+ module.".to_string())?;
    let mut p = PathBuf::from(&spec);
    if p.extension().is_none() {
        p.set_extension("tla");
    }
    opts.spec = p;
    Ok(opts)
}

pub fn main_with_args(args: &[String]) -> i32 {
    // SANY's XML exporter: `tlc XMLExporter ...` (`java tla2sany.xml.XMLExporter`).
    if matches!(
        args.first().map(String::as_str),
        Some("XMLExporter" | "tla2sany.xml.XMLExporter")
    ) {
        return tla_front::xml::main_with_args(&args[1..]);
    }
    // The TLA+ formatter: `tlc formatter.Main ...` (`java formatter.Main`).
    if matches!(
        args.first().map(String::as_str),
        Some("formatter.Main" | "Formatter")
    ) {
        return formatter::cli::main_with_args(&args[1..]);
    }
    // TLATeX: `tlc tla2tex.TLA ...` / `tlc tla2tex.TeX ...`.
    if let Some(class) = args.first() {
        if let Some(code) = tla2tex::dispatch(class, &args[1..]) {
            return code;
        }
    }
    // The TLA+ REPL: `tlc tlc2.REPL [expr]` (`java tlc2.REPL`).
    if matches!(args.first().map(String::as_str), Some("REPL" | "tlc2.REPL")) {
        return crate::repl::main_with_args(&args[1..]);
    }
    // `tlc tlc2.pprint.PrettyPrint value width [padding]`.
    if matches!(
        args.first().map(String::as_str),
        Some("PrettyPrint" | "tlc2.pprint.PrettyPrint")
    ) {
        return crate::pretty::main_with_args(&args[1..]);
    }
    // SANY: `tlc SANY ...` (`java tla2sany.SANY`).
    if matches!(
        args.first().map(String::as_str),
        Some("SANY" | "tla2sany.SANY" | "tla2sany.drivers.SANY")
    ) {
        return tla_front::sany::main_with_args(&args[1..]);
    }
    // Distributed TLC: `tlc TLCServer ...`, `tlc TLCWorker host`, ...
    if let Some(code) = crate::distributed::dispatch(args) {
        return code;
    }
    match parse_args(args) {
        Ok(o) => run(&o),
        Err(e) => {
            eprintln!("{}", e);
            usage()
        }
    }
}

/// `OpRcdValue`: an operator constant defined pointwise in the
/// configuration (`F(1, 2) = 3`).
#[derive(Debug)]
struct OpRcd {
    domain: Vec<Vec<Value>>,
    values: Vec<Value>,
}

impl crate::value::OpFn for OpRcd {
    fn arity(&self) -> usize {
        self.domain.first().map_or(0, |d| d.len())
    }

    /// `OpRcdValue.eval`.
    fn call(&self, args: &[Value]) -> crate::value::VResult<Value> {
        use crate::value::EvalError;
        for (vals, v) in self.domain.iter().zip(&self.values) {
            if args.len() != vals.len() {
                return Err(EvalError::new(format!(
                    "Attempted to apply the operator {}\nwith wrong number of arguments.",
                    self.name()
                )));
            }
            let mut matched = true;
            for (a, b) in vals.iter().zip(args) {
                matched = a.equals(b)?;
                if !matched {
                    break;
                }
            }
            if matched {
                return Ok(v.clone());
            }
        }
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        Err(EvalError::new(format!(
            "Attempted to apply operator:\n{}\nto arguments ({}), which is undefined.",
            self.name(),
            args.join(", ")
        )))
    }

    /// `OpRcdValue.toString`.
    fn name(&self) -> String {
        let entry = |args: &[Value], v: &Value| {
            let mut s = String::from("<");
            for a in args {
                s.push_str(&a.to_string());
                s.push_str(", ");
            }
            s.push_str(&v.to_string());
            s.push('>');
            s
        };
        let mut s = String::from("{ ");
        for (i, (args, v)) in self.domain.iter().zip(&self.values).enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(&entry(args, v));
        }
        s.push('}');
        s
    }
}

fn cfg_value(v: &CfgValue) -> Result<Value, String> {
    Ok(match v {
        CfgValue::Int(i) => Value::Int(*i),
        CfgValue::Str(s) => Value::str(s),
        CfgValue::Bool(b) => Value::Bool(*b),
        CfgValue::ModelValue(m) => Value::model(m),
        CfgValue::Set(items) => {
            Value::set_from(items.iter().map(cfg_value).collect::<Result<Vec<_>, _>>()?)
                .map_err(|e| e.into_msg())?
        }
    })
}

/// Result of building a model from spec + config.
pub struct Built {
    pub model: Model,
    pub cfg: ModelConfig,
    /// Fairness conditions and temporal properties (liveness checking).
    pub temporals: Vec<TemporalPred>,
    pub implied_temporals: Vec<TemporalPred>,
    pub spec_name: String,
    pub spec_loc: String,
    pub extra: ExtraNames,
    /// Label of initial states when TLC runs with `-debugger`.
    pub init_label: String,
    /// The predicates of the debugger's init-/next-states frames
    /// (`getInitStateSpec().firstElement().pred`, `getNextStateSpec().pred`).
    pub debug_init: Option<IrRef>,
    pub debug_next: Option<IrRef>,
    /// The action of the initial states (`TLCStateInfo` of an initial
    /// state): the location of the last initial predicate.
    pub debug_init_action: Option<IrRef>,
    /// See `Processed::prop_preds` (coverage).
    pub prop_preds: std::collections::HashMap<usize, Option<(tla_front::ast::Span, u32)>>,
    /// `TLCGet("spec")` names (`TemporalPred::cname`) of the model's
    /// invariants, implied inits and implied actions.
    pub spec_names: Arc<[Vec<String>; 3]>,
}

/// Parsed and compiled spec with the configuration names resolved.
pub struct Compiled {
    pub spec: Arc<Spec>,
    pub cfg: ModelConfig,
    pub names: ConfigNames,
    pub constraints: Vec<IrRef>,
    pub action_constraints: Vec<IrRef>,
    pub extra: ExtraNames,
    /// The user overrides (messages printed by `process_phase`).
    pub user: Option<Arc<crate::overrides::Resolution>>,
    /// The file modules in SANY's semantic order (`ExternalModuleTable`).
    pub modules: Vec<String>,
}

/// ALIAS, VIEW, SYMMETRY, POSTCONDITION, _POSSIBLE and command-line invariants.
#[derive(Default, Clone)]
pub struct ExtraNames {
    pub alias: Option<IrRef>,
    pub view: Option<IrRef>,
    pub symmetry: Option<(String, IrRef)>,
    pub post_conditions: Vec<(String, IrRef)>,
    /// `-postCondition` / `-dumpTrace` operators.
    pub cli_post_conditions: Vec<(String, IrRef)>,
    pub possible: Vec<(String, IrRef)>,
    /// A `-inv` expression that failed to parse.
    pub inv_error: Option<String>,
}

thread_local! {
    /// `SpecProcessor.processConstantDefns`'s plan computed with SANY's
    /// report (taken by the next `compile_phase` of this thread).
    static CONST_PLAN: std::cell::RefCell<Option<Vec<tla_front::ConstPlanEntry>>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) fn set_const_plan(p: Vec<tla_front::ConstPlanEntry>) {
    CONST_PLAN.with(|c| *c.borrow_mut() = Some(p));
}

fn take_const_plan() -> Option<Vec<tla_front::ConstPlanEntry>> {
    CONST_PLAN.with(|c| c.borrow_mut().take())
}

/// Parse the spec and config and compile everything (SANY's part).
/// Internal marker code: a semantic error found while compiling, reported in
/// SANY's format (params: [location, message]).
pub const SANY_SEMANTIC_ERROR: i32 = -4200;

fn sany_error(e: crate::compile::CompileError) -> (i32, Vec<String>) {
    if e.msg.starts_with(crate::compile::REAL_NUMBERS_PREFIX) {
        return crate::compile::general_error(e.msg);
    }
    // SpecProcessor.processConstants (TLC, not SANY) reports unassigned constants.
    if let Some(rest) = e.msg.strip_prefix("The constant parameter ") {
        if let Some(name) = rest.strip_suffix(" is not assigned a value by the configuration file.")
        {
            return (
                ec::TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM,
                vec![name.to_string()],
            );
        }
    }
    if e.span.line == 0 {
        return (ec::GENERAL, vec![e.msg]);
    }
    let loc = format!(
        "line {}, col {} to line {}, col {} of module {}",
        e.span.line,
        e.span.col,
        e.span.end_line,
        e.span.end_col.saturating_sub(1),
        e.module
    );
    (SANY_SEMANTIC_ERROR, vec![loc, e.msg])
}

/// The model configuration file of a run.
fn cfg_path(opts: &Options) -> std::path::PathBuf {
    let spec_path = &opts.spec;
    match &opts.config {
        None => spec_path.with_extension("cfg"),
        Some(c) => {
            // Like TLC, a relative config file is looked up next to the spec;
            // handleParameters strips ".cfg" and MonolithSpecExtractor.getConfig
            // appends it again unless the file is a (monolith) ".tla" file.
            let s = c.to_string_lossy();
            let mut c = PathBuf::from(config::get_config(s.strip_suffix(".cfg").unwrap_or(&s)));
            if c.is_relative() && !c.exists() {
                let alt = spec_dir(spec_path).join(&c);
                if alt.exists() {
                    c = alt;
                }
            }
            c
        }
    }
}

/// Java's `ModelConfig.parse()` runs before SANY, so the model values and
/// strings of the configuration are the first strings in the `UniqueString`
/// table (their tokens 1, 2, ... are part of the model values'
/// fingerprints). Intern them first; errors are reported later, when the
/// configuration is processed. (A configuration that fails to parse interns
/// the values before the error in Java; the port interns none, but such a run
/// stops at the configuration error anyway.)
pub(crate) fn pre_intern_model_values(opts: &Options) {
    tla_front::intern::init_log();
    if let Ok(cfg) = config::parse_file(&cfg_path(opts).to_string_lossy()) {
        for s in &cfg.interned {
            crate::value::intern(s);
        }
    }
}

/// The modules `ParameterizedSpecObj` adds to the spec for `-postCondition`,
/// `-dumpTrace` and `-loadTrace` (in Java's order: postconditions,
/// constraints, view).
fn injected_modules(opts: &Options) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let all = opts
        .post_conditions
        .iter()
        .chain(opts.cli_constraints.iter())
        .chain(opts.cli_view.iter());
    for p in all {
        if !out.contains(&p.module) {
            out.push(p.module.clone());
        }
    }
    out
}

/// Parse the spec and the modules it needs (SANY's `SpecObj`).
pub fn load_spec(opts: &Options) -> Result<tla_front::ModuleSet, tla_front::FrontError> {
    tla_front::load_with_extra(&opts.spec, &opts.extra_paths, &injected_modules(opts))
}

/// The configuration-derived inputs of compilation (constant values,
/// substitutions, the file constants of `-dumpTrace` & co.).
fn build_overrides(
    opts: &Options,
    ms: &tla_front::ModuleSet,
    cfg: &config::ModelConfig,
) -> Result<Overrides, (i32, Vec<String>)> {
    let general = crate::compile::general_error;
    let mut ov = Overrides::default();
    // SpecProcessor.makeConstantTable: `F(a1, ..., an) = v` lines build an
    // OpRcdValue per constant.
    let mut op_rcds: Vec<(String, OpRcd)> = vec![];
    for c in &cfg.constants {
        if !c.args.is_empty() {
            let args = c
                .args
                .iter()
                .map(cfg_value)
                .collect::<Result<Vec<_>, _>>()
                .map_err(general)?;
            let val = cfg_value(&c.value).map_err(general)?;
            match op_rcds.iter_mut().find(|(n, _)| *n == c.name) {
                Some((_, r)) => {
                    if r.domain[0].len() != args.len() {
                        return Err((ec::TLC_CONFIG_OP_ARITY_INCONSISTENT, vec![c.name.clone()]));
                    }
                    r.domain.push(args);
                    r.values.push(val);
                }
                None => op_rcds.push((
                    c.name.clone(),
                    OpRcd {
                        domain: vec![args],
                        values: vec![val],
                    },
                )),
            }
            continue;
        }
        ov.values
            .insert(c.name.clone(), cfg_value(&c.value).map_err(general)?);
    }
    for (name, r) in op_rcds {
        ov.values.insert(name, Value::op(r));
    }
    for (l, r) in &cfg.overrides {
        ov.subst.insert(l.clone(), r.clone());
    }
    for (m, list) in &cfg.mod_overrides {
        for (l, r) in list {
            ov.mod_subst.insert((m.clone(), l.clone()), r.clone());
        }
    }
    // ParameterizedSpecObj.processConstantsForModule: the file constants of
    // the -dumpTrace/-loadTrace modules. Their other constants have no value
    // (Java fails only if one is evaluated): a placeholder model value.
    let params: Vec<&ParamOp> = opts
        .post_conditions
        .iter()
        .chain(opts.cli_constraints.iter())
        .chain(opts.cli_view.iter())
        .collect();
    for p in &params {
        if let Some((c, v)) = &p.constant {
            ov.mod_values
                .insert((p.module.clone(), c.clone()), Value::str(v));
        }
    }
    for m in &ms.injected {
        if *m == ms.root || !m.starts_with('_') {
            continue;
        }
        if let Some(md) = ms.get(m) {
            for u in &md.units {
                if let tla_front::ast::Unit::Constants(cs) = u {
                    for c in cs {
                        ov.mod_values
                            .entry((m.clone(), c.name.clone()))
                            .or_insert_with(|| Value::model(&c.name));
                    }
                }
            }
        }
    }
    // SpecProcessor.processModuleOverrides: the user's overrides.
    if let Some(u) = opts.user_overrides.as_ref().filter(|u| !u.is_empty()) {
        ov.user = Some(Arc::new(crate::overrides::resolve(u, ms)));
    }
    Ok(ov)
}

/// The configuration's `name <- rhs` substitution of `name`.
pub fn config_substitution(opts: &Options, name: &str) -> Option<String> {
    let cfg = config::parse_file(&cfg_path(opts).to_string_lossy()).ok()?;
    cfg.get_overrides()
        .iter()
        .find(|(l, _)| l == name)
        .map(|(_, r)| r.clone())
}

/// [`build_overrides`] for the debugger's expressions (`ms` with the
/// module of the expression added).
pub fn debug_overrides(opts: &Options, ms: &tla_front::ModuleSet) -> Result<Overrides, String> {
    let cfg = config::parse_file(&cfg_path(opts).to_string_lossy())
        .map_err(|e| format!("{:?}", e.params))?;
    build_overrides(opts, ms, &cfg).map_err(|(_, p)| p.join(" "))
}

pub fn compile_phase(opts: &Options) -> Result<Compiled, (i32, Vec<String>)> {
    let general = crate::compile::general_error;
    let spec_path = &opts.spec;
    let cfg_path = cfg_path(opts);
    let _ = spec_path;
    let ms = load_spec(opts).map_err(|e| general(e.to_string()))?;
    let cfg =
        config::parse_file(&cfg_path.to_string_lossy()).map_err(|e| (e.code, e.params.clone()))?;

    let ov = build_overrides(opts, &ms, &cfg)?;
    let user = ov.user.clone();
    // SANY semantic errors in any definition (referenced or not).
    {
        let mut check = Compiler::new(&ms, ov.clone());
        if let Err(e) = check.check_all() {
            if e.msg.starts_with("The operator ") || e.msg.starts_with("Unknown operator") {
                return Err(sany_error(e));
            }
        }
    }
    let mut comp = Compiler::new(&ms, ov);
    let name_expr = |comp: &mut Compiler, name: &str| -> Result<IrRef, (i32, Vec<String>)> {
        let e = tla_front::parser::parse_expr(name).map_err(|e| general(e.msg))?;
        let ir = comp.root_expr(&e).map_err(|e| general(e.msg.to_string()))?;
        // TLC evaluates the definition of a configuration name.
        crate::compile::mark_transparent(&ir);
        Ok(ir)
    };
    // Resolve a configuration name; unknown names are reported by SpecProcessor.
    let name_ref = |comp: &mut Compiler, name: &str| -> NameRef {
        let e = match tla_front::parser::parse_expr(name) {
            Ok(e) => e,
            Err(e) => return NameRef::Error(e.msg),
        };
        match comp.root_expr(&e) {
            Ok(ir) => {
                crate::compile::mark_transparent(&ir);
                NameRef::Ir(ir)
            }
            Err(e) => {
                let simple = name.chars().all(|c| c.is_alphanumeric() || c == '_');
                if simple
                    && e.msg.starts_with("Unknown operator")
                    && e.msg.contains(&format!("`{}'", name))
                {
                    NameRef::Undefined
                } else {
                    NameRef::Error(e.msg)
                }
            }
        }
    };
    let spec_name = cfg.get_spec().to_string();
    let names_spec = if spec_name.is_empty() {
        None
    } else {
        Some((spec_name.clone(), name_ref(&mut comp, &spec_name)))
    };
    let init = if cfg.get_init().is_empty() {
        None
    } else {
        Some((
            cfg.get_init().to_string(),
            name_ref(&mut comp, cfg.get_init()),
        ))
    };
    let next = if cfg.get_next().is_empty() {
        None
    } else {
        Some((
            cfg.get_next().to_string(),
            name_ref(&mut comp, cfg.get_next()),
        ))
    };
    let mut invariants: Vec<(String, NameRef)> = cfg
        .get_invariants()
        .iter()
        .map(|n| (n.clone(), name_ref(&mut comp, n)))
        .collect();
    // ALIAS, VIEW, SYMMETRY, POSTCONDITION, _POSSIBLE (Spec.getAliasSpec & co.).
    let mut extra = ExtraNames::default();
    {
        let def =
            |comp: &mut Compiler, kind: &str, name: &str| -> Result<IrRef, (i32, Vec<String>)> {
                match name_ref(comp, name) {
                    NameRef::Ir(ir) => Ok(ir),
                    NameRef::Undefined => Err((
                        ec::TLC_CONFIG_SPECIFIED_NOT_DEFINED,
                        vec![kind.into(), name.into()],
                    )),
                    NameRef::Error(m) => Err(general(m)),
                }
            };
        if !cfg.get_alias().is_empty() {
            let n = cfg.get_alias();
            extra.alias = Some(match name_ref(&mut comp, n) {
                // Spec.getAliasSpec looks the alias up whenever it is
                // evaluated: Tool.evalAlias turns the failure into the
                // state's _ALIASEvalError.
                // (Assert.fail's message: MP.getMessage, which -tool mode
                // wraps in STARTMSG/ENDMSG.)
                NameRef::Undefined => Ir::new(
                    IrKind::Fail(mp::get_message(
                        mp::NONE,
                        ec::TLC_CONFIG_SPECIFIED_NOT_DEFINED,
                        &["alias".to_string(), n.to_string()],
                    )),
                    Default::default(),
                    0,
                ),
                _ => def(&mut comp, "alias", n)?,
            });
        }
        if !cfg.get_view().is_empty() {
            extra.view = Some(def(&mut comp, "view function", cfg.get_view())?);
        }
        if !cfg.get_symmetry().is_empty() {
            let n = cfg.get_symmetry().to_string();
            extra.symmetry = Some((n.clone(), def(&mut comp, "symmetry function", &n)?));
        }
        for n in cfg.get_post_conditions() {
            extra
                .post_conditions
                .push((n.clone(), def(&mut comp, "post condition", n)?));
        }
        // ParameterizedSpecObj.getPostConditionSpecs: the operator of its module.
        for p in &opts.post_conditions {
            let ir = comp
                .module_op(&p.module, &p.op)
                .map_err(|e| general(e.msg.to_string()))?;
            extra.cli_post_conditions.push((p.op.clone(), ir));
        }
        if cfg.get_view().is_empty() {
            if let Some(p) = &opts.cli_view {
                let ir = comp
                    .module_op(&p.module, &p.op)
                    .map_err(|e| general(e.msg.to_string()))?;
                extra.view = Some(ir);
            }
        }
        for n in cfg.get_possible() {
            extra
                .possible
                .push((n.clone(), def(&mut comp, "possible", n)?));
        }
        for (k, e) in opts.invs.iter().enumerate() {
            let name = format!(
                "__DebuggerExpr__{}",
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_millis())
                    .unwrap_or(0) as u64
                    + k as u64
            );
            if let Some(n) = e.strip_prefix("\u{1}invlevel:") {
                let mk = |k: IrKind| {
                    let ir = Ir::new(k, Default::default(), 0);
                    ir.primed.store(false, std::sync::atomic::Ordering::Relaxed);
                    ir
                };
                let lvl = mk(IrKind::Builtin(
                    crate::builtins::Bi::TLCGet,
                    vec![mk(IrKind::Lit(Value::str("level")))],
                ));
                let ir = mk(IrKind::Builtin(
                    crate::builtins::Bi::Lt,
                    vec![lvl, mk(IrKind::Lit(Value::Int(n.parse().unwrap_or(0))))],
                ));
                invariants.push((name, NameRef::Ir(ir)));
                continue;
            }
            match tla_front::parser::parse_expr(e) {
                Ok(ast) => match comp.root_expr(&ast) {
                    Ok(ir) => invariants.push((name, NameRef::Ir(ir))),
                    Err(_) => {
                        extra.inv_error.get_or_insert_with(|| {
                            format!(
                                "Parsing or semantic analysis failed.Unknown location\nSemantic error while parsing breakpoint expression \"{}\"",
                                e
                            )
                        });
                    }
                },
                Err(_) => {
                    extra.inv_error.get_or_insert_with(|| {
                        format!(
                            "Parsing or semantic analysis failed.Syntax error while parsing breakpoint expression \"{}\"",
                            e
                        )
                    });
                }
            }
        }
    }
    let properties = cfg
        .get_properties()
        .iter()
        .map(|n| (n.clone(), name_ref(&mut comp, n)))
        .collect();
    let mut constraints = vec![];
    for c in cfg.get_constraints() {
        constraints.push(name_expr(&mut comp, c)?);
    }
    // SpecProcessor.processModelConstraints: then the command line's.
    for p in &opts.cli_constraints {
        constraints.push(
            comp.module_op(&p.module, &p.op)
                .map_err(|e| general(e.msg.to_string()))?,
        );
    }
    let mut action_constraints = vec![];
    for c in cfg.get_action_constraints() {
        action_constraints.push(name_expr(&mut comp, c)?);
    }
    // SpecProcessor.processConstantDefns: what it evaluates at startup.
    let mut plan = take_const_plan().unwrap_or_else(|| tla_front::semantic::const_defn_plan(&ms));
    // The modules of -dumpTrace & co.: their file constants are not defined
    // yet when TLC evaluates their definitions (which therefore fail).
    plan.retain(|p| !ms.injected.contains(&p.module));
    let spec = comp.finish_with_const_plan(&plan).map_err(sany_error)?;
    // A command-line constraint is its definition's body (SpecProcessor
    // evaluates `def.getBody()`), so call stacks start there.
    let n_cfg = cfg.get_constraints().len();
    for c in constraints.iter_mut().skip(n_cfg) {
        if let IrKind::Call(id, a) = &c.kind {
            if let (true, Some(b)) = (a.is_empty(), &spec.ops[*id].body) {
                *c = b.clone();
            }
        }
    }
    let mut var_locs = std::collections::HashMap::new();
    for mname in &ms.order {
        if let Some(m) = ms.modules.get(mname) {
            for u in &m.units {
                if let tla_front::ast::Unit::Variables(vs) = u {
                    for (n, sp) in vs {
                        var_locs.entry(n.clone()).or_insert_with(|| {
                            format!(
                                "line {}, col {} to line {}, col {} of module {}",
                                sp.line,
                                sp.col,
                                sp.end_line,
                                sp.end_col.saturating_sub(1),
                                m.name
                            )
                        });
                    }
                }
            }
        }
    }
    let names = ConfigNames {
        spec: names_spec,
        init,
        next,
        invariants,
        properties,
        var_locs,
    };
    Ok(Compiled {
        spec: Arc::new(spec),
        cfg,
        names,
        constraints,
        action_constraints,
        extra,
        user,
        modules: tla_front::semantic_order(&ms),
    })
}

/// The node of an initial predicate / next-state relation as the debugger
/// shows it: a configuration name (no location of its own) stands for the
/// definition's body; the initial predicate is expanded like
/// `SpecProcessor.processConfigSpec` does.
fn debug_pred(spec: &Arc<crate::compile::Spec>, ir: &IrRef) -> IrRef {
    let mut cur = ir.clone();
    for _ in 0..16 {
        let next = match &cur.kind {
            IrKind::Closed(e, _) => e.clone(),
            IrKind::Call(id, args) if args.is_empty() => match &spec.ops[*id].body {
                Some(b) => b.clone(),
                None => break,
            },
            _ => break,
        };
        cur = next;
    }
    cur
}

/// What the debugger needs to know about the spec.
fn debug_spec_info(built: &Built, opts: &Options) -> crate::debug::SpecInfo {
    use crate::debug::frame::Node;
    let spec = built.model.spec.clone();
    let mut paths = std::collections::HashMap::new();
    let mut constants = vec![];
    if let Ok(ms) = load_spec(opts) {
        let cwd = std::env::current_dir().unwrap_or_default();
        for (name, m) in &ms.modules {
            let f = Path::new(&*m.file);
            let abs = if f.is_absolute() {
                f.to_path_buf()
            } else {
                cwd.join(f)
            };
            paths.insert(name.clone(), abs.to_string_lossy().to_string());
        }
        let ov = build_overrides(opts, &ms, &built.cfg).unwrap_or_default();
        constants = debug_constants(&built.model.spec, &ms, &built.cfg, &ov);
    }
    crate::debug::SpecInfo {
        init: built.debug_init.as_ref().map(|ir| Node::of(&spec, ir)),
        next: built.debug_next.as_ref().map(|ir| Node::of(&spec, ir)),
        init_action: built
            .debug_init_action
            .as_ref()
            .map(|ir| Node::of(&spec, ir)),
        spec,
        paths,
        constants,
        opts: Some(opts.clone()),
        simulate: opts.mode == RunMode::Simulate,
        workers: opts.workers,
    }
}

/// `SpecProcessor.getConstantDefns()`: per module (sorted by name), the
/// declared constants with a value and the evaluated constant definitions.
fn debug_constants(
    spec: &Arc<crate::compile::Spec>,
    ms: &tla_front::ModuleSet,
    cfg: &config::ModelConfig,
    ov: &Overrides,
) -> Vec<(String, String, Vec<(String, Value)>)> {
    let mut per: std::collections::BTreeMap<String, Vec<(String, Value)>> = Default::default();
    // Modules with a definition among their entries (the variable's value is
    // the definitions' instance path, "" here; else the module's name).
    let mut has_def: std::collections::HashSet<String> = Default::default();
    let mut add = |m: &str, n: String, v: Value, def: bool| {
        if def {
            has_def.insert(m.to_string());
        }
        let e = per.entry(m.to_string()).or_default();
        if !e.iter().any(|(x, _)| *x == n) {
            e.push((n, v));
        }
    };
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    let const_val = |id: usize| -> Option<Value> {
        let op = &spec.ops[id];
        if let Some(v) = op.cached.get() {
            return Some(v.clone());
        }
        if !op.constant {
            return None;
        }
        let ir = Ir::new(IrKind::Call(id, vec![]), Default::default(), 0);
        crate::debug::without(|| crate::eval::eval(&ctx, &ir, &Env::empty())).ok()
    };
    // The modules sharing the root's namespace (EXTENDS): the
    // configuration's assignments apply to their constants.
    let mut extended: std::collections::HashSet<String> = Default::default();
    let mut todo = vec![ms.root.clone()];
    while let Some(n) = todo.pop() {
        if extended.insert(n.clone()) {
            if let Some(m) = ms.get(&n) {
                todo.extend(m.extends.iter().cloned());
            }
        }
    }
    for (mname, m) in &ms.modules {
        if tla_front::is_standard_module(mname) && !ms.injected.contains(mname) {
            continue;
        }
        for u in &m.units {
            if let tla_front::ast::Unit::Constants(cs) = u {
                for c in cs {
                    let sig = if c.arity == 0 {
                        c.name.clone()
                    } else {
                        format!("{}({})", c.name, vec!["_"; c.arity].join(", "))
                    };
                    if let Some(v) = ov.mod_values.get(&(mname.clone(), c.name.clone())) {
                        add(mname, sig, v.clone(), false);
                    } else if let Some(v) = spec
                        .root_values
                        .get(&c.name)
                        .or_else(|| ov.values.get(&c.name).filter(|_| extended.contains(mname)))
                    {
                        add(mname, sig, v.clone(), false);
                    } else if let Some((_, r)) =
                        cfg.get_overrides().iter().find(|(l, _)| *l == c.name)
                    {
                        if let Some(&id) = spec.root_ops.get(r) {
                            if let Some(v) = const_val(id) {
                                add(mname, r.clone(), v, true);
                            }
                        }
                    }
                }
            }
        }
    }
    for (id, op) in spec.ops.iter().enumerate() {
        if !op.constant
            || op.nargs != 0
            || op.body.is_none()
            || op.name.contains('!')
            || op.subst_of.is_some()
        {
            continue;
        }
        let m = spec
            .module_names
            .get(op.module as usize)
            .cloned()
            .unwrap_or_default();
        if tla_front::is_standard_module(&m) || m.starts_with("__") {
            continue;
        }
        if let Some(v) = const_val(id) {
            add(&m, op.name.clone(), v, true);
        }
    }
    per.into_iter()
        .filter(|(_, v)| !v.is_empty())
        .map(|(m, v)| {
            let label = if has_def.contains(&m) {
                String::new()
            } else {
                m.clone()
            };
            (m, label, v)
        })
        .collect()
}

/// `SpecProcessor.processConstantDefns` for one definition: if it is
/// constant-level and has no value yet, evaluate it (`evalConstantDefn`:
/// no state, no cost model, not in the debugger) and cache the
/// deep-normalized value; a failure is swallowed.
/// `RecordValue.<clinit>`: Java loads the class when it creates its first
/// record, which during startup can only be in a constant definition. The
/// port folds record literals of constants at compile time (they are never
/// built by `eval`): intern the class's strings before evaluating a
/// definition whose body has a record literal.
fn note_record_literals(ir: &IrRef) {
    fn has(ir: &IrRef) -> bool {
        if matches!(ir.kind, crate::ir::IrKind::Record(..)) {
            return true;
        }
        let mut any = false;
        crate::compile::for_children(ir, &mut |c| any = any || has(c));
        any
    }
    if has(ir) {
        crate::value::record_value_clinit();
    }
}

/// See [`note_record_literals`]: a definition's value can hold a record
/// built otherwise (by an operator).
fn note_records(v: &Value) {
    fn has(v: &Value, depth: usize) -> bool {
        depth < 64
            && match v {
                Value::Record(_) => true,
                Value::Set(xs) | Value::Tuple(xs) => xs.iter().any(|x| has(x, depth + 1)),
                Value::Fcn(f) => f.values.iter().any(|x| has(x, depth + 1)),
                _ => false,
            }
    }
    if has(v, 0) {
        crate::value::record_value_clinit();
    }
}

fn eval_constant_defn(spec: &Arc<Spec>, id: crate::ir::OpId) {
    let op = &spec.ops[id];
    if op.subst_of.is_some() || op.cached.get().is_some() {
        return;
    }
    // A function definition `f[x \in S] == e` (OPCODE_rfs / nrfs): its value
    // is cached too (a FcnRcdValue unless TLC keeps the FcnLambdaValue).
    let ir = match (&op.body, &op.fcn) {
        (Some(b), None) if op.constant => b.clone(),
        (_, Some((bounds, body)))
            if op.nargs == 0
                && !body.uses_state()
                && !body.is_primed()
                && bounds.iter().all(|b| !b.set().uses_state()) =>
        {
            Ir::new(IrKind::RecFcn(id), op.span, op.module)
        }
        _ => return,
    };
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    note_record_literals(&ir);
    let r = crate::modules::with_const_defn_eval(|| {
        crate::debug::without(|| {
            crate::coverage::with_cur(crate::coverage::NONE, || {
                crate::eval::eval(&ctx, &ir, &Env::empty())
                    .and_then(crate::eval::eager_constant_value)
            })
        })
    });
    if let Ok(v) = r {
        if matches!(v, Value::FcnLambda(_)) && op.fcn.is_some() {
            // A recursive function stays a FcnLambdaValue: nothing to cache.
            return;
        }
        note_records(&v);
        let v = v.deep_normalize().unwrap_or(v);
        v.make_immortal();
        if op.cached.set(v).is_ok() {
            op.startup_value
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

/// Process the configuration (SpecProcessor.processConfig) and build the model.
pub fn process_phase(mut c: Compiled, opts: &Options) -> Result<Built, (i32, Vec<String>)> {
    // SpecProcessor.processModuleOverrides (after "Starting..."): it loads
    // the Java class of each module that has one and interns the names of
    // its methods.
    for m in &c.modules {
        if let Some((_, names)) = tla_front::intern_java::MODULE_OVERRIDES
            .iter()
            .find(|(n, _)| n == m)
        {
            tla_front::intern::intern_all(names);
        }
    }
    if let Some(u) = &c.user {
        u.print()?;
    }
    let spec = c.spec;
    // SpecProcessor.processConstantDefns (see `tla_front::ConstPlanEntry`):
    // per module, `CONSTANT C <- D` evaluates D (a genuinely non-constant D
    // is reported, GitHub #1109), then every constant-level zero-arity
    // definition without a value yet is evaluated and its value cached;
    // failures are swallowed (the definition is evaluated where it is used).
    let overrides: Vec<(String, String)> = c
        .cfg
        .get_overrides()
        .iter()
        .map(|(l, r)| (l.clone(), r.clone()))
        .collect();
    for (entry, op) in &spec.const_plan {
        if !entry.constant {
            if let Some(id) = *op {
                eval_constant_defn(&spec, id);
            }
            continue;
        }
        let Some((l, r)) = overrides.iter().find(|(l, _)| *l == entry.name) else {
            continue;
        };
        if !spec.consts.iter().any(|k| k == l) {
            continue;
        }
        let Some(&id) = spec.root_ops.get(r) else {
            continue;
        };
        let op = &spec.ops[id];
        let Some(body) = op.body.as_ref() else {
            continue;
        };
        if op.nargs != 0 {
            continue;
        }
        let ctx = Ctx::new(&spec, StateView::None, StateView::None);
        if !body.uses_state() {
            note_record_literals(body);
            // evalConstantDefn(D) at startup (memoized like any constant
            // definition): only TLCRuntimeExceptions and EvalExceptions are
            // caught (and swallowed for a constant-level D, which is then
            // evaluated where it is used); any other exception (e.g.
            // ValueVec's WrongInvocationException) escapes to TLC's
            // top-level handler. (D's body is evaluated again: Java's
            // evalConstantDefn does not look at D's cached value.)
            let r = crate::modules::with_const_defn_eval(|| {
                crate::debug::without(|| {
                    crate::coverage::with_cur(crate::coverage::NONE, || {
                        crate::eval::eval(&ctx, body, &Env::empty())
                    })
                })
            });
            match r {
                Ok(v) => {
                    note_records(&v);
                    if !op.constant {
                        continue;
                    }
                    let v = v.deep_normalize().unwrap_or(v);
                    v.make_immortal();
                    if op.cached.set(v).is_ok() {
                        op.startup_value
                            .store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                }
                Err(e) => {
                    if !e.is_stateful() {
                        return Err((
                            ec::GENERAL,
                            vec![mp::ec_general_msg(
                                "",
                                e.exception_class(),
                                Some(&crate::checker::error_text(&e)),
                            )],
                        ));
                    }
                }
            }
            continue;
        }
        let res = crate::modules::with_const_defn_eval(|| {
            crate::debug::without(|| crate::eval::eval(&ctx, body, &Env::empty()))
        });
        if let Err(e) = res {
            let addendum = if e.eval_exception {
                String::new()
            } else {
                format!(" - specifically: {}", crate::checker::error_text(&e))
            };
            return Err((
                ec::TLC_CONFIG_SUBSTITUTION_NON_CONSTANT,
                vec![l.clone(), r.clone(), addendum],
            ));
        }
    }
    // SpecProcessor.processConfig (after processConstantDefns, so e.g. the
    // constant-level-invariant warning follows any PrintT output of the
    // startup evaluation).
    let p = specproc::process(&spec, &c.names)?;
    // SpecProcessor.processConfig creates the first `Action` (Action.<clinit>)
    // for an invariant, the initial predicate or next-state relation, the
    // specification, or a property.
    let cfg = &c.cfg;
    if !cfg.invariants.is_empty()
        || !cfg.get_init().is_empty()
        || !cfg.get_next().is_empty()
        || !cfg.get_spec().is_empty()
        || !cfg.properties.is_empty()
    {
        tla_front::intern::intern_all(tla_front::intern_java::ACTION);
    }
    // SpecProcessor.processModelConstraints / processActionConstraints: a
    // configuration constraint whose definition processConstantDefns turned
    // into a value is dropped if TRUE and rejected otherwise.
    for (kind, list, names) in [
        ("constraint", &mut c.constraints, c.cfg.get_constraints()),
        (
            "action constraint",
            &mut c.action_constraints,
            c.cfg.get_action_constraints(),
        ),
    ] {
        let mut keep = Vec::with_capacity(list.len());
        for (i, ir) in list.drain(..).enumerate() {
            if let (Some(name), IrKind::Call(id, a)) = (names.get(i), &ir.kind) {
                // (A substituted name `c <- d` keeps d's OpDefNode.)
                if a.is_empty() && spec.ops[*id].constant && spec.ops[*id].subst_of.is_none() {
                    let ctx = Ctx::new(&spec, StateView::None, StateView::None);
                    match crate::eval::eval(&ctx, &ir, &Env::empty()) {
                        Ok(Value::Bool(true)) => continue,
                        Ok(v) => {
                            return Err((
                                ec::TLC_CONFIG_ID_HAS_VALUE,
                                vec![kind.into(), name.clone(), crate::value::ppr(&v)],
                            ))
                        }
                        Err(_) => {}
                    }
                }
            }
            keep.push(ir);
        }
        *list = keep;
    }
    // TLCStateInfo.toInfo of an initial state (TLCStateMutExt): the last
    // initial predicate's name and location.
    let init_label = match p.init_preds.last() {
        Some((ir, _)) => match &ir.kind {
            IrKind::Call(id, args) if args.is_empty() && spec.ops[*id].body.is_some() => {
                let op = &spec.ops[*id];
                format!(
                    "<{} {}>",
                    op.name,
                    location(&spec, op.body.as_ref().unwrap())
                )
            }
            _ => format!("<Initial predicate {}>", location(&spec, ir)),
        },
        None => "<Initial predicate>".into(),
    };
    let debug_init_action = p.init_preds.last().map(|(ir, _)| match &ir.kind {
        IrKind::Call(id, args) if args.is_empty() && spec.ops[*id].body.is_some() => {
            spec.ops[*id].body.clone().unwrap()
        }
        _ => ir.clone(),
    });
    let init_ir = if p.init_preds.is_empty() {
        // No initial predicate: TLC generates no initial states (Tool.getInitStates).
        let f = Ir::new(IrKind::Lit(Value::Bool(false)), Default::default(), 0);
        f.primed.store(false, std::sync::atomic::Ordering::Relaxed);
        f
    } else {
        let mut irs = vec![];
        for (ir, env) in &p.init_preds {
            if !env.is_empty() && has_free_locals(ir) {
                // Keep the conjunct's own context (Java: each init Action has a Context).
                let c = Ir::new(IrKind::Closed(ir.clone(), env.clone()), ir.span, ir.module);
                c.primed
                    .store(ir.is_primed(), std::sync::atomic::Ordering::Relaxed);
                irs.push(c);
                continue;
            }
            irs.push(ir.clone());
        }
        and_of(irs)
    };
    if crate::debug::configured() {
        // SpecProcessor expands the initial predicates (zero-arity
        // definitions) and Tool generates them one after the other: the
        // debugger has no frames for the list or the names.
        if !p.init_preds.iter().any(|(ir, _)| Arc::ptr_eq(ir, &init_ir)) {
            crate::compile::mark_transparent(&init_ir);
        }
        for (ir, _) in &p.init_preds {
            let mut cur = ir.clone();
            for _ in 0..16 {
                let next = match &cur.kind {
                    IrKind::Closed(e, _) => e.clone(),
                    IrKind::Call(id, args) if args.is_empty() => match &spec.ops[*id].body {
                        Some(b) => b.clone(),
                        None => break,
                    },
                    _ => break,
                };
                crate::compile::mark_transparent(&cur);
                cur = next;
            }
        }
    }
    let mut actions = vec![];
    if let Some((n, env)) = &p.next {
        split_actions(&spec, n, env, None, &mut actions);
        if let Some(loc) = p.next_in_subst {
            // Tool.getActions on the SubstInNode: a single unnamed action
            // located at the INSTANCE (it is not split further).
            if actions.len() == 1 && actions[0].loc.is_some() {
                actions[0].name = None;
            } else {
                actions = vec![crate::checker::Action {
                    name: None,
                    params: vec![],
                    ir: n.clone(),
                    env: env.clone(),
                    loc: Some(loc),
                    op: None,
                    dbg_ctx: Arc::new(vec![]),
                }];
            }
        }
    }
    let triple = |v: &[TemporalPred]| -> Vec<(String, IrRef, Env)> {
        v.iter()
            .map(|t| (t.name.clone(), t.ir.clone(), t.env.clone()))
            .collect()
    };
    let cnames =
        |v: &[TemporalPred]| -> Vec<String> { v.iter().map(|t| t.cname.clone()).collect() };
    let spec_names = Arc::new([
        cnames(&p.invariants),
        cnames(&p.implied_inits),
        cnames(&p.implied_actions),
    ]);
    let check_deadlock = opts.check_deadlock && c.cfg.get_check_deadlock();
    let spec_name = c.cfg.get_spec().to_string();
    let spec_loc = spec
        .root_ops
        .get(&spec_name)
        .map(|&id| specproc::op_location(&spec, id))
        .unwrap_or_default();
    let debug_init = p.init_preds.first().map(|(ir, _)| debug_pred(&spec, ir));
    // A configuration name (compiled from its text: line 1) stands for the
    // definition's body; `[][Next]_v` keeps its `Next` node.
    let debug_next = p.next.as_ref().map(|(ir, _)| {
        // A configuration name (NEXT Next): its definition.
        if ir.span.line <= 1 || crate::compile::is_transparent(ir) {
            debug_pred(&spec, ir)
        } else {
            ir.clone()
        }
    });
    let model = Model {
        spec,
        init: init_ir,
        actions,
        invariants: triple(&p.invariants),
        implied_actions: triple(&p.implied_actions),
        implied_inits: triple(&p.implied_inits),
        constraints: c.constraints,
        action_constraints: c.action_constraints,
        check_deadlock,
        fp: Fp64::new(opts.fp_index),
        init_subst_loc: p.init_subst_loc,
    };
    crate::eval::runtime()
        .checker
        .store(true, std::sync::atomic::Ordering::Relaxed);
    crate::eval::callstack::set_inst_frames(&model.spec, &p.prop_preds);
    Ok(Built {
        model,
        cfg: c.cfg,
        temporals: p.temporals,
        implied_temporals: p.implied_temporals,
        spec_name,
        spec_loc,
        extra: c.extra,
        init_label,
        debug_init,
        debug_next,
        debug_init_action,
        prop_preds: p.prop_preds,
        spec_names,
    })
}

pub fn build(opts: &Options) -> Result<Built, (i32, Vec<String>)> {
    let c = compile_phase(opts)?;
    process_phase(c, opts)
}

fn and_of(mut v: Vec<IrRef>) -> IrRef {
    if v.len() == 1 {
        return v.pop().unwrap();
    }
    let span = v[0].span;
    let m = v[0].module;
    let ir = Ir::new(IrKind::And(v), span, m);
    ir.primed.store(false, std::sync::atomic::Ordering::Relaxed);
    ir
}

/// The source text of the (single-line) expression `ir`
/// (`SyntaxTreeNode.getHumanReadableImage` of an identifier).
fn source_image(spec: &Spec, ir: &IrRef, opts: &Options) -> Option<String> {
    let sp = ir.span;
    if sp.line != sp.end_line || sp.col == 0 || sp.end_col <= sp.col {
        return None;
    }
    let mname = spec.module_names.get(ir.module as usize)?;
    let ms = load_spec(opts).ok()?;
    let md = ms.get(mname)?;
    let text = std::fs::read_to_string(&*md.file).ok()?;
    let line: Vec<char> = text.lines().nth(sp.line as usize - 1)?.chars().collect();
    let img: String = line
        .get(sp.col as usize - 1..sp.end_col as usize - 1)?
        .iter()
        .collect();
    Some(img.trim().to_string())
}

/// Location of the body of a zero-arity definition `ir` refers to (or of `ir`).
fn def_body_location(spec: &Spec, ir: &IrRef) -> String {
    match &ir.kind {
        IrKind::Call(id, args) if args.is_empty() => match &spec.ops[*id].body {
            Some(b) => location(spec, b),
            None => location(spec, ir),
        },
        _ => location(spec, ir),
    }
}

/// `Tool.getSymmetryPerms`: the permutation group generated by the
/// SYMMETRY set (plus the TLC_SYMMETRY_SET_TOO_SMALL warning).
/// A symmetry permutation as (from, to) pairs.
type Perm = Vec<(Value, Value)>;

fn symmetry_perms(
    spec: &Arc<Spec>,
    cfg: &ModelConfig,
    name: &str,
    ir: &IrRef,
    opts: &Options,
) -> Result<Vec<Perm>, (i32, Vec<String>)> {
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    let gen_err = |m: &str| (ec::GENERAL, vec![m.to_string()]);
    let fcns = crate::eval::eval(&ctx, ir, &Env::empty()).map_err(|e| {
        (
            e.code.unwrap_or(ec::GENERAL),
            if e.code.is_some() {
                e.params.clone()
            } else {
                vec![e.msg.clone()]
            },
        )
    })?;
    let elems = match &fcns {
        Value::Set(_) | Value::Interval(..) => fcns.to_set_vec().map_err(|e| gen_err(&e.msg))?,
        _ => {
            return Err(gen_err(&format!(
                "The symmetry operator must specify a set of functions.\n{}",
                def_body_location(spec, ir)
            )))
        }
    };
    let mut gens: Vec<Vec<(Value, Value)>> = vec![];
    for f in elems.iter() {
        let (dom, vals) = match f.to_fcn_parts() {
            Ok(Some(p)) => p,
            _ => return Err(gen_err("The symmetry values must be function records.")),
        };
        let mut perm = vec![];
        for (d, r) in dom.into_iter().zip(vals) {
            match (&d, &r) {
                (Value::Model(a), Value::Model(b)) => {
                    if a.name != b.name {
                        perm.push((d.clone(), r.clone()));
                    }
                }
                _ => {
                    return Err(gen_err(
                        "Symmetry function must have model values as domain and range.",
                    ))
                }
            }
        }
        gens.push(perm);
    }
    // Arguments of the body (e.g. Permutations(A) \cup Permutations(B)).
    let body = match &ir.kind {
        IrKind::Call(id, a) if a.is_empty() => {
            spec.ops[*id].body.clone().unwrap_or_else(|| ir.clone())
        }
        _ => ir.clone(),
    };
    let args: Vec<IrRef> = match &body.kind {
        IrKind::Builtin(_, a) | IrKind::Call(_, a) => a.clone(),
        _ => vec![],
    };
    let arg_name = |a: &IrRef| -> String {
        let inner = match &a.kind {
            IrKind::Builtin(crate::builtins::Bi::Permutations, x) if x.len() == 1 => x[0].clone(),
            _ => a.clone(),
        };
        // Tool.addToSubTwoSizedSymmetrySetList: the argument's image
        // (`Permutations(S)` -> `S`), e.g. a CONSTANT's name.
        let n = match &inner.kind {
            IrKind::Call(id, x) if x.is_empty() => spec.ops[*id].name.clone(),
            _ => {
                source_image(spec, &inner, opts).unwrap_or_else(|| def_body_location(spec, &inner))
            }
        };
        cfg.get_overriden_spec_name_for_config_name(&n)
            .map(|s| s.to_string())
            .unwrap_or(n)
    };
    let mut offenders: Vec<String> = vec![];
    let nontrivial: Vec<&Vec<(Value, Value)>> = gens.iter().filter(|p| !p.is_empty()).collect();
    if args.len() >= elems.len() {
        for a in &args {
            offenders.push(arg_name(a));
        }
    } else {
        let members: Vec<&Value> = nontrivial
            .iter()
            .flat_map(|p| p.iter().map(|(d, _)| d))
            .collect();
        for a in &args {
            let set = match &a.kind {
                IrKind::Builtin(crate::builtins::Bi::Permutations, x) if x.len() == 1 => {
                    crate::eval::eval(&ctx, &x[0], &Env::empty()).ok()
                }
                _ => None,
            };
            if let Some(sv) = set {
                let found = sv
                    .to_set_vec()
                    .map(|v| {
                        v.iter().any(|e| {
                            matches!(e, Value::Model(_))
                                && members.iter().any(|m| m.equals(e).unwrap_or(false))
                        })
                    })
                    .unwrap_or(false);
                if !found {
                    offenders.push(arg_name(a));
                }
            }
        }
    }
    if !offenders.is_empty() {
        let many = offenders.len() > 1;
        let _ = mp::print_warning(
            ec::TLC_SYMMETRY_SET_TOO_SMALL,
            &[
                if many { "s" } else { "" }.into(),
                offenders.join(", and "),
                if many { "have" } else { "has" }.into(),
                if many { "" } else { "s" }.into(),
            ],
        );
        if args.len() >= elems.len() {
            return Ok(vec![]);
        }
    }
    let _ = name;
    // Close the generators under composition (MVPerms.permutationSubgroup).
    let key = |p: &Vec<(Value, Value)>| -> String {
        let mut v: Vec<String> = p.iter().map(|(a, b)| format!("{}>{}", a, b)).collect();
        v.sort();
        v.join(",")
    };
    let apply = |p: &Vec<(Value, Value)>, x: &Value| -> Value {
        p.iter()
            .find(|(a, _)| a.equals(x).unwrap_or(false))
            .map(|(_, b)| b.clone())
            .unwrap_or_else(|| x.clone())
    };
    let mut seen = std::collections::HashSet::new();
    let mut group: Vec<Vec<(Value, Value)>> = vec![];
    for g in nontrivial {
        if seen.insert(key(g)) {
            group.push(g.clone());
        }
    }
    let ngen = group.len();
    let mut from = 0;
    loop {
        let to = group.len();
        for i in 0..ngen {
            for j in from..to {
                let (p1, p2) = (group[i].clone(), group[j].clone());
                let mut dom: Vec<Value> = p1.iter().map(|x| x.0.clone()).collect();
                for (a, _) in &p2 {
                    if !dom.iter().any(|d| d.equals(a).unwrap_or(false)) {
                        dom.push(a.clone());
                    }
                }
                let mut comp = vec![];
                for d in dom {
                    let r = apply(&p1, &apply(&p2, &d));
                    if !r.equals(&d).unwrap_or(false) {
                        comp.push((d, r));
                    }
                }
                if !comp.is_empty() && seen.insert(key(&comp)) {
                    group.push(comp);
                }
            }
        }
        if group.len() == to {
            break;
        }
        from = to;
    }
    Ok(group)
}

/// `RecordValue(Location)`.
fn location_record(spec: &Spec, ir: &Ir) -> Value {
    span_record(spec, ir.span, ir.module)
}

/// `RecordValue(Location)` of a span in module `module`.
fn span_record(spec: &Spec, sp: tla_front::ast::Span, module: u32) -> Value {
    let i = |n: u32| Value::Int(n as i32);
    Value::record(vec![
        (crate::value::intern("beginLine"), i(sp.line)),
        (crate::value::intern("beginColumn"), i(sp.col)),
        (crate::value::intern("endLine"), i(sp.end_line)),
        (
            crate::value::intern("endColumn"),
            i(sp.end_col.saturating_sub(1)),
        ),
        (
            crate::value::intern("module"),
            Value::str(
                spec.module_names
                    .get(module as usize)
                    .map(|s| s.as_str())
                    .unwrap_or("?"),
            ),
        ),
    ])
}

/// `RecordValue(Action)`: [name |-> .., location |-> ..].
fn action_record(spec: &Spec, name: Option<&str>, ir: &Ir) -> Value {
    Value::record(vec![
        (
            crate::value::intern("name"),
            Value::str(name.unwrap_or("UnnamedAction")),
        ),
        (crate::value::intern("location"), location_record(spec, ir)),
    ])
}

/// `RecordValue(Action, COVERAGE, coverage)` (TLCGetSet.action2Value &
/// co.): the action record with its coverage counts.
fn with_coverage(rec: Value, fields: Vec<(&str, u64)>) -> Value {
    let Value::Record(r) = &rec else { return rec };
    let mut fs: Vec<(crate::value::IStr, Value)> = r
        .names
        .iter()
        .cloned()
        .zip(r.values.iter().cloned())
        .collect();
    let cov = Value::record(
        fields
            .into_iter()
            .map(|(n, v)| {
                (
                    crate::value::intern(n),
                    Value::Int(v.min(i32::MAX as u64) as i32),
                )
            })
            .collect(),
    );
    fs.push((crate::value::intern("coverage"), cov));
    Value::record(fs)
}

/// The declarations (`OpDeclNode` locations) of the variables of module `md`.
fn collect_var_decls(
    md: &tla_front::ast::Module,
    module: u32,
    out: &mut std::collections::HashMap<String, (tla_front::ast::Span, u32)>,
) {
    for u in &md.units {
        if let tla_front::ast::Unit::Variables(vs) = u {
            for (v, sp) in vs {
                out.entry(v.clone()).or_insert((*sp, module));
            }
        }
    }
}

/// The declarations of the spec's variables.
fn var_decls(
    spec: &Spec,
    opts: &Options,
) -> std::collections::HashMap<String, (tla_front::ast::Span, u32)> {
    let mut out = Default::default();
    if let Ok(ms) = load_spec(opts) {
        for (i, n) in spec.module_names.iter().enumerate() {
            if let Some(md) = ms.get(n) {
                collect_var_decls(md, i as u32, &mut out);
            }
        }
    }
    out
}

/// Build TLC's cost model (`CostModelCreator.create`).
fn create_cost_model(built: &Built, opts: &Options) {
    let m = &built.model;
    let spec = &m.spec;
    // Source texts (left-hand sides of definitions, `$Pair` locations) and
    // the variables' declarations.
    let mut sources: Vec<Option<String>> = vec![None; spec.module_names.len()];
    let mut display_names = spec.module_names.clone();
    let mut var_decls: std::collections::HashMap<String, (tla_front::ast::Span, u32)> =
        Default::default();
    if let Ok(ms) = load_spec(opts) {
        for (i, n) in spec.module_names.iter().enumerate() {
            if let Some(md) = ms.get(n) {
                sources[i] = std::fs::read_to_string(&*md.file).ok();
                // Locations in an inner module name the enclosing module.
                for (outer, om) in &ms.modules {
                    if om
                        .units
                        .iter()
                        .any(|u| matches!(u, tla_front::ast::Unit::Module(im) if im.name == *n))
                    {
                        display_names[i] = outer.clone();
                    }
                }
                collect_var_decls(md, i as u32, &mut var_decls);
            }
        }
    }
    let inits = match &m.init.kind {
        IrKind::And(items) if items.len() > 1 && items[0].span == m.init.span => items.clone(),
        IrKind::Lit(Value::Bool(false)) if m.init.span == Default::default() => vec![],
        _ => vec![m.init.clone()],
    };
    // (predicate, operator) of a named property: the definition's body.
    let named = |name: &str, ir: &IrRef| -> (IrRef, Option<OpId>) {
        if let Some(&id) = spec.root_ops.get(name) {
            if let Some(b) = &spec.ops[id].body {
                if std::sync::Arc::ptr_eq(b, ir) {
                    return (ir.clone(), Some(id));
                }
            }
        }
        crate::coverage::unwrap_pred(spec, ir)
    };
    let key = |ir: &IrRef| std::sync::Arc::as_ptr(ir) as *const u8 as usize;
    // A configuration invariant is the definition's body; one from a
    // property (`[]P`) is the predicate itself (`new Action(boxArg, c)`).
    let firsts = |v: &[(String, IrRef, Env)]| {
        v.iter()
            .map(|x| match built.prop_preds.contains_key(&key(&x.1)) {
                true => (x.1.clone(), None),
                false => named(&x.0, &x.1),
            })
            .collect()
    };
    // A property inside an INSTANCE with substitutions is a SubstInNode,
    // located at the INSTANCE.
    let mut pred_locs = std::collections::HashMap::new();
    for x in &m.invariants {
        if let Some(Some(l)) = built.prop_preds.get(&key(&x.1)) {
            pred_locs.insert(key(&x.1), *l);
        }
    }
    for x in m.implied_inits.iter().chain(&m.implied_actions) {
        if let Some(Some(l)) = built.prop_preds.get(&key(&x.1)) {
            pred_locs.insert(key(&named(&x.0, &x.1).0), *l);
        }
    }
    let unwrap = |v: &[IrRef]| {
        v.iter()
            .map(|x| crate::coverage::unwrap_pred(spec, x))
            .collect()
    };
    crate::coverage::create(crate::coverage::Actions {
        spec,
        inits,
        actions: m.actions.iter().map(|a| (a.ir.clone(), a.op)).collect(),
        invariants: firsts(&m.invariants),
        action_constraints: unwrap(&m.action_constraints),
        constraints: unwrap(&m.constraints),
        // Implied properties are actions without a declaration.
        implied_inits: m
            .implied_inits
            .iter()
            .map(|x| (named(&x.0, &x.1).0, None))
            .collect(),
        implied_actions: m
            .implied_actions
            .iter()
            .map(|x| (named(&x.0, &x.1).0, None))
            .collect(),
        vars: spec
            .vars
            .iter()
            .map(|v| {
                let (sp, md) = var_decls.get(v.as_str()).copied().unwrap_or_default();
                (v.to_string(), sp, md)
            })
            .collect(),
        sources,
        display_names,
        pred_locs,
    });
}

/// The `TLCGet("spec")` record (TLCGetSet.TLCGetStringValue).
fn spec_info_value(
    model: &crate::checker::Model,
    temporals: &[TemporalPred],
    implied_temporals: &[TemporalPred],
    spec_names: &[Vec<String>; 3],
    opts: &Options,
) -> Value {
    let m = model;
    let spec = &m.spec;
    let decls = var_decls(spec, opts);
    let set = |v: Vec<Value>| Value::set_from(v).unwrap_or_else(|_| Value::empty_set());
    let body = |ir: &IrRef| -> IrRef {
        match &ir.kind {
            IrKind::Call(id, a) if a.is_empty() => {
                spec.ops[*id].body.clone().unwrap_or_else(|| ir.clone())
            }
            _ => ir.clone(),
        }
    };
    // constraint2Value: a constraint named in the configuration is its
    // definition (`RecordValue(OpDefNode)`), others an unnamed action.
    let constraint = |c: &IrRef| -> Value {
        match &c.kind {
            // With coverage, CostModelCreator replaced the OpDefNode by an
            // Action (RecordValue(Action): the body's location).
            IrKind::Call(id, a) if a.is_empty() && crate::coverage::on() => {
                action_record(spec, Some(&spec.ops[*id].name), &body(c))
            }
            IrKind::Call(id, a) if a.is_empty() => {
                let op = &spec.ops[*id];
                Value::record(vec![
                    (crate::value::intern("name"), Value::str(&op.name)),
                    (
                        crate::value::intern("location"),
                        span_record(spec, op.span, op.module),
                    ),
                ])
            }
            _ => action_record(spec, None, &body(c)),
        }
    };
    use crate::coverage as cov;
    let covm = |f: &dyn Fn(&cov::Model) -> Vec<u32>| -> Vec<u32> {
        if cov::on() {
            cov::with_model(|m| f(m)).unwrap_or_default()
        } else {
            vec![]
        }
    };
    // TLCGetSet.property2Value: [count |-> getChild().getPrimary()].
    let prop = |rec: Value, roots: &[u32], i: usize| -> Value {
        match roots.get(i) {
            Some(r) => with_coverage(rec, vec![("count", cov::counts(cov::first_child(*r)).0)]),
            None => rec,
        }
    };
    // RecordValue(Action): the Action's name is the configuration's name.
    let named = |v: &[(String, IrRef, Env)], names: &[String], roots: Vec<u32>| {
        set(v
            .iter()
            .enumerate()
            .map(|(i, (n, ir, _))| {
                let n = names.get(i).unwrap_or(n);
                prop(action_record(spec, Some(n), &body(ir)), &roots, i)
            })
            .collect())
    };
    let temporal = |v: &[TemporalPred], named: bool| {
        set(v
            .iter()
            .map(|t| action_record(spec, if named { Some(&t.name) } else { None }, &t.ir))
            .collect())
    };
    let inits = match &m.init.kind {
        IrKind::And(items) => items.clone(),
        _ => vec![m.init.clone()],
    };
    let k = crate::value::intern;
    Value::record(vec![
        (
            k("inits"),
            set(inits
                .iter()
                .enumerate()
                .map(|(i, ir)| {
                    let rec = match &ir.kind {
                        IrKind::Call(id, a) if a.is_empty() => {
                            action_record(spec, Some(&spec.ops[*id].name), &body(ir))
                        }
                        _ => action_record(spec, None, ir),
                    };
                    // TLCGetSet.init2Value
                    match covm(&|m| m.inits.clone()).get(i) {
                        Some(r) => {
                            let (p, s) = cov::counts(*r);
                            with_coverage(rec, vec![("generated", p + s), ("distinct", p)])
                        }
                        None => rec,
                    }
                })
                .collect()),
        ),
        (
            k("actions"),
            set(m
                .actions
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let rec = action_record(spec, a.name.as_deref(), &a.ir);
                    // TLCGetSet.action2Value
                    match covm(&|m| m.actions.clone()).get(i) {
                        Some(r) => {
                            let (p, s) = cov::counts(*r);
                            with_coverage(rec, vec![("generated", p), ("distinct", s)])
                        }
                        None => rec,
                    }
                })
                .collect()),
        ),
        (k("temporals"), temporal(temporals, false)),
        (
            k("invariants"),
            named(
                &m.invariants,
                &spec_names[0],
                covm(&|m| m.invariants.clone()),
            ),
        ),
        (
            k("impliedinits"),
            named(
                &m.implied_inits,
                &spec_names[1],
                covm(&|m| m.implied_inits.clone()),
            ),
        ),
        (k("impliedtemporals"), temporal(implied_temporals, true)),
        (
            k("variables"),
            set(spec
                .vars
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    // RecordValue(OpDeclNode): name and declaration.
                    let mut fs = vec![(k("name"), Value::str(v.as_str()))];
                    if let Some((sp, md)) = decls.get(v.as_str()) {
                        fs.push((k("location"), span_record(spec, *sp, *md)));
                    }
                    let rec = Value::record(fs);
                    // TLCGetSet.variable2Value
                    match cov::var_distinct(i).filter(|_| cov::on()) {
                        Some(d) => with_coverage(rec, vec![("distinct", d.max(0) as u64)]),
                        None => rec,
                    }
                })
                .collect()),
        ),
        (
            k("actionconstraints"),
            set(m.action_constraints.iter().map(constraint).collect()),
        ),
        (
            k("constraints"),
            set(m.constraints.iter().map(constraint).collect()),
        ),
        (
            k("impliedactions"),
            named(
                &m.implied_actions,
                &spec_names[2],
                covm(&|m| m.implied_actions.clone()),
            ),
        ),
    ])
}

/// Configure VIEW, SYMMETRY, ALIAS, POSTCONDITION, _POSSIBLE, -continue and
/// -debugger for this run (Tool constructor: TLCStateMut.setTool).
/// SpecProcessor.processConfigPossible implements POSSIBLE with a module it
/// generates and parses (its operators' names end in the current time in
/// milliseconds, `ModuleNode.generateUnusedName`): its token images take
/// their `UniqueString` tokens. If the spec does not load `_Possible`, it is
/// loaded then (with the modules it needs), and the method names of the
/// Java classes of the modules are interned (`processModuleOverrides`). (The
/// port checks POSSIBLE natively; the module is parsed only for the tokens.)
fn intern_possible_module<'a>(
    opts: &Options,
    loaded: &[String],
    names: impl Iterator<Item = &'a str> + Clone,
) {
    let millis = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let root = opts
        .spec
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut ac = String::new();
    for n in names.clone() {
        ac.push_str(&format!(
            "_PossibleAC_{n}_{millis} == _Track({n}, \"{n}\")\n\n"
        ));
    }
    let mut pc = String::new();
    for n in names {
        pc.push_str(&format!(
            "_PossiblePC_{n}_{millis} == _CheckName(\"{n}\")\n\n"
        ));
    }
    let src = format!(
        "---- MODULE _PossibleModule_{millis} ----\nEXTENDS {root}, _Possible\n\n{ac}{pc}\n\n===="
    );
    let Ok(m) = tla_front::parser::parse_module_interning(&src, "") else {
        return;
    };
    if loaded.iter().any(|n| n == "_Possible") {
        return;
    }
    // TLCDebuggerExpression.resolveDependencies parses the modules that are
    // not loaded yet, then the Generator analyzes them: the strings of the
    // analysis are interned by loading the module set again (which interns
    // no new token images).
    let dir = match opts.spec.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => std::path::PathBuf::from("."),
    };
    let mut sp = vec![dir];
    sp.extend(opts.extra_paths.iter().cloned());
    sp.extend(tla_front::library_paths());
    let mut done: std::collections::HashSet<String> = loaded.iter().cloned().collect();
    let deps: Vec<String> = m.extends.clone();
    tla_front::resolve_dependencies(&deps, &mut done, &sp, &opts.spec);
    let Ok(set) = tla_front::load_generated(m, sp, &opts.spec) else {
        return;
    };
    for n in tla_front::semantic_order(&set) {
        if let Some((_, names)) = tla_front::intern_java::MODULE_OVERRIDES
            .iter()
            .find(|(m, _)| *m == n)
        {
            tla_front::intern::intern_all(names);
        }
    }
}

pub fn setup_features(built: &Built, opts: &Options) -> Result<(), (i32, Vec<String>)> {
    let spec = &built.model.spec;
    let ex = &built.extra;
    let mut f = crate::checker::Features {
        alias: ex.alias.clone(),
        view: ex.view.clone(),
        cont: opts.cont,
        debugger: opts.debugger.is_some(),
        init_label: Some(built.init_label.clone()),
        use_view: opts.use_view,
        ..Default::default()
    };
    for (n, ir) in &ex.post_conditions {
        f.post_conditions.push(crate::checker::PostCond {
            name: n.clone(),
            ir: ir.clone(),
            location: def_body_location(spec, ir),
        });
    }
    for (n, ir) in &ex.cli_post_conditions {
        f.cli_post_conditions.push(crate::checker::PostCond {
            name: n.clone(),
            ir: ir.clone(),
            location: def_body_location(spec, ir),
        });
    }
    f.init_action = Some({
        let m = built.model.clone();
        let once = std::sync::OnceLock::new();
        Arc::new(move || once.get_or_init(|| init_action_record(&m)).clone())
    });
    let mut lv = liveness::level::Leveler::new(spec);
    for (n, ir) in &ex.possible {
        let level = lv.level(ir, &Env::empty());
        if level >= 3 {
            return Err((
                ec::TLC_CONFIG_ID_HAS_VALUE,
                vec![
                    "possible".into(),
                    n.clone(),
                    "a temporal formula; only state- and action-level predicates are supported"
                        .into(),
                ],
            ));
        }
        f.possible.push(crate::checker::Possible {
            name: n.clone(),
            ir: ir.clone(),
            action_level: level >= 2,
        });
    }
    crate::checker::reset_possible_counts();
    if !ex.possible.is_empty() {
        intern_possible_module(
            opts,
            &spec.module_names,
            ex.possible.iter().map(|(n, _)| n.as_str()),
        );
    }
    // TLCGet("spec"): TLCGetSet builds the record on each call (its strings
    // take their tokens then). With coverage the counts are those at the time
    // of the call; otherwise the first record is kept.
    *crate::eval::runtime()
        .spec_info
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = None;
    let (m, t, it, sn, o) = (
        built.model.clone(),
        built.temporals.clone(),
        built.implied_temporals.clone(),
        built.spec_names.clone(),
        opts.clone(),
    );
    let compute = move || spec_info_value(&m, &t, &it, &sn, &o);
    *crate::eval::runtime()
        .spec_info_fn
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = Some(if crate::coverage::on() {
        Arc::new(compute)
    } else {
        let once = std::sync::OnceLock::new();
        Arc::new(move || once.get_or_init(&compute).clone())
    });
    *crate::checker::CURRENT_SPEC
        .write()
        .unwrap_or_else(|e| e.into_inner()) = Some(spec.clone());
    crate::checker::set_features(f.clone());
    if let Some((n, ir)) = &ex.symmetry {
        f.perms = symmetry_perms(spec, &built.cfg, n, ir, opts)?;
        crate::checker::set_features(f);
    }
    Ok(())
}

/// Set up liveness checking (AbstractChecker constructor / LiveCheck):
/// returns None if there are no temporal properties.
fn setup_liveness(built: &Built, opts: &Options) -> Result<Option<LiveCheck>, i32> {
    if built.implied_temporals.is_empty() {
        return Ok(None);
    }
    // AbstractChecker (not the Simulator) warns about symmetry and liveness.
    if !built.cfg.get_symmetry().is_empty() && opts.mode != RunMode::Simulate {
        let _ = mp::print_warning(ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY, &[]);
    }
    let m = &built.model;
    let oss = match liveness::solution::process_liveness(
        &m.spec,
        &built.temporals,
        &built.implied_temporals,
    ) {
        Ok(Some(o)) => {
            mp::print_message(ec::TLC_LIVE_IMPLIED, &[o.len().to_string()]);
            o
        }
        Ok(None) => vec![],
        Err(e) => return Err(liveness::report_error(&e)),
    };
    let tool = LiveTool {
        spec: m.spec.clone(),
        init: m.init.clone(),
        actions: m.actions.clone(),
        constraints: m.constraints.clone(),
        action_constraints: m.action_constraints.clone(),
        fp: m.fp.clone(),
    };
    let mut lc = LiveCheck::new(tool, oss, built.implied_temporals.clone());
    lc.has_fairness = !built.temporals.is_empty();
    lc.spec_name = built.spec_name.clone();
    lc.spec_loc = built.spec_loc.clone();
    lc.check_off = opts.lncheck == "off";
    lc.periodic = !matches!(opts.lncheck.as_str(), "final" | "seqfinal" | "off");
    if crate::liveness::TESTING.load(std::sync::atomic::Ordering::Relaxed) {
        // AbstractChecker: AddAndCheckLiveCheck instead of LiveCheck.
        lc.testing = true;
        let _ = mp::print_warning(
            ec::UNIT_TEST,
            &[
                "!!!WARNING: TLC is running in inefficient unit testing mode!!!".into(),
                String::new(),
            ],
        );
    }
    Ok(Some(lc))
}

/// Check ASSUME statements (Tool.checkAssumptions).
pub(crate) fn check_assumptions(spec: &Arc<Spec>) -> Option<i32> {
    match check_assumptions_so(spec) {
        Ok(r) => r,
        // checkAssumptions catches Exception only: TLC.process reports it.
        Err(_) => Some(mp::print_error(ec::SYSTEM_STACK_OVERFLOW, &[])),
    }
}

/// `checkAssumptions`, failing with the error of an assumption whose
/// evaluation overflowed the stack (a `StackOverflowError` is no
/// `Exception`, so the caller's handler reports it).
pub(crate) fn check_assumptions_so(
    spec: &Arc<Spec>,
) -> Result<Option<i32>, crate::value::EvalError> {
    for (a, _) in &spec.assumes {
        let ctx = Ctx::new(spec, StateView::None, StateView::None);
        // DebugTool.isValidAssumption: EvalControl.Const; a false assumption
        // halts the debugger (markAssumptionViolatedFrame).
        let r = loop {
            let r = crate::debug::with_const(|| eval_bool(&ctx, a, &Env::empty()));
            match &r {
                Err(e) if crate::debug::is_reset(e) => continue,
                Ok(false) => crate::debug::assumption_violated(a),
                _ => {}
            }
            break r;
        };
        match r {
            Ok(true) => {}
            Ok(false) => {
                return Ok(Some(mp::print_error(
                    ec::TLC_ASSUMPTION_FALSE,
                    &[location(spec, a)],
                )));
            }
            Err(e) if e.is_stack_overflow() => return Err(e),
            Err(e) => {
                return Ok(Some(mp::print_error(
                    ec::TLC_ASSUMPTION_EVALUATION_ERROR,
                    &[location(spec, a), crate::checker::error_text(&e)],
                )));
            }
        }
    }
    Ok(None)
}

/// Run TLC on the given options. Returns the process exit status.
pub fn run(opts: &Options) -> i32 {
    // TLC.handleParameters: the per-code message controls (MP's sets; a
    // previous run in this process does not leave its codes behind).
    mp::reset_message_control();
    mp::add_tlc_suppressed(&opts.tlc_suppressed);
    mp::add_tlc_messages_as_errors(&opts.tlc_messages_as_errors);
    // TLC.handleParameters/process: a trace exploration spec is generated
    // after TLC_FINISHED if an error trace was found.
    let start_secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    crate::spec_te::begin(
        &opts.te,
        &opts.spec,
        opts.tool,
        opts.cont,
        opts.fp_index,
        start_secs,
    );
    // TLCGlobals.useGZIP, TLCGlobals.chkptDuration
    crate::vos::set_use_gzip(opts.gzip);
    crate::checkpoint::set_duration(
        opts.checkpoint
            .unwrap_or_else(crate::checkpoint::default_duration),
    );
    // TLC.process: "We must recover the intern var table as early as possible".
    let intern_err = opts
        .recover
        .as_ref()
        .and_then(|d| crate::checkpoint::intern_recover(Path::new(d)).err());
    // TLCGlobals.mainChecker is null until the spec has been processed (a
    // previous run in this process must not leave it set).
    crate::eval::runtime()
        .checker
        .store(false, std::sync::atomic::Ordering::Relaxed);
    if opts.debugger.is_some() {
        // The debugger needs to know the names of bound identifiers.
        crate::debug::configure();
    }
    let code = run_tlc(opts, intern_err);
    if opts.debugger.is_some() {
        crate::debug::shutdown();
    }
    crate::dump::close();
    crate::spec_te::finish();
    code
}

/// The run-wide state a `FastTool` created outside of `TLC.process` (the
/// REPL) starts from: no checker, level 0, one worker, fresh caches.
pub(crate) fn reset_for_tool(opts: &Options) {
    mp::reset_message_control();
    crate::eval::runtime()
        .checker
        .store(false, std::sync::atomic::Ordering::Relaxed);
    crate::eval::runtime()
        .level
        .store(0, std::sync::atomic::Ordering::Relaxed);
    crate::coverage::reset();
    crate::eval::reset_tlceval_cache();
    crate::modules::set_fp_index(opts.fp_index);
    crate::modules::set_num_workers(opts.workers);
    crate::modules::EXIT_REQUESTED.store(false, std::sync::atomic::Ordering::Relaxed);
}

fn run_tlc(opts: &Options, intern_err: Option<std::io::Error>) -> i32 {
    let start_time = std::time::SystemTime::now();
    pre_intern_model_values(opts);
    mp::set_tool(opts.tool);
    // TLCGet("level") is 0 while the spec is processed and ASSUMEs are checked
    // (EvalControl.Const); do not inherit the level of an earlier run.
    crate::eval::runtime()
        .level
        .store(0, std::sync::atomic::Ordering::Relaxed);
    crate::coverage::reset();
    crate::coverage::set_interval(opts.coverage);
    crate::eval::reset_tlceval_cache();
    crate::checker::set_diff_trace(opts.diff_trace);
    let seed = opts.seed.unwrap_or_else(|| {
        let t = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        (t as i64) ^ 0x5DEECE66D
    });
    crate::modules::set_random_seed(seed);
    // TLCGet("config") is undefined until the model checker exists.
    *crate::eval::runtime().config.lock().unwrap() = None;
    crate::modules::set_fp_index(opts.fp_index);
    // TLCGlobals.setNumWorkers: one set of TLCSet registers per worker.
    crate::modules::set_num_workers(opts.workers);
    crate::modules::EXIT_REQUESTED.store(false, std::sync::atomic::Ordering::Relaxed);
    let start = std::time::Instant::now();
    set_run_start(start);
    mp::print_message(ec::TLC_VERSION, &[VERSION.to_string()]);
    if let Some(e) = &intern_err {
        let code = crate::checker::report_io_error(e);
        finish(start);
        return ec::error_constant_to_exit_status(code);
    }
    // TLC.process: the run's metadata directory (FileUtil.makeMetaDir),
    // or a new directory named after the start time, created when a
    // checkpoint is taken or a file is written into it.
    let mut meta = match &opts.recover {
        Some(d) => crate::checkpoint::MetaDir::recovered(d.clone()),
        None => {
            let spec_dir = if opts.spec.is_absolute() {
                spec_dir(&opts.spec)
            } else {
                PathBuf::new()
            };
            crate::checkpoint::MetaDir::new(crate::checkpoint::meta_dir_name(
                start_time,
                &spec_dir,
                opts.metadir.as_deref(),
            ))
        }
    };
    // TLC.handleParameters: the state writer of -dump.
    if let Some(d) = &opts.dump {
        let mut d = d.clone();
        if d.file.starts_with("${metadir}") {
            // dumpFile.replace("${metadir}", metadir) (the directory exists).
            let _ = meta.ensure();
            d.file = d.file.replace("${metadir}", &meta.path);
        }
        if let Err(m) = crate::dump::open(&d) {
            mp::println(&m);
            return ec::exit_status::ERROR;
        }
    }
    // TLC.checkDumpTraceModules: before the startup banner.
    for f in &opts.dump_trace_formats {
        let Some(cm) = f.community_module else {
            continue;
        };
        let file = format!("{}.tla", cm);
        let mut dirs = vec![spec_dir(&opts.spec)];
        dirs.extend(opts.extra_paths.iter().cloned());
        dirs.extend(tla_front::library_paths());
        if !dirs.iter().any(|d| d.join(&file).is_file()) {
            mp::print_error(
                ec::TLC_PARSING_FAILED2,
                &[format!(
                    "\n-dumpTrace {} requires the CommunityModules (https://github.com/tlaplus/CommunityModules) on the classpath, but TLC cannot find its module {}.",
                    f.flag, cm
                )],
            );
            finish(start);
            return ec::error_constant_to_exit_status(ec::TLC_PARSING_FAILED2);
        }
    }
    match opts.mode {
        RunMode::Simulate => crate::simulate::print_banner(seed, opts.workers),
        RunMode::Dfid => crate::dfid::print_banner(seed, opts.workers, opts.fp_index),
        RunMode::ModelCheck => crate::dfid::print_mc_banner(
            ec::TLC_MODE_MC,
            seed,
            opts.workers,
            opts.fp_index,
            "MSBDiskFPSet",
            "DiskStateQueue",
        ),
    }
    // new Spec(...): ModelConfig.parse() runs before SANY. A configuration
    // that cannot be read exits (System.exit, no "Finished in"); other
    // errors propagate to TLC.process, which reports them and prints
    // "Finished in".
    if let Err(e) = config::parse_file(&cfg_path(opts).to_string_lossy()) {
        mp::print_error(e.code, &e.params);
        if e.code != ec::CFG_ERROR_READING_FILE {
            finish(start);
        }
        return ec::error_constant_to_exit_status(e.code);
    }
    let built = match front_end(opts, start, true) {
        Ok(b) => b,
        Err(code) => return code,
    };
    if let Some(d) = &opts.debugger {
        // DebugTool/AttachingDebugger: listen for a front-end.
        crate::debug::start(d);
        crate::debug::set_spec(debug_spec_info(&built, opts));
    }
    if let Some(m) = &built.extra.inv_error {
        let code = mp::print_error(ec::TLC_PARSING_FAILED2, std::slice::from_ref(m));
        finish(start);
        return ec::error_constant_to_exit_status(code);
    }
    let live = match setup_liveness(&built, opts) {
        Ok(l) => l,
        Err(code) => {
            finish(start);
            return ec::error_constant_to_exit_status(code);
        }
    };
    if opts.mode != RunMode::Simulate {
        create_config(
            opts,
            seed,
            opts.check_deadlock && built.cfg.get_check_deadlock(),
        );
    }
    if opts.mode != RunMode::ModelCheck {
        let code = match opts.mode {
            RunMode::Simulate => crate::simulate::run(&built, live.as_ref(), opts, seed),
            _ => crate::dfid::run(&built, live.is_some(), opts),
        };
        finish(start);
        return ec::error_constant_to_exit_status(code);
    }
    // ModelChecker.modelCheckImpl: when recovering from a checkpoint, the
    // tautology check, the assumptions and the initial states are skipped.
    if opts.recover.is_none() {
        if let Some(l) = &live {
            if l.num_checkers() == 0 {
                let code = mp::print_error(ec::TLC_LIVE_FORMULA_TAUTOLOGY, &[]);
                finish(start);
                return ec::error_constant_to_exit_status(code);
            }
        }
        let spec = built.model.spec.clone();
        // TLCGlobals.mainChecker is set: DebugTool stops at frames from now on.
        crate::debug::activate();
        if let Some(code) = check_assumptions(&spec) {
            finish(start);
            return ec::error_constant_to_exit_status(code);
        }
    }
    let root = built.model.spec.root_module.clone();
    let mut checker = Checker::new(built.model);
    checker.set_workers(opts.workers);
    checker.live = live;
    checker.ckpt = Some(Box::new(crate::checkpoint::Run::new(
        meta,
        root,
        opts.recover.clone(),
    )));
    let outcome = checker.run();
    finish(start);
    match outcome {
        Outcome::Success => ec::exit_status::SUCCESS,
        Outcome::Error(code) => ec::error_constant_to_exit_status(code),
    }
}

/// `AbstractChecker.createConfig`: the `TLCGet("config")` record, created
/// (like its strings, which take their `UniqueString` tokens then) at the end
/// of the model checker's constructor, after the spec has been processed and
/// liveness checking set up.
fn create_config(opts: &Options, seed: i64, deadlock: bool) {
    use tla_front::intern::intern_all;
    use tla_front::intern_java::TLCGETSET;
    intern_all(TLCGETSET);
    let mode = Value::str("bfs");
    let seed = Value::str(&seed.to_string());
    let fp = Value::str(&(Fp64::new(opts.fp_index).irred_poly as i64).to_string());
    let install = Value::str(&install_location());
    crate::value::record_value_clinit();
    let i = crate::value::intern;
    *crate::eval::runtime().config.lock().unwrap() = Some(Value::record(vec![
        (i("mode"), mode),
        (i("deadlock"), Value::Bool(deadlock)),
        (i("worker"), Value::Int(opts.workers as i32)),
        (i("seed"), seed),
        (i("fingerprint"), fp),
        (i("install"), install),
    ]));
}

/// `TLCGlobals.Version.installLocation()`: where TLC is installed (Java: the
/// path of tla2tools.jar; here the executable's).
pub fn install_location() -> String {
    std::env::current_exe()
        .map(|p| p.display().to_string())
        .unwrap_or_else(|_| "unknown".to_string())
}

/// `SpecProcessor.processSpec` after `SANY.parse` returned (also when it
/// failed): "SANY finished." (-tool mode only), then "Starting...".
fn sany_finished_starting() {
    if mp::is_tool() {
        mp::print_message(ec::TLC_SANY_END, &[]);
    }
    mp::print_message(ec::TLC_STARTING, &[]);
}

/// `TLC.process` up to the model checker: SANY (its output and errors),
/// `SpecProcessor` ("Starting..."), coverage and the model's features. On
/// failure the error was reported and the exit status is returned.
/// `spec_te`: the spec is registered for trace-explorer spec generation.
pub fn front_end(opts: &Options, start: std::time::Instant, spec_te: bool) -> Result<Built, i32> {
    // SpecProcessor.processSpec: "Starting SANY..."/"SANY finished." only in
    // -tool mode.
    if mp::is_tool() {
        mp::print_message(ec::TLC_SANY_START, &[]);
    }
    // SANY logs (INFO and above) to ToolIO.out, or, if TLC_SANY_START is
    // suppressed, to a DelayedPrintStream that is only released on a
    // FrontEndException, i.e. never here.
    let sany_quiet = mp::is_suppressed(ec::TLC_SANY_START);
    let mut sany_out = |l: &str| {
        if !sany_quiet {
            mp::println(l)
        }
    };
    tla_front::sany::set_metadir(opts.metadir.as_ref().map(std::path::PathBuf::from));
    // SANY: report parse errors, semantic errors and linter warnings exactly
    // as SANY does, before compiling.
    {
        let sany_failed = |start| {
            sany_finished_starting();
            mp::print_error(ec::TLC_PARSING_FAILED, &[]);
            finish(start);
            ec::error_constant_to_exit_status(ec::TLC_PARSING_FAILED)
        };
        let spec = opts.spec.display().to_string();
        let root = spec.strip_suffix(".tla").unwrap_or(&spec).to_string();
        let (loaded, events) = tla_front::with_load_log(|| load_spec(opts));
        let (elevated, _) = tla_front::sany::tlc_parse_phase(
            loaded.as_ref().ok(),
            &events,
            &root,
            &opts.sany_controls,
            &mut sany_out,
        );
        match loaded {
            Err(e) => {
                if let Some(out) = tla_front::sany_parse_failure_output(&root, &e) {
                    sany_out(&out);
                    return Err(sany_failed(start));
                }
            }
            Ok(ms) => {
                let rep = tla_front::semantic::sany_report_opts(
                    &ms,
                    &opts.sany_controls,
                    tla_front::semantic::ReportOptions {
                        failed_before: elevated,
                        ..Default::default()
                    },
                );
                tla_front::sany::semantic_phase_output(&rep, &mut sany_out);
                set_const_plan(rep.const_plan.clone());
                if rep.failed || elevated {
                    return Err(sany_failed(start));
                }
            }
        }
    }
    let compiled = match compile_phase(opts) {
        Ok(b) => b,
        Err((code, params)) if code == SANY_SEMANTIC_ERROR => {
            let mut errs = tla_front::semantic::Errors::new();
            errs.add(4204, Some(&params[0]), params[1].clone());
            mp::println(&format!("Semantic errors:\n\n{}", errs));
            sany_finished_starting();
            mp::print_error(ec::TLC_PARSING_FAILED, &[]);
            finish(start);
            return Err(ec::error_constant_to_exit_status(ec::TLC_PARSING_FAILED));
        }
        Err((code, params)) if code == ec::TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM => {
            // Raised by TLC's SpecProcessor, i.e. after SANY and "Starting...".
            sany_finished_starting();
            mp::print_error(code, &params);
            finish(start);
            return Err(ec::error_constant_to_exit_status(code));
        }
        Err((code, params)) => {
            // If SANY's semantic analysis rejects the spec, report it the way
            // SANY/TLC do ("Semantic errors: ... Parsing or semantic analysis
            // failed."). The semantic pass is only consulted on failure since it
            // is not yet complete enough to gate every run.
            if let Ok(ms) = load_spec(opts) {
                let errs = tla_front::semantic::analyze(&ms);
                if errs.is_failure() {
                    mp::println(&format!("Semantic errors:\n\n{}", errs));
                    sany_finished_starting();
                    mp::print_error(ec::TLC_PARSING_FAILED, &[]);
                    finish(start);
                    return Err(ec::error_constant_to_exit_status(ec::TLC_PARSING_FAILED));
                }
            }
            mp::print_error(code, &params);
            return Err(ec::error_constant_to_exit_status(code));
        }
    };
    sany_finished_starting();
    let built = match process_phase(compiled, opts) {
        Ok(b) => b,
        Err((code, params)) => {
            mp::print_error(code, &params);
            finish(start);
            return Err(ec::error_constant_to_exit_status(code));
        }
    };
    if spec_te {
        crate::spec_te::set_spec(&built.model.spec, &built.cfg);
    }
    if crate::coverage::on() {
        create_cost_model(&built, opts);
    }
    if let Err((code, params)) = setup_features(&built, opts) {
        mp::print_error(code, &params);
        finish(start);
        return Err(ec::error_constant_to_exit_status(code));
    }
    Ok(built)
}

static RUN_START: std::sync::Mutex<Option<std::time::Instant>> = std::sync::Mutex::new(None);

/// `TLC.startTime` of the current run (the model checker's `startTime`).
fn set_run_start(t: std::time::Instant) {
    *RUN_START.lock().unwrap_or_else(|e| e.into_inner()) = Some(t);
}

/// When the current TLC run started (now if no run is registered).
pub(crate) fn run_start() -> std::time::Instant {
    RUN_START
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .unwrap_or_else(std::time::Instant::now)
}

pub(crate) fn finish(start: std::time::Instant) {
    let ms = start.elapsed().as_millis() as i64;
    // In tool mode (or with -Dtlc2.TLC.asMilliSeconds=true) the runtime in
    // milliseconds.
    let runtime = if mp::is_tool()
        || crate::checkpoint::system_property("tlc2.TLC.asMilliSeconds")
            .is_some_and(|v| v.eq_ignore_ascii_case("true"))
    {
        format!("{}ms", ms)
    } else {
        format_duration(ms)
    };
    mp::print_message(ec::TLC_FINISHED, &[runtime]);
}

/// `TLC.convertRuntimeToHumanReadable`: a `SimpleDateFormat` (UTC) of the
/// runtime taken as epoch milliseconds; beyond a day `"D'd' HH'h'"` of the
/// runtime minus one day (`D` is the day in the year).
pub fn format_duration(ms: i64) -> String {
    const DAY: i64 = 86_400_000;
    let (pattern, t) = if ms > DAY {
        (3, ms - DAY)
    } else if ms > 60 * 60 * 1000 {
        (2, ms)
    } else if ms > 60 * 1000 {
        (1, ms)
    } else {
        (0, ms)
    };
    let secs = t.div_euclid(1000);
    let days = secs.div_euclid(86_400);
    let sod = secs.rem_euclid(86_400);
    let (h, m, s) = (sod / 3600, sod % 3600 / 60, sod % 60);
    match pattern {
        3 => format!("{}d {:02}h", day_of_year(days), h),
        2 => format!("{:02}h {:02}min", h, m),
        1 => format!("{:02}min {:02}s", m, s),
        _ => format!("{:02}s", s),
    }
}

/// The day in the (Gregorian) year of the date `days` days after 1970-01-01
/// (1-based, `SimpleDateFormat`'s `D`).
fn day_of_year(days: i64) -> i64 {
    let leap = |y: i64| (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let len = |y: i64| if leap(y) { 366 } else { 365 };
    let (mut y, mut d) = (1970i64, days);
    while d < 0 {
        y -= 1;
        d += len(y);
    }
    while d >= len(y) {
        d -= len(y);
        y += 1;
    }
    d + 1
}

pub fn spec_dir(p: &Path) -> PathBuf {
    p.parent().map(|x| x.to_path_buf()).unwrap_or_default()
}

/// `RecordValue(Action)` of the initial predicate.
fn init_action_record(m: &crate::checker::Model) -> Value {
    let (name, _, ir) = crate::simulate::init_action_info(m);
    crate::simulate::action_record(&m.spec, name.as_deref(), Some(&ir))
}

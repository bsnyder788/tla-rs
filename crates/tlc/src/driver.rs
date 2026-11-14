//! Command-line driver (port of `tlc2.TLC`): parses the spec and config,
//! builds the model, runs the model checker, and prints TLC's messages.

use crate::checker::{location, split_actions, Checker, Model, Outcome};
use crate::liveness::{self, level::has_free_locals, specproc, LiveCheck, LiveTool, TemporalPred};
use crate::liveness::specproc::{ConfigNames, NameRef};
use crate::compile::{Compiler, Overrides, Spec};
use crate::config::{self, CfgValue, ModelConfig};
use crate::ec;
use crate::eval::{eval_bool, Ctx, Env, StateView};
use crate::fp64::Fp64;
use crate::ir::*;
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
        }
    }
}

fn usage() -> i32 {
    eprintln!("Usage: tlc [-config file.cfg] [-deadlock] [-workers n] [-fp n] [-tool] Spec[.tla]");
    ec::exit_status::ERROR
}

pub fn parse_args(args: &[String]) -> Result<Options, String> {
    let mut opts = Options::new("");
    let mut spec = None;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let next = |i: &mut usize| -> Result<String, String> {
            *i += 1;
            args.get(*i).cloned().ok_or_else(|| format!("Error: expect an argument for {}", a))
        };
        match a.as_str() {
            "-config" => opts.config = Some(PathBuf::from(next(&mut i)?)),
            "-deadlock" => opts.check_deadlock = false,
            "-workers" => {
                let v = next(&mut i)?;
                opts.workers = if v == "auto" { 1 } else { v.parse().map_err(|_| format!("bad -workers {}", v))? };
            }
            "-fp" => opts.fp_index = next(&mut i)?.parse().map_err(|_| "bad -fp".to_string())?,
            "-tool" => opts.tool = true,
            "-lncheck" => {
                opts.lncheck = args
                    .get(i + 1)
                    .map(|s| s.to_lowercase())
                    .ok_or_else(|| "Error: expect a strategy such as final for -lncheck option.".to_string())?;
                i += 1;
            }
            "-difftrace" => opts.diff_trace = true,
            "-simulate" | "-generate" => {
                opts.mode = RunMode::Simulate;
                // Optional "num=..,file=..,stats=..,sched=.." argument.
                if let Some(n) = args.get(i + 1) {
                    if ["stats=", "file=", "num=", "sched"].iter().any(|k| n.contains(k)) {
                        i += 1;
                    }
                }
            }
            "-dfid" => {
                let v = next(&mut i)?;
                v.parse::<i32>().map_err(|_| format!("Error: expect a nonnegative integer for -dfid option."))?;
                opts.mode = RunMode::Dfid;
            }
            "-debugger" => {
                if let Some(n) = args.get(i + 1) {
                    if ["port=", "nosuspend", "nohalt", "suspend", "halt"].iter().any(|k| n.contains(k)) {
                        i += 1;
                    }
                }
            }
            "-dump" => {
                let n = next(&mut i)?;
                if n.starts_with("dot") {
                    next(&mut i)?;
                }
            }
            "-dumpTrace" | "-dumptrace" | "-loadTrace" | "-loadtrace" => {
                next(&mut i)?;
                next(&mut i)?;
            }
            "-seed" => {
                let v = next(&mut i)?;
                opts.seed = Some(v.parse::<i64>().map_err(|_| format!("Error: seed must be a number. But encountered {}", v))?);
            }
            "-inv" | "-invlevel" | "-postCondition" | "-postcondition" | "-metadir" | "-fpmem"
            | "-fpbits" | "-checkpoint" | "-coverage" | "-depth" | "-maxSetSize" | "-userFile" | "-gzip"
            | "-aril" | "-recover" | "-teSpecOutDir" | "-view" | "-suppressMessages" | "-messagesAsErrors"
            => {
                next(&mut i)?;
            }
            "-nowarning" | "-cleanup" | "-noGenerateSpecTE" | "-noTE" | "-noGenerateSpecTEBin"
            | "-generateSpecTE" | "-modelcheck" | "-terse" | "-continue" | "-debug" | "-nooutput" | "-h"
            | "-help" => {}
            "-noTimestamps" => mp::set_no_timestamps(true),
            s if s.starts_with('-') => return Err(format!("Error: unrecognized option: {}", s)),
            s => spec = Some(s.to_string()),
        }
        i += 1;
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
    match parse_args(args) {
        Ok(o) => run(&o),
        Err(e) => {
            eprintln!("{}", e);
            usage()
        }
    }
}

fn cfg_value(v: &CfgValue) -> Result<Value, String> {
    Ok(match v {
        CfgValue::Int(i) => Value::Int(*i),
        CfgValue::Str(s) => Value::str(s),
        CfgValue::Bool(b) => Value::Bool(*b),
        CfgValue::ModelValue(m) => Value::model(m),
        CfgValue::Set(items) => {
            Value::set_from(items.iter().map(cfg_value).collect::<Result<Vec<_>, _>>()?).map_err(|e| e.msg)?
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
}

/// Parsed and compiled spec with the configuration names resolved.
pub struct Compiled {
    pub spec: Arc<Spec>,
    pub cfg: ModelConfig,
    pub names: ConfigNames,
    pub constraints: Vec<IrRef>,
    pub action_constraints: Vec<IrRef>,
}

/// Parse the spec and config and compile everything (SANY's part).
pub fn compile_phase(opts: &Options) -> Result<Compiled, (i32, Vec<String>)> {
    let general = |m: String| (ec::GENERAL, vec![m]);
    let spec_path = &opts.spec;
    let cfg_path = match &opts.config {
        None => spec_path.with_extension("cfg"),
        Some(c) => {
            // Like TLC, a relative config file is looked up next to the spec,
            // and ".cfg" is appended if missing.
            let mut c = c.clone();
            if c.extension().is_none() {
                c.set_extension("cfg");
            }
            if c.is_relative() && !c.exists() {
                let alt = spec_dir(spec_path).join(&c);
                if alt.exists() {
                    c = alt;
                }
            }
            c
        }
    };
    let ms = tla_front::load(spec_path, &opts.extra_paths).map_err(|e| general(e.to_string()))?;
    let cfg = config::parse_file(&cfg_path.to_string_lossy()).map_err(|e| (e.code, e.params.clone()))?;

    let mut ov = Overrides::default();
    for c in &cfg.constants {
        if !c.args.is_empty() {
            return Err(general(format!("Constant {} with arguments is not supported yet.", c.name)));
        }
        ov.values.insert(c.name.clone(), cfg_value(&c.value).map_err(general)?);
    }
    for (l, r) in &cfg.overrides {
        ov.subst.insert(l.clone(), r.clone());
    }
    for (m, list) in &cfg.mod_overrides {
        for (l, r) in list {
            ov.mod_subst.insert((m.clone(), l.clone()), r.clone());
        }
    }
    let mut comp = Compiler::new(&ms, ov);
    let name_expr = |comp: &mut Compiler, name: &str| -> Result<IrRef, (i32, Vec<String>)> {
        let e = tla_front::parser::parse_expr(name).map_err(|e| general(e.msg))?;
        comp.root_expr(&e).map_err(|e| general(format!("{}", e.msg)))
    };
    // Resolve a configuration name; unknown names are reported by SpecProcessor.
    let name_ref = |comp: &mut Compiler, name: &str| -> NameRef {
        let e = match tla_front::parser::parse_expr(name) {
            Ok(e) => e,
            Err(e) => return NameRef::Error(e.msg),
        };
        match comp.root_expr(&e) {
            Ok(ir) => NameRef::Ir(ir),
            Err(e) => {
                let simple = name.chars().all(|c| c.is_alphanumeric() || c == '_');
                if simple && e.msg.starts_with("Unknown operator") && e.msg.contains(&format!("`{}'", name)) {
                    NameRef::Undefined
                } else {
                    NameRef::Error(e.msg)
                }
            }
        }
    };
    let spec_name = cfg.get_spec().to_string();
    let names_spec = if spec_name.is_empty() { None } else { Some((spec_name.clone(), name_ref(&mut comp, &spec_name))) };
    let init = if cfg.get_init().is_empty() {
        None
    } else {
        Some((cfg.get_init().to_string(), name_ref(&mut comp, cfg.get_init())))
    };
    let next = if cfg.get_next().is_empty() {
        None
    } else {
        Some((cfg.get_next().to_string(), name_ref(&mut comp, cfg.get_next())))
    };
    let invariants = cfg.get_invariants().iter().map(|n| (n.clone(), name_ref(&mut comp, n))).collect();
    let properties = cfg.get_properties().iter().map(|n| (n.clone(), name_ref(&mut comp, n))).collect();
    let mut constraints = vec![];
    for c in cfg.get_constraints() {
        constraints.push(name_expr(&mut comp, c)?);
    }
    let mut action_constraints = vec![];
    for c in cfg.get_action_constraints() {
        action_constraints.push(name_expr(&mut comp, c)?);
    }
    let spec = comp.finish().map_err(|e| general(e.msg))?;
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
    let names = ConfigNames { spec: names_spec, init, next, invariants, properties, var_locs };
    Ok(Compiled { spec: Arc::new(spec), cfg, names, constraints, action_constraints })
}

/// Process the configuration (SpecProcessor.processConfig) and build the model.
pub fn process_phase(c: Compiled, opts: &Options) -> Result<Built, (i32, Vec<String>)> {
    let spec = c.spec;
    let p = specproc::process(&spec, &c.names)?;
    let init_ir = if p.init_preds.is_empty() {
        // No initial predicate: TLC generates no initial states (Tool.getInitStates).
        let f = Ir::new(IrKind::Lit(Value::Bool(false)), Default::default(), 0);
        f.primed.store(false, std::sync::atomic::Ordering::Relaxed);
        f
    } else {
        let mut irs = vec![];
        for (ir, env) in &p.init_preds {
            if env.0.is_some() && has_free_locals(ir) {
                // Keep the conjunct's own context (Java: each init Action has a Context).
                let c = Ir::new(IrKind::Closed(ir.clone(), env.clone()), ir.span, ir.module);
                c.primed.store(ir.is_primed(), std::sync::atomic::Ordering::Relaxed);
                irs.push(c);
                continue;
            }
            irs.push(ir.clone());
        }
        and_of(irs)
    };
    let mut actions = vec![];
    if let Some((n, env)) = &p.next {
        split_actions(&spec, n, env, None, &mut actions);
    }
    let triple = |v: &[TemporalPred]| -> Vec<(String, IrRef, Env)> {
        v.iter().map(|t| (t.name.clone(), t.ir.clone(), t.env.clone())).collect()
    };
    let check_deadlock = opts.check_deadlock && c.cfg.get_check_deadlock();
    let spec_name = c.cfg.get_spec().to_string();
    let spec_loc = spec.root_ops.get(&spec_name).map(|&id| specproc::op_location(&spec, id)).unwrap_or_default();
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
    };
    Ok(Built {
        model,
        cfg: c.cfg,
        temporals: p.temporals,
        implied_temporals: p.implied_temporals,
        spec_name,
        spec_loc,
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

/// Set up liveness checking (AbstractChecker constructor / LiveCheck):
/// returns None if there are no temporal properties.
fn setup_liveness(built: &Built, opts: &Options) -> Result<Option<LiveCheck>, i32> {
    if built.implied_temporals.is_empty() {
        return Ok(None);
    }
    if !built.cfg.get_symmetry().is_empty() {
        let _ = mp::print_warning(ec::TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY, &[]);
    }
    let m = &built.model;
    let oss = match liveness::solution::process_liveness(&m.spec, &built.temporals, &built.implied_temporals) {
        Ok(o) => o,
        Err(e) => return Err(liveness::report_error(&e)),
    };
    mp::print_message(ec::TLC_LIVE_IMPLIED, &[oss.len().to_string()]);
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
    Ok(Some(lc))
}

/// Check ASSUME statements (Tool.checkAssumptions).
fn check_assumptions(spec: &Arc<Spec>) -> Option<i32> {
    for (a, _) in &spec.assumes {
        let ctx = Ctx::new(spec, StateView::None, StateView::None);
        match eval_bool(&ctx, a, &Env::empty()) {
            Ok(true) => {}
            Ok(false) => {
                return Some(mp::print_error(ec::TLC_ASSUMPTION_FALSE, &[location(spec, a)]));
            }
            Err(e) => {
                return Some(mp::print_error(
                    ec::TLC_ASSUMPTION_EVALUATION_ERROR,
                    &[location(spec, a), crate::checker::error_text(&e)],
                ));
            }
        }
    }
    None
}

/// Run TLC on the given options. Returns the process exit status.
pub fn run(opts: &Options) -> i32 {
    mp::set_tool(opts.tool);
    if opts.mode != RunMode::ModelCheck {
        let what = if opts.mode == RunMode::Simulate { "Simulation mode (-simulate)" } else { "Depth-first iterative deepening (-dfid)" };
        mp::print_error(ec::GENERAL, &[format!("{} is not implemented yet in the Rust port.", what)]);
        return ec::exit_status::ERROR;
    }
    crate::checker::set_diff_trace(opts.diff_trace);
    let seed = opts.seed.unwrap_or_else(|| {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        (t as i64) ^ 0x5DEECE66D
    });
    crate::modules::set_random_seed(seed);
    crate::modules::set_fp_index(opts.fp_index);
    crate::modules::EXIT_REQUESTED.store(false, std::sync::atomic::Ordering::Relaxed);
    let start = std::time::Instant::now();
    mp::print_message(ec::TLC_VERSION, &[VERSION.to_string()]);
    mp::print_message(ec::TLC_SANY_START, &[]);
    let compiled = match compile_phase(opts) {
        Ok(b) => b,
        Err((code, params)) => {
            // If SANY's semantic analysis rejects the spec, report it the way
            // SANY/TLC do ("Semantic errors: ... Parsing or semantic analysis
            // failed."). The semantic pass is only consulted on failure since it
            // is not yet complete enough to gate every run.
            if let Ok(ms) = tla_front::load(&opts.spec, &opts.extra_paths) {
                let errs = tla_front::semantic::analyze(&ms);
                if errs.is_failure() {
                    mp::println(&format!("Semantic errors:\n\n{}", errs));
                    mp::print_message(ec::TLC_STARTING, &[]);
                    mp::print_error(ec::TLC_PARSING_FAILED, &[]);
                    finish(start);
                    return ec::error_constant_to_exit_status(ec::TLC_PARSING_FAILED);
                }
            }
            mp::print_error(code, &params);
            return ec::error_constant_to_exit_status(code);
        }
    };
    mp::print_message(ec::TLC_SANY_END, &[]);
    mp::print_message(ec::TLC_STARTING, &[]);
    let built = match process_phase(compiled, opts) {
        Ok(b) => b,
        Err((code, params)) => {
            mp::print_error(code, &params);
            finish(start);
            return ec::error_constant_to_exit_status(code);
        }
    };
    let live = match setup_liveness(&built, opts) {
        Ok(l) => l,
        Err(code) => {
            finish(start);
            return ec::error_constant_to_exit_status(code);
        }
    };
    if let Some(l) = &live {
        if l.num_checkers() == 0 {
            let code = mp::print_error(ec::TLC_LIVE_FORMULA_TAUTOLOGY, &[]);
            finish(start);
            return ec::error_constant_to_exit_status(code);
        }
    }
    let spec = built.model.spec.clone();
    if let Some(code) = check_assumptions(&spec) {
        finish(start);
        return ec::error_constant_to_exit_status(code);
    }
    let mut checker = Checker::new(built.model);
    checker.live = live;
    let outcome = checker.run();
    finish(start);
    match outcome {
        Outcome::Success => ec::exit_status::SUCCESS,
        Outcome::Error(code) => ec::error_constant_to_exit_status(code),
    }
}

fn finish(start: std::time::Instant) {
    let ms = start.elapsed().as_millis() as i64;
    mp::print_message(ec::TLC_FINISHED, &[format_duration(ms)]);
}

/// `TLC.convertRuntimeToHumanReadable`.
pub fn format_duration(ms: i64) -> String {
    let secs = ms / 1000;
    if secs < 60 {
        return format!("{:02}s", secs);
    }
    let mins = secs / 60;
    if mins < 60 {
        return format!("{:02}min {:02}s", mins, secs % 60);
    }
    let hours = mins / 60;
    if hours < 24 {
        return format!("{:02}h {:02}min", hours, mins % 60);
    }
    format!("{:02}d {:02}h", hours / 24, hours % 24)
}

pub fn spec_dir(p: &Path) -> PathBuf {
    p.parent().map(|x| x.to_path_buf()).unwrap_or_default()
}

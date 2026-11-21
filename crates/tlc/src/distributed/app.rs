//! `tlc2.tool.distributed.TLCApp` / `DistApp`: the spec operations of the
//! distributed server and its workers, and the server's command line
//! (`TLCApp.create`).

use crate::varc::VArc;
use crate::checker::{eval_pred, state_fingerprint, Model};
use crate::driver::Options;
use crate::ec;
use crate::eval::runtime;
use crate::mp;
use crate::value::EvalError;
use crate::value::Value;
use std::path::PathBuf;
use std::sync::atomic::Ordering::Relaxed;

/// A state of distributed TLC (`TLCState`): its values, level and `uid`
/// (the location of its trace record on the server, or, for a successor a
/// worker returns, its predecessor's).
#[derive(Clone, Debug)]
pub struct TLCState {
    pub vals: VArc<Vec<Value>>,
    pub level: u32,
    pub uid: u64,
}

impl TLCState {
    /// `isInitial()`.
    pub fn is_initial(&self) -> bool {
        self.level == 1
    }
}

/// A possibly incompletely specified state (the second state of a
/// `WorkerException`).
#[derive(Clone, Debug)]
pub struct PState {
    pub vals: Vec<Option<Value>>,
    pub level: u32,
}

impl PState {
    pub fn of(s: &TLCState) -> PState {
        PState {
            vals: s.vals.iter().cloned().map(Some).collect(),
            level: s.level,
        }
    }

    pub fn complete(&self) -> Option<Vec<Value>> {
        self.vals.iter().cloned().collect()
    }
}

/// `tlc2.tool.WorkerException`: an error found while checking `state1`
/// (and its successor `state2`).
#[derive(Clone, Debug)]
pub struct WorkerException {
    pub msg: String,
    pub state1: Option<TLCState>,
    pub state2: Option<PState>,
}

/// An exception of the spec operations: a violation (`WorkerException`
/// thrown by `TLCApp`) or an evaluation error.
#[derive(Debug)]
pub enum AppError {
    Violation(WorkerException),
    Eval(EvalError),
}

impl From<EvalError> for AppError {
    fn from(e: EvalError) -> Self {
        AppError::Eval(e)
    }
}

impl AppError {
    /// `e.getMessage()`.
    pub fn message(&self) -> String {
        match self {
            AppError::Violation(w) => w.msg.clone(),
            AppError::Eval(e) => crate::checker::error_text(e),
        }
    }
}

/// The parsed server command line (`TLCApp.create`).
pub struct AppArgs {
    pub opts: Options,
    /// `FPSetConfiguration.fpBits`.
    pub fpbits: u32,
}

const USAGE: &str = "Usage: java tlc2.tool.TLCServer [-option] inputfile";

fn print_error_msg(msg: &str) {
    mp::println(msg);
    mp::println(USAGE);
}

/// `TLCApp.create(args)`: `None` after an error was printed (Java returns
/// null).
pub fn create(args: &[String]) -> Option<AppArgs> {
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let mut opts = Options::new("");
    let mut fpbits: u32 = 1;
    let mut index = 0;
    while index < args.len() {
        let a = args[index].as_str();
        match a {
            "-config" => {
                index += 1;
                if index < args.len() {
                    let c = &args[index];
                    config = Some(c.strip_suffix(".cfg").unwrap_or(c).to_string());
                    index += 1;
                } else {
                    print_error_msg("Error: configuration file required.");
                    return None;
                }
            }
            "-tool" => {
                index += 1;
                opts.tool = true;
            }
            "-deadlock" => {
                index += 1;
                opts.check_deadlock = false;
            }
            "-recover" => {
                index += 1;
                if index < args.len() {
                    opts.recover = Some(format!("{}{}", args[index], std::path::MAIN_SEPARATOR));
                    index += 1;
                } else {
                    print_error_msg("Error: need to specify the metadata directory for recovery.");
                    return None;
                }
            }
            "-checkpoint" => {
                index += 1;
                if index < args.len() {
                    match args[index].parse::<i32>() {
                        Ok(n) => {
                            let ms = n.wrapping_mul(1000).wrapping_mul(60);
                            if ms < 0 {
                                print_error_msg(
                                    "Error: expect a nonnegative integer for -checkpoint option.",
                                );
                            }
                            opts.checkpoint = Some(ms as i64);
                            index += 1;
                        }
                        Err(_) => print_error_msg(&format!(
                            "Error: An integer for checkpoint interval is required. But encountered {}",
                            args[index]
                        )),
                    }
                } else {
                    print_error_msg("Error: checkpoint interval required.");
                }
            }
            "-coverage" => {
                index += 1;
                if index < args.len() {
                    // Coverage reporting is not supported by distributed TLC.
                    mp::println(&format!(
                        "Warning: coverage reporting not supported in distributed TLC, ignoring -coverage {} parameter.",
                        args[index]
                    ));
                    index += 1;
                } else {
                    print_error_msg("Error: coverage report interval required.");
                    return None;
                }
            }
            "-terse" => {
                index += 1;
                crate::value::set_expand(false);
            }
            "-nowarning" => {
                index += 1;
                mp::set_warn(false);
            }
            "-maxSetSize" => {
                index += 1;
                if index < args.len() {
                    match args[index].parse::<i32>() {
                        Ok(b) if b >= 1 => index += 1,
                        Ok(_) => {
                            print_error_msg(&format!(
                                "Error: Value in interval [0, {}] for maxSetSize required. But encountered {}",
                                i32::MAX,
                                args[index]
                            ));
                            return None;
                        }
                        Err(_) => {
                            print_error_msg(&format!(
                                "Error: An integer for maxSetSize required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                    }
                } else {
                    print_error_msg("Error: maxSetSize required.");
                    return None;
                }
            }
            "-fp" => {
                index += 1;
                if index < args.len() {
                    match args[index].parse::<i32>() {
                        Ok(i) if (0..crate::fp64::POLYS.len() as i32).contains(&i) => {
                            opts.fp_index = i as usize;
                            index += 1;
                        }
                        Ok(_) => {
                            print_error_msg(&format!(
                                "Error: The number for -fp must be between 0 and {} (inclusive).",
                                crate::fp64::POLYS.len() - 1
                            ));
                            return None;
                        }
                        Err(_) => {
                            print_error_msg(&format!(
                                "Error: A number for -fp is required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                    }
                } else {
                    print_error_msg("Error: expect an integer for -workers option.");
                    return None;
                }
            }
            "-fpbits" => {
                index += 1;
                if index < args.len() {
                    match args[index].parse::<i32>() {
                        Ok(b) if (0..=30).contains(&b) => {
                            // A disk-based set uses at least one bit.
                            fpbits = (b as u32).max(1);
                            index += 1;
                        }
                        Ok(_) => {
                            print_error_msg(&format!(
                                "Error: Value in interval [0, 30] for fpbits required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                        Err(_) => {
                            print_error_msg(&format!(
                                "Error: A number for -fpbits is required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                    }
                } else {
                    print_error_msg("Error: expect an integer for -workers option.");
                    return None;
                }
            }
            "-fpmem" => {
                index += 1;
                if index < args.len() {
                    match args[index].parse::<f64>() {
                        Ok(m) if m < 0.0 => {
                            print_error_msg(&format!(
                                "Error: An positive integer or a fraction for fpset memory size/percentage required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                        Ok(m) => {
                            if m > 1.0 {
                                mp::println("Using -fpmem with an abolute memory value has been deprecated. Please allocate memory for the TLC process via the JVM mechanisms and use -fpmem to set the fraction to be used for fingerprint storage.");
                            }
                            index += 1;
                        }
                        Err(_) => {
                            print_error_msg(&format!(
                                "Error: A positive integer or a fraction for fpset memory size/percentage required. But encountered {}",
                                args[index]
                            ));
                            return None;
                        }
                    }
                }
            }
            "-metadir" => {
                index += 1;
                if index < args.len() {
                    opts.metadir = Some(format!("{}{}", args[index], std::path::MAIN_SEPARATOR));
                    index += 1;
                } else {
                    print_error_msg("Error: need to specify the metadata directory.");
                    return None;
                }
            }
            _ => {
                if a.starts_with('-') {
                    print_error_msg(&format!("Error: unrecognized option: {}", a));
                    return None;
                }
                if let Some(s) = &spec {
                    print_error_msg(&format!(
                        "Error: more than one input files: {} and {}",
                        s, a
                    ));
                    return None;
                }
                spec = Some(a.strip_suffix(".tla").unwrap_or(a).to_string());
                index += 1;
            }
        }
    }
    let Some(spec) = spec else {
        print_error_msg("Error: Missing input TLA+ module.");
        return None;
    };
    let config = config.unwrap_or_else(|| spec.clone());
    opts.spec = PathBuf::from(format!("{}.tla", spec));
    opts.config = Some(PathBuf::from(format!("{}.cfg", config)));
    opts.te.generate = false;
    Some(AppArgs { opts, fpbits })
}

/// `TLCApp`: the compiled spec and the operations on its states.
pub struct App {
    pub model: Model,
    pub opts: Options,
    /// `getFileName()` (the root module's name).
    pub root: String,
    /// Files of the spec on disk (`getFile`): (name, path).
    pub files: Vec<(String, PathBuf)>,
}

/// Process-wide settings of a distributed TLC process (the parts of
/// `TLC.process` that TLCServer/TLCWorker share).
fn setup_globals(opts: &Options) {
    crate::modules::DISTRIBUTED.store(true, Relaxed);
    mp::set_tool(opts.tool);
    runtime().level.store(0, Relaxed);
    runtime().checker.store(false, Relaxed);
    crate::coverage::reset();
    crate::coverage::set_interval(-1);
    crate::eval::reset_tlceval_cache();
    crate::checker::set_diff_trace(false);
    let seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0) as i64
        ^ 0x5DEECE66D;
    crate::modules::set_random_seed(seed);
    *runtime().config.lock().unwrap() = None;
    crate::modules::set_fp_index(opts.fp_index);
    crate::modules::set_num_workers(1);
    crate::modules::EXIT_REQUESTED.store(false, Relaxed);
}

impl App {
    /// `new TLCApp(...)` (`FastTool`): parse and process the spec, printing
    /// SANY's output. `Err`: the exit status after an error was reported.
    pub fn build(opts: Options) -> Result<App, i32> {
        crate::driver::pre_intern_model_values(&opts);
        setup_globals(&opts);
        let start = std::time::Instant::now();
        let built = crate::driver::front_end(&opts, start, false)?;
        // From now on, the spec is processed (TLCEvalDefinition works).
        runtime().checker.store(true, Relaxed);
        let mut files = vec![];
        if let Ok(ms) = crate::driver::load_spec(&opts) {
            for name in &ms.order {
                if let Some(m) = ms.get(name) {
                    let p = PathBuf::from(&*m.file);
                    if p.is_file() {
                        if let Some(f) = p.file_name() {
                            let f = f.to_string_lossy().to_string();
                            if !files.iter().any(|(n, _)| *n == f) {
                                files.push((f, p));
                            }
                        }
                    }
                }
            }
        }
        if let Some(c) = &opts.config {
            if let Some(f) = c.file_name() {
                files.push((f.to_string_lossy().to_string(), c.clone()));
            }
        }
        let root = built.model.spec.root_module.clone();
        Ok(App {
            model: built.model,
            opts,
            root,
            files,
        })
    }

    pub fn nvars(&self) -> usize {
        self.model.spec.vars.len()
    }

    pub fn check_deadlock(&self) -> bool {
        self.model.check_deadlock
    }

    /// `fingerPrint()`.
    pub fn fingerprint(&self, s: &[Value]) -> Result<u64, EvalError> {
        state_fingerprint(&self.model.spec, &self.model.fp, s)
    }

    /// `getInitStates(functor)`: `f` gets each initial state (level 1);
    /// returning false stops the enumeration.
    pub fn get_init_states(&self, f: &mut dyn FnMut(TLCState) -> bool) -> Result<(), EvalError> {
        let spec = self.model.spec.clone();
        runtime().level.store(0, Relaxed);
        crate::modules::set_current_state_fp(None);
        let mut sink = |st: &[Option<Value>]| -> Result<bool, EvalError> {
            let Some(vals) = st.iter().cloned().collect::<Option<Vec<Value>>>() else {
                let missing: Vec<String> = st
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| v.is_none())
                    .map(|(i, _)| spec.vars[i].to_string())
                    .collect();
                return Err(EvalError::assert_code(
                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL,
                    vec![
                        if missing.len() > 1 {
                            "s are".into()
                        } else {
                            " is".into()
                        },
                        missing.join(", "),
                    ],
                ));
            };
            let r = f(TLCState {
                vals: VArc::new(vals),
                level: 1,
                uid: 0,
            });
            runtime().level.store(0, Relaxed);
            Ok(r)
        };
        crate::enumerate::init_states(&spec, &self.model.init, &mut sink)
    }

    /// `getNextStates(curState)`: the successors of all actions; a deadlock
    /// or an incompletely specified successor is a `WorkerException`.
    pub fn get_next_states(&self, cur: &TLCState) -> Result<Vec<TLCState>, AppError> {
        let spec = &self.model.spec;
        runtime().level.store(cur.level as i64, Relaxed);
        crate::modules::set_current_state_fp(None);
        let mut next: Vec<Vec<Option<Value>>> = vec![];
        for a in &self.model.actions {
            let mut sink = |st: &[Option<Value>]| -> Result<bool, EvalError> {
                next.push(st.to_vec());
                Ok(true)
            };
            crate::enumerate::next_states(spec, &a.ir, &a.env, &cur.vals, &mut sink)?;
        }
        if next.is_empty() && self.check_deadlock() {
            return Err(AppError::Violation(WorkerException {
                msg: "Error: deadlock reached.".into(),
                state1: Some(cur.clone()),
                state2: None,
            }));
        }
        let mut res = Vec::with_capacity(next.len());
        for st in next {
            match st.iter().cloned().collect::<Option<Vec<Value>>>() {
                Some(vals) => res.push(TLCState {
                    vals: VArc::new(vals),
                    level: cur.level + 1,
                    uid: cur.uid,
                }),
                None => {
                    return Err(AppError::Violation(WorkerException {
                        msg: "Error: Successor state is not completely specified by the next-state action.".into(),
                        state1: Some(cur.clone()),
                        state2: Some(PState {
                            vals: st,
                            level: cur.level + 1,
                        }),
                    }))
                }
            }
        }
        Ok(res)
    }

    /// `checkState(s1, s2)`: invariants, and the implied-inits (`s1` is
    /// None) or implied actions.
    pub fn check_state(&self, s1: Option<&TLCState>, s2: &TLCState) -> Result<(), AppError> {
        let spec = &self.model.spec;
        let violation = |msg: String| {
            AppError::Violation(WorkerException {
                msg,
                state1: s1.cloned(),
                state2: Some(PState::of(s2)),
            })
        };
        runtime().level.store(s2.level as i64, Relaxed);
        for (name, inv, env) in &self.model.invariants {
            if !eval_pred(spec, inv, env, &s2.vals, None)? {
                return Err(violation(format!("Error: Invariant {} is violated.", name)));
            }
        }
        match s1 {
            None => {
                for (name, p, env) in &self.model.implied_inits {
                    if !eval_pred(spec, p, env, &s2.vals, None)? {
                        return Err(violation(format!(
                            "Error: Implied-init {} is violated.",
                            name
                        )));
                    }
                }
            }
            Some(s1) => {
                runtime().level.store(s1.level as i64, Relaxed);
                for (name, p, env) in &self.model.implied_actions {
                    if !eval_pred(spec, p, env, &s1.vals, Some(&s2.vals))? {
                        return Err(violation(format!(
                            "Error: Implied-action {} is violated.",
                            name
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    /// `isInModel(s)`: the state constraints.
    pub fn is_in_model(&self, s: &TLCState) -> Result<bool, EvalError> {
        runtime().level.store(s.level as i64, Relaxed);
        for c in &self.model.constraints {
            if !eval_pred(
                &self.model.spec,
                c,
                &crate::eval::Env::empty(),
                &s.vals,
                None,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `isInActions(s1, s2)`: the action constraints.
    pub fn is_in_actions(&self, s1: &TLCState, s2: &TLCState) -> Result<bool, EvalError> {
        runtime().level.store(s1.level as i64, Relaxed);
        for c in &self.model.action_constraints {
            if !eval_pred(
                &self.model.spec,
                c,
                &crate::eval::Env::empty(),
                &s1.vals,
                Some(&s2.vals),
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `TLCTrace.printTrace(s1, s2)`: `fps` is the path to `s1` (its
    /// initial state first).
    pub fn print_trace(&self, fps: &[u64], s2: Option<&PState>) -> Result<(), EvalError> {
        match s2 {
            None => crate::checker::print_trace_path(&self.model, fps, None),
            Some(p) => match p.complete() {
                Some(v) => crate::checker::print_trace_path(&self.model, fps, Some(&v)),
                None => {
                    let info = "<Action>".to_string();
                    crate::checker::print_trace_path_partial(&self.model, fps, &p.vals, &info)
                }
            },
        }
    }

    /// `state.toString()`.
    pub fn state_string(&self, s: &[Value]) -> String {
        crate::checker::state_to_string(&self.model.spec, s)
    }
}

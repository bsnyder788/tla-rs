//! Breadth-first model checker (port of `tlc2.tool.ModelChecker` / `Worker`).

use crate::compile::Spec;
use crate::ec;
use crate::enumerate::{init_states, next_states};
use crate::eval::*;
use crate::fp64::Fp64;
use crate::ir::*;
use crate::mp;
use crate::value::*;
use std::collections::{HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

/// Fingerprints are already uniformly distributed: identity hashing.
#[derive(Default)]
pub struct IdHasher(u64);
impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}
pub type FpSet = HashSet<u64, BuildHasherDefault<IdHasher>>;

/// A subaction of the next-state relation (TLC `Action`).
#[derive(Clone)]
pub struct Action {
    pub name: Option<String>,
    pub params: Vec<Value>,
    pub ir: IrRef,
    pub env: Env,
}

impl Action {
    pub fn location(&self, spec: &Spec) -> String {
        let name = self.name.clone().unwrap_or_else(|| "Action".to_string());
        let params = if self.params.is_empty() {
            String::new()
        } else {
            format!("({})", self.params.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(","))
        };
        format!("<{}{} {}>", name, params, location(spec, &self.ir))
    }
}

pub fn location(spec: &Spec, ir: &Ir) -> String {
    let s = ir.span;
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        s.line,
        s.col,
        s.end_line,
        s.end_col.saturating_sub(1),
        spec.module_names.get(ir.module as usize).map(|s| s.as_str()).unwrap_or("?")
    )
}

pub struct Model {
    pub spec: Arc<Spec>,
    pub init: IrRef,
    pub actions: Vec<Action>,
    pub invariants: Vec<(String, IrRef, Env)>,
    pub implied_actions: Vec<(String, IrRef, Env)>,
    /// State-level properties checked on initial states only.
    pub implied_inits: Vec<(String, IrRef, Env)>,
    pub constraints: Vec<IrRef>,
    pub action_constraints: Vec<IrRef>,
    pub check_deadlock: bool,
    pub fp: Fp64,
}

/// Split the next-state relation into subactions (TLC `Spec.processActions`).
pub fn split_actions(spec: &Arc<Spec>, ir: &IrRef, env: &Env, name: Option<(String, Vec<Value>)>, out: &mut Vec<Action>) {
    let ctx = Ctx::new(spec, StateView::None, StateView::None);
    match &ir.kind {
        IrKind::Or(items) => {
            for it in items {
                split_actions(spec, it, env, name.clone(), out);
            }
            return;
        }
        IrKind::Call(id, args) => {
            let op = &spec.ops[*id];
            if let Some(body) = &op.body {
                if let Ok(e2) = crate::eval::bind_args_nocache(&ctx, args, env) {
                    // Parameters are the op's own params: their values if constant.
                    let mut params = vec![];
                    for k in (0..op.own_params).rev() {
                        if let Ok(v) = lookup(&ctx, &e2, k) {
                            params.push(v);
                        }
                    }
                    split_actions(spec, body, &e2, Some((op.name.clone(), params)), out);
                    return;
                }
            }
        }
        IrKind::Exists(bounds, body) => {
            let mut envs = vec![];
            let ok = for_each_binding(&ctx, bounds, env, &mut |e| {
                envs.push(e.clone());
                Ok(true)
            });
            if ok.is_ok() {
                for e in envs {
                    split_actions(spec, body, &e, name.clone(), out);
                }
                return;
            }
        }
        IrKind::Let(defs, body) => {
            // The action's env outlives a single state: LET slots must not cache.
            let e2 = crate::eval::push_let_nocache(env, defs);
            split_actions(spec, body, &e2, name, out);
            return;
        }
        _ => {}
    }
    let (n, p) = match name {
        Some((n, p)) => (Some(n), p),
        None => (None, vec![]),
    };
    out.push(Action { name: n, params: p, ir: ir.clone(), env: env.clone() });
}

pub fn state_to_string(spec: &Spec, s: &[Value]) -> String {
    let mut out = String::new();
    if spec.vars.len() == 1 {
        out.push_str(spec.vars[0].as_str());
        out.push_str(" = ");
        out.push_str(&crate::pretty::ppr(&s[0]));
        out.push('\n');
    } else {
        for (i, v) in spec.vars.iter().enumerate() {
            out.push_str("/\\ ");
            out.push_str(v.as_str());
            out.push_str(" = ");
            out.push_str(&crate::pretty::ppr(&s[i]));
            out.push('\n');
        }
    }
    out
}

static DIFF_TRACE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `-difftrace` (`TLCGlobals.printDiffsOnly`).
pub fn set_diff_trace(on: bool) {
    DIFF_TRACE.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// State as printed in an error trace (`StatePrinter`): with `-difftrace`
/// only the variables that changed w.r.t. the previous state.
pub fn trace_state_string(spec: &Spec, s: &[Value], prev: Option<&[Value]>) -> String {
    match prev {
        Some(p) if DIFF_TRACE.load(std::sync::atomic::Ordering::Relaxed) => {
            let changed = |i: usize| !s[i].equals(&p[i]).unwrap_or(false);
            let mut out = String::new();
            if spec.vars.len() == 1 {
                if changed(0) {
                    out.push_str(&format!("{} = {}\n", spec.vars[0].as_str(), crate::pretty::ppr(&s[0])));
                }
            } else {
                for (i, v) in spec.vars.iter().enumerate() {
                    if changed(i) {
                        out.push_str(&format!("/\\ {} = {}\n", v.as_str(), crate::pretty::ppr(&s[i])));
                    }
                }
            }
            out
        }
        _ => state_to_string(spec, s),
    }
}

/// Message text of an evaluation error, as TLC would print it.
pub fn error_text(e: &EvalError) -> String {
    match e.code {
        Some(c) => mp::get_message(mp::NONE, c, &e.params),
        None => e.msg.clone(),
    }
}

pub struct Stats {
    pub generated: u64,
    pub distinct: u64,
    pub left: u64,
    pub depth: u64,
    pub outdegree: std::collections::BTreeMap<u32, u64>,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Outcome {
    Success,
    /// Error with EC code.
    Error(i32),
}

struct TraceRec {
    parent: u64,
    fp: u64,
}

pub struct Checker {
    pub m: Model,
    seen: FpSet,
    trace: Vec<TraceRec>,
    queue: VecDeque<(Arc<Vec<Value>>, u64, u32)>,
    pub stats: Stats,
    /// Liveness checking (behavior graph), if there are temporal properties.
    pub live: Option<crate::liveness::LiveCheck>,
    /// `Worker.multiplier` (sizing of the per-state successor sets).
    live_multiplier: usize,
    /// Do not print the final statistics (TLC returns early in some cases).
    skip_summary: bool,
}

fn complete(st: &[Option<Value>]) -> Option<Vec<Value>> {
    st.iter().cloned().collect()
}

impl Checker {
    pub fn new(m: Model) -> Self {
        Checker {
            m,
            seen: FpSet::default(),
            trace: vec![],
            queue: VecDeque::new(),
            stats: Stats { generated: 0, distinct: 0, left: 0, depth: 0, outdegree: Default::default() },
            live: None,
            live_multiplier: 1,
            skip_summary: false,
        }
    }

    fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        let mut fp = self.m.fp.new_fp();
        for v in s {
            fp = v.fingerprint(&self.m.fp, fp)?;
        }
        Ok(fp)
    }

    fn holds(&self, ir: &IrRef, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        self.holds_in(ir, &Env::empty(), s0, s1)
    }

    fn holds_in(&self, ir: &IrRef, env: &Env, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        let ctx = Ctx::new(
            &self.m.spec,
            StateView::Full(s0),
            match s1 {
                Some(s) => StateView::Full(s),
                None => StateView::None,
            },
        );
        eval_bool(&ctx, ir, env)
    }

    fn in_model(&self, s: &[Value]) -> VResult<bool> {
        for c in &self.m.constraints {
            if !self.holds(c, s, None)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn in_actions(&self, s0: &[Value], s1: &[Value]) -> VResult<bool> {
        for c in &self.m.action_constraints {
            if !self.holds(c, s0, Some(s1))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Run model checking; prints TLC messages and returns the outcome.
    pub fn run(&mut self) -> Outcome {
        let start = std::time::Instant::now();
        let r = self.run_inner();
        let outcome = match r {
            Ok(o) => o,
            Err(e) => {
                let code = e.code.unwrap_or(ec::GENERAL);
                if e.code.is_some() {
                    mp::print_error(code, &e.params);
                } else {
                    mp::print_error(ec::GENERAL, &[e.msg.clone()]);
                }
                Outcome::Error(code)
            }
        };
        if !self.skip_summary {
            self.print_summary(outcome == Outcome::Success);
        }
        let _ = start;
        outcome
    }

    fn update_runtime(&self) {
        let r = runtime();
        use std::sync::atomic::Ordering::Relaxed;
        r.generated.store(self.stats.generated as i64, Relaxed);
        r.distinct.store(self.seen.len() as i64, Relaxed);
        r.queue.store(self.queue.len() as i64, Relaxed);
        r.diameter.store(self.stats.depth as i64, Relaxed);
    }

    fn run_inner(&mut self) -> Result<Outcome, EvalError> {
        let spec = self.m.spec.clone();
        mp::print_message(ec::TLC_COMPUTING_INIT, &[]);
        // ---- initial states
        let mut inits: Vec<Vec<Option<Value>>> = vec![];
        {
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                inits.push(st.to_vec());
                Ok(true)
            };
            crate::modules::set_current_state_fp(None);
            init_states(&spec, &self.m.init, &mut sink)?;
        }
        for st in inits {
            // DoInitFunctor.addElement: progress at powers of two.
            if self.stats.generated > 1 && self.stats.generated.is_power_of_two() {
                mp::print_message(ec::TLC_COMPUTING_INIT_PROGRESS, &[self.stats.generated.to_string()]);
            }
            self.stats.generated += 1;
            let s = match complete(&st) {
                Some(s) => s,
                None => {
                    let missing: Vec<String> = st
                        .iter()
                        .enumerate()
                        .filter(|(_, v)| v.is_none())
                        .map(|(i, _)| spec.vars[i].to_string())
                        .collect();
                    mp::print_error(
                        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL,
                        &[if missing.len() > 1 { "s are".into() } else { " is".into() }, missing.join(", ")],
                    );
                    return Ok(Outcome::Error(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL));
                }
            };
            let in_model = self.in_model(&s)?;
            let s = Arc::new(s);
            let mut seen = false;
            if in_model {
                let fp = self.fingerprint(&s)?;
                seen = !self.seen.insert(fp);
                if !seen {
                    let idx = self.trace.len() as u64;
                    self.trace.push(TraceRec { parent: u64::MAX, fp });
                    self.stats.depth = self.stats.depth.max(1);
                    self.queue.push_back((s.clone(), idx, 1));
                    if let Some(live) = self.live.as_mut() {
                        if let Err(e) = live.add_init_state(&s, fp) {
                            return Ok(Outcome::Error(crate::liveness::report_error(&e)));
                        }
                    }
                }
            }
            if seen {
                continue;
            }
            for (name, inv, ienv) in &self.m.invariants {
                let ok = match self.holds_in(inv, ienv, &s, None) {
                    Ok(b) => b,
                    Err(e) => {
                        mp::print_error(ec::TLC_INVARIANT_EVALUATION_FAILED, &[name.clone(), error_text(&e)]);
                        return Ok(Outcome::Error(ec::TLC_INVARIANT_EVALUATION_FAILED));
                    }
                };
                if !ok {
                    mp::print_error(ec::TLC_INVARIANT_VIOLATED_INITIAL, &[name.clone(), state_to_string(&spec, &s)]);
                    return Ok(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_INITIAL));
                }
            }
            for (name, p, penv) in &self.m.implied_inits {
                let ok = match self.holds_in(p, penv, &s, None) {
                    Ok(b) => b,
                    Err(e) => {
                        mp::print_error(ec::TLC_INITIAL_STATE, &[error_text(&e), state_to_string(&spec, &s)]);
                        return Ok(Outcome::Error(e.code.unwrap_or(ec::GENERAL)));
                    }
                };
                if !ok {
                    mp::print_error(ec::TLC_PROPERTY_VIOLATED_INITIAL, &[name.clone(), state_to_string(&spec, &s)]);
                    return Ok(Outcome::Error(ec::TLC_PROPERTY_VIOLATED_INITIAL));
                }
            }
        }
        let n = self.stats.generated;
        let plural = if n == 1 { "" } else { "s" };
        if n == self.seen.len() as u64 {
            mp::print_message(ec::TLC_INIT_GENERATED1, &[n.to_string(), plural.into()]);
        } else {
            mp::print_message(ec::TLC_INIT_GENERATED2, &[n.to_string(), plural.into(), self.seen.len().to_string()]);
        }
        self.update_runtime();

        // Finished if there is no next-state relation (ModelChecker.modelCheckImpl).
        if self.m.actions.is_empty() {
            if self.queue.is_empty() {
                self.report_success();
                return Ok(Outcome::Success);
            }
            self.skip_summary = true;
            return Ok(Outcome::Error(mp::print_error(ec::TLC_STATES_AND_NO_NEXT_ACTION, &[])));
        }

        // ---- BFS
        let actions = self.m.actions.clone();
        while let Some((cur, cur_idx, level)) = self.queue.pop_front() {
            if crate::modules::EXIT_REQUESTED.load(std::sync::atomic::Ordering::Relaxed) {
                // TLCSet("exit", TRUE): stop exploring (ModelChecker.stop()).
                self.queue.push_front((cur, cur_idx, level));
                break;
            }
            crate::modules::set_current_state_fp(Some(self.trace[cur_idx as usize].fp));
            runtime().level.store(level as i64, std::sync::atomic::Ordering::Relaxed);
            let pre = self.stats.generated;
            let mut unseen_succ: u32 = 0;
            let mut live_set = if self.live.is_some() {
                Some(crate::liveness::SetOfStates::new(self.live_multiplier * 16))
            } else {
                None
            };
            for (ai, action) in actions.iter().enumerate() {
                let mut stop: Option<Outcome> = None;
                let mut perr: Option<EvalError> = None;
                let r = {
                    let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                        // Worker.addElement: process each successor as it is generated.
                        match self.add_successor(st, ai, &cur, cur_idx, level, &mut unseen_succ, &mut live_set) {
                            Ok(None) => Ok(true),
                            Ok(Some(o)) => {
                                stop = Some(o);
                                Ok(false)
                            }
                            Err(e) => {
                                perr = Some(e);
                                Ok(false)
                            }
                        }
                    };
                    crate::enumerate::next_states_counted(&spec, &action.ir, &action.env, &cur, &mut sink)
                };
                if let Some(e) = perr {
                    return Err(e);
                }
                if let Some(o) = stop {
                    return Ok(o);
                }
                match r {
                    Ok(extra) => self.stats.generated += extra,
                    Err(e) => return self.next_failed(&cur, cur_idx, e),
                }
            }
            if self.m.check_deadlock && pre == self.stats.generated {
                mp::print_error(ec::TLC_DEADLOCK_REACHED, &[]);
                self.print_trace(cur_idx, None)?;
                return Ok(Outcome::Error(ec::TLC_DEADLOCK_REACHED));
            }
            // Finally, add the state to the behavior graph (Worker.doNextCheckLiveness).
            if let Some(mut ls) = live_set {
                let cur_fp = self.trace[cur_idx as usize].fp;
                ls.put(cur_fp, cur.clone());
                let items = ls.items();
                let r = self.live.as_mut().unwrap().add_next_state(&cur, cur_fp, &items);
                match r {
                    Ok(false) => {}
                    Ok(true) => return Ok(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)),
                    Err(e) => {
                        let code = crate::liveness::report_error(&e);
                        self.print_trace(cur_idx, None)?;
                        return Ok(Outcome::Error(code));
                    }
                }
                if ls.capacity() > self.live_multiplier * 16 {
                    self.live_multiplier += 1;
                }
            }
            *self.stats.outdegree.entry(unseen_succ).or_insert(0) += 1;
            self.update_runtime();
        }
        // Always check liveness properties at the end.
        if self.live.is_some() {
            mp::print_message(
                ec::TLC_PROGRESS_STATS,
                &[
                    self.stats.depth.max(1).to_string(),
                    mp::format(self.stats.generated as i64),
                    mp::format(self.seen.len() as i64),
                    mp::format(self.queue.len() as i64),
                ],
            );
            match self.live.as_mut().unwrap().final_check() {
                Ok(crate::liveness::LiveResult::Ok) => {}
                Ok(crate::liveness::LiveResult::Violated) => {
                    return Ok(Outcome::Error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED));
                }
                Err(e) => {
                    return Ok(Outcome::Error(crate::liveness::report_error(&e)));
                }
            }
        }
        self.report_success();
        Ok(Outcome::Success)
    }


    /// `Worker.addElement`: count, check and enqueue one successor of `cur`.
    #[allow(clippy::too_many_arguments)]
    /// Worker.addElement. Constraints, invariants etc. are evaluated with the
    /// successor as `s0`, so `TLCGet("level")` is the successor's level.
    fn add_successor(
        &mut self,
        st: &[Option<Value>],
        ai: usize,
        cur: &Arc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        use std::sync::atomic::Ordering::Relaxed;
        runtime().level.store(level as i64 + 1, Relaxed);
        let r = self.add_successor_inner(st, ai, cur, cur_idx, level, unseen_succ, live_set);
        runtime().level.store(level as i64, Relaxed);
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn add_successor_inner(
        &mut self,
        st: &[Option<Value>],
        ai: usize,
        cur: &Arc<Vec<Value>>,
        cur_idx: u64,
        level: u32,
        unseen_succ: &mut u32,
        live_set: &mut Option<crate::liveness::SetOfStates>,
    ) -> VResult<Option<Outcome>> {
        let spec = self.m.spec.clone();
        let actions = &self.m.actions;
        let action = actions[ai].clone();
        let _ = &action;
                    self.stats.generated += 1;
                    let s = match complete(st) {
                        Some(s) => s,
                        None => {
                            let missing: Vec<String> = st
                                .iter()
                                .enumerate()
                                .filter(|(_, v)| v.is_none())
                                .map(|(i, _)| spec.vars[i].to_string())
                                .collect();
                            let plural = if missing.len() > 1 { "s are" } else { " is" };
                            if actions.len() == 1 {
                                mp::print_error(
                                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                                    &[plural.into(), missing.join(", ")],
                                );
                            } else {
                                mp::print_error(
                                    ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                                    &[
                                        action.name.clone().unwrap_or_else(|| "UnnamedAction".into()),
                                        plural.into(),
                                        missing.join(", "),
                                    ],
                                );
                            }
                            self.print_trace(cur_idx, None)?;
                            return Ok(Some(Outcome::Error(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT)));
                        }
                    };
                    let in_model = self.in_model(&s)? && self.in_actions(&cur, &s)?;
                    let mut unseen = true;
                    let mut fp = 0;
                    let s = Arc::new(s);
                    if in_model {
                        fp = self.fingerprint(&s)?;
                        unseen = self.seen.insert(fp);
                        if let Some(ls) = live_set.as_mut() {
                            ls.put(fp, s.clone());
                        }
                    }
                    if unseen && in_model {
                        self.trace.push(TraceRec { parent: cur_idx, fp });
                        self.stats.depth = self.stats.depth.max(level as u64 + 1);
                        *unseen_succ += 1;
                    }
                    let succ_idx = self.trace.len() as u64 - 1;
                    if unseen {
                        for (name, inv, ienv) in &self.m.invariants {
                            let ok = match self.holds_in(inv, ienv, &s, None) {
                                Ok(b) => b,
                                Err(e) => {
                                    mp::print_error(
                                        ec::TLC_INVARIANT_EVALUATION_FAILED,
                                        &[name.clone(), error_text(&e)],
                                    );
                                    self.print_trace(cur_idx, Some(&s))?;
                                    return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_EVALUATION_FAILED)));
                                }
                            };
                            if !ok {
                                mp::print_error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, &[name.clone()]);
                                if in_model {
                                    self.print_trace(succ_idx, None)?;
                                } else {
                                    self.print_trace(cur_idx, Some(&s))?;
                                }
                                return Ok(Some(Outcome::Error(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR)));
                            }
                        }
                    }
                    for (name, act, aenv) in &self.m.implied_actions {
                        let ok = match self.holds_in(act, aenv, &cur, Some(&s)) {
                            Ok(b) => b,
                            Err(e) => {
                                mp::print_error(
                                    ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                                    &[name.clone(), error_text(&e)],
                                );
                                self.print_trace(cur_idx, Some(&s))?;
                                return Ok(Some(Outcome::Error(ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED)));
                            }
                        };
                        if !ok {
                            mp::print_error(ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, &[name.clone()]);
                            if unseen && in_model {
                                self.print_trace(succ_idx, None)?;
                            } else {
                                self.print_trace(cur_idx, Some(&s))?;
                            }
                            return Ok(Some(Outcome::Error(ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR)));
                        }
                    }
                    if in_model && unseen {
                        self.queue.push_back((s, succ_idx, level + 1));
                    }
                        Ok(None)
    }

    fn next_failed(&mut self, cur: &[Value], cur_idx: u64, e: EvalError) -> Result<Outcome, EvalError> {
        let _ = cur;
        let code = e.code.unwrap_or(ec::GENERAL);
        if e.code.is_some() {
            mp::print_error(code, &e.params);
        } else {
            mp::print_error(ec::GENERAL, &[e.msg.clone()]);
        }
        self.print_trace(cur_idx, None)?;
        // ModelChecker: re-run the failing step with CallStackTool and report
        // the nested expressions (TLC_NESTED_EXPRESSION).
        let spec = self.m.spec.clone();
        crate::eval::callstack::start();
        let mut failed = false;
        for a in &self.m.actions {
            let mut sink = |_: &[Option<Value>]| -> VResult<bool> { Ok(true) };
            if next_states(&spec, &a.ir, &a.env, cur, &mut sink).is_err() {
                failed = true;
                break;
            }
        }
        let stack = crate::eval::callstack::take(&spec);
        if failed {
            mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
        }
        Ok(Outcome::Error(code))
    }

    fn report_success(&self) {
        let distinct = self.seen.len() as f64;
        let generated = self.stats.generated as f64;
        let optimistic = distinct * ((generated - distinct) / 2f64.powi(64));
        // ModelChecker.reportSuccess(FPSet, long): the one-parameter form is used
        // whenever the optimistic estimate is below 1E-10 (including 0 states).
        if optimistic < 1e-10 {
            mp::print_message(ec::TLC_SUCCESS, &[format!("val = {}", probability_to_string(optimistic, 2))]);
        } else {
            // Actual-fingerprint estimate: 1 / (minimum distance between fingerprints).
            let mut fps: Vec<u64> = self.seen.iter().copied().collect();
            fps.sort_unstable();
            let mut dist = u64::MAX;
            for w in fps.windows(2) {
                dist = dist.min(w[1] - w[0]);
            }
            let actual = 1.0 / dist as f64;
            mp::print_message(
                ec::TLC_SUCCESS,
                &[
                    format!("val = {}", probability_to_string(optimistic, 2)),
                    format!("val = {}", probability_to_string(round_sig(actual, 2), 2)),
                ],
            );
        }
    }

    fn print_summary(&self, success: bool) {
        mp::print_message(
            ec::TLC_STATS,
            &[self.stats.generated.to_string(), self.seen.len().to_string(), self.queue.len().to_string()],
        );
        mp::print_message(
            ec::TLC_SEARCH_DEPTH,
            &[if self.stats.generated == 0 { "0".into() } else { self.stats.depth.to_string() }],
        );
        if success {
            let obs: u64 = self.stats.outdegree.values().sum();
            if obs > 0 {
                let min = *self.stats.outdegree.keys().next().unwrap();
                let max = *self.stats.outdegree.keys().last().unwrap();
                let sum: u64 = self.stats.outdegree.iter().map(|(k, v)| *k as u64 * v).sum();
                let mean = sum as f64 / obs as f64;
                let pos = (obs as f64 * 0.95) as u64;
                let mut cnt = 0;
                let mut p95 = 0;
                for (k, v) in &self.stats.outdegree {
                    cnt += v;
                    if cnt > pos {
                        p95 = *k;
                        break;
                    }
                }
                mp::print_message(
                    ec::TLC_STATE_GRAPH_OUTDEGREE,
                    &[min.to_string(), java_round(mean).to_string(), p95.to_string(), max.to_string()],
                );
            }
        }
    }

    // ------------------------------------------------------------- traces

    /// Reconstruct the states on the path to trace record `idx` by replaying
    /// fingerprints (like TLCTrace.getTrace).
    fn reconstruct(&self, idx: u64) -> VResult<Vec<(Vec<Value>, String)>> {
        let mut fps = vec![];
        let mut cur = idx;
        loop {
            let r = &self.trace[cur as usize];
            fps.push(r.fp);
            if r.parent == u64::MAX {
                break;
            }
            cur = r.parent;
        }
        fps.reverse();
        let spec = self.m.spec.clone();
        let mut out: Vec<(Vec<Value>, String)> = vec![];
        // initial state
        let mut first = None;
        {
            let mut cands = vec![];
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                if let Some(s) = complete(st) {
                    cands.push(s);
                }
                Ok(true)
            };
            crate::modules::reset_random();
            crate::modules::set_current_state_fp(None);
            init_states(&spec, &self.m.init, &mut sink)?;
            for s in cands {
                if self.fingerprint(&s)? == fps[0] {
                    first = Some(s);
                    break;
                }
            }
        }
        let first = first.ok_or_else(|| EvalError::new("Failed to recover the initial state from its fingerprint."))?;
        out.push((first, "<Initial predicate>".into()));
        for &target in &fps[1..] {
            let prev = out.last().unwrap().0.clone();
            let mut found = None;
            for a in &self.m.actions {
                let mut cands = vec![];
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    if let Some(s) = complete(st) {
                        cands.push(s);
                    }
                    Ok(true)
                };
                crate::modules::set_current_state_fp(Some(self.fingerprint(&prev)?));
                next_states(&spec, &a.ir, &a.env, &prev, &mut sink)?;
                for s in cands {
                    if self.fingerprint(&s)? == target {
                        found = Some((s, a.location(&spec)));
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            out.push(found.ok_or_else(|| EvalError::new("Failed to recover the state from its fingerprint."))?);
        }
        Ok(out)
    }

    fn print_trace(&self, idx: u64, extra: Option<&[Value]>) -> VResult<()> {
        let spec = self.m.spec.clone();
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        let states = self.reconstruct(idx)?;
        let mut n = 0;
        for (k, (s, info)) in states.iter().enumerate() {
            n += 1;
            // The final state of a safety trace is printed in full.
            let last = extra.is_none() && k + 1 == states.len();
            let prev = if k == 0 || last { None } else { Some(&states[k - 1].0[..]) };
            mp::print_state(ec::TLC_STATE_PRINT2, &[n.to_string(), info.clone(), trace_state_string(&spec, s, prev)]);
        }
        if let Some(s) = extra {
            n += 1;
            let prev = &states.last().unwrap().0;
            let mut info = "<Action>".to_string();
            for a in &self.m.actions {
                let mut hit = false;
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    if let Some(x) = complete(st) {
                        if x.len() == s.len() && x.iter().zip(s.iter()).all(|(a, b)| a.equals(b).unwrap_or(false)) {
                            hit = true;
                            return Ok(false);
                        }
                    }
                    Ok(true)
                };
                next_states(&spec, &a.ir, &a.env, prev, &mut sink)?;
                if hit {
                    info = a.location(&spec);
                    break;
                }
            }
            mp::print_state(ec::TLC_STATE_PRINT2, &[n.to_string(), info, state_to_string(&spec, s)]);
        }
        Ok(())
    }
}

/// Java `Math.round(double)`.
fn java_round(x: f64) -> i64 {
    (x + 0.5).floor() as i64
}

fn round_sig(x: f64, digits: i32) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    let d = x.abs().log10().floor() as i32 + 1;
    let p = 10f64.powi(digits - d);
    (x * p).round() / p
}

/// Java `Double.toString(double)`.
pub fn java_double_to_string(v: f64) -> String {
    if v == 0.0 {
        return "0.0".into();
    }
    let a = v.abs();
    if (1e-3..1e7).contains(&a) {
        let s = format!("{}", v);
        if s.contains('.') {
            s
        } else {
            format!("{}.0", s)
        }
    } else {
        let s = format!("{:e}", v);
        let (m, e) = s.split_once('e').unwrap();
        let m = if m.contains('.') { m.to_string() } else { format!("{}.0", m) };
        format!("{}E{}", m, e)
    }
}

/// Port of `AbstractChecker.ProbabilityToString`.
pub fn probability_to_string(val: f64, significant: usize) -> String {
    if val == 0.0 {
        return "0.0".into();
    }
    let vs: Vec<char> = java_double_to_string(val).chars().collect();
    let len = vs.len();
    let mut result = String::new();
    let mut next = 0;
    let mut found = 0;
    while next < len && vs[next] == '0' {
        next += 1;
    }
    while next < len && vs[next].is_ascii_digit() {
        result.push(vs[next]);
        found += 1;
        next += 1;
    }
    if next == len {
        return result;
    } else if vs[next] != '.' {
        return vs.iter().collect();
    }
    if found >= significant {
        next += 1;
        while next < len && vs[next].is_ascii_digit() {
            next += 1;
        }
    } else {
        next += 1;
        result.push('.');
        if found == 0 {
            while next < len && vs[next] == '0' {
                next += 1;
                result.push('0');
            }
        }
        while next < len && vs[next].is_ascii_digit() && found < significant {
            result.push(vs[next]);
            next += 1;
            found += 1;
        }
        if next < len && vs[next].is_ascii_digit() && vs[next].to_digit(10).unwrap() >= 5 {
            let mut r: Vec<char> = result.chars().collect();
            let mut prev = r.len() as isize - 1;
            loop {
                if prev < 0 {
                    r.insert(0, '1');
                    break;
                }
                let c = r[prev as usize];
                if c.is_ascii_digit() {
                    if c == '9' {
                        r[prev as usize] = '0';
                    } else {
                        r[prev as usize] = char::from_digit(c.to_digit(10).unwrap() + 1, 10).unwrap();
                        break;
                    }
                }
                prev -= 1;
            }
            result = r.into_iter().collect();
        }
        while next < len && vs[next].is_ascii_digit() {
            next += 1;
        }
    }
    if next >= len {
        return result;
    }
    if vs[next] == 'E' {
        next += 1;
        result.push('E');
        while next < len {
            result.push(vs[next]);
            next += 1;
        }
        return result;
    }
    vs.iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn prob() {
        assert_eq!(java_double_to_string(5.421010862427522E-20), "5.421010862427522E-20");
        assert_eq!(probability_to_string(5.421010862427522E-20, 2), "5.4E-20");
        assert_eq!(probability_to_string(1.0E-18, 2), "1.0E-18");
    }
}

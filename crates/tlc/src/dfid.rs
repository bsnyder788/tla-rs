//! Depth-first iterative deepening (port of `tlc2.tool.DFIDModelChecker`,
//! `DFIDWorker` and `tlc2.tool.fp.dfid.MemFPIntSet`). Single worker only,
//! no liveness checking (like TLC).

use crate::varc::VArc;
use crate::checker::{
    error_text, probability_to_string, state_to_string, trace_state_string, Model,
};
use crate::driver::{Built, Options};
use crate::ec;
use crate::enumerate::{init_states, next_states};
use crate::eval::{eval_bool, runtime, Ctx, Env, StateView};
use crate::jrandom::RandomGenerator;
use crate::mp;
use crate::value::{EvalError, VResult, Value};
use std::collections::HashMap;
use std::sync::atomic::Ordering::Relaxed;

type State = VArc<Vec<Value>>;

const NEW: i32 = 0;
const DONE: i32 = 1;
const LEVELED_MASK: i32 = 0x2;
const DONE_MASK: i32 = 0x1;

/// `MemFPIntSet` (only what affects observable behavior).
struct FpIntSet {
    map: HashMap<u64, i32>,
    /// Insertion order (for `checkFPs` bucket layout we only need the set).
    level: i32,
    leveled: i32,
}

impl FpIntSet {
    fn new() -> Self {
        FpIntSet {
            map: HashMap::new(),
            level: 1,
            leveled: 0,
        }
    }
    fn inc_level(&mut self) {
        self.level += 1;
        self.leveled = 2 - self.leveled;
    }
    fn is_completed(&self, status: i32) -> bool {
        (status & LEVELED_MASK) == self.leveled || (status & DONE_MASK) == DONE
    }
    fn is_done(status: i32) -> bool {
        (status & DONE_MASK) == DONE
    }
    fn get_level(status: i32) -> i32 {
        ((status as u32) >> 2) as i32
    }
    fn is_leaf(&self, status: i32) -> bool {
        status == NEW || Self::get_level(status) == self.level
    }
    fn set_status(&mut self, fp: u64, status: i32) -> i32 {
        match self.map.get_mut(&fp) {
            Some(s) => {
                let old = *s;
                *s = old | status;
                old
            }
            None => {
                self.map
                    .insert(fp, (self.level << 2) | self.leveled | status);
                NEW
            }
        }
    }
    fn get_status(&self, fp: u64) -> i32 {
        self.map.get(&fp).copied().unwrap_or(NEW)
    }
    fn set_leveled(&mut self, fp: u64) {
        let l = self.leveled;
        if let Some(s) = self.map.get_mut(&fp) {
            *s = (*s & !LEVELED_MASK) | l;
        }
    }
    fn size(&self) -> i64 {
        self.map.len() as i64
    }

    /// `MemFPIntSet.checkFPs` (including its sign-extension quirks).
    fn check_fps(&self) -> i64 {
        // Table capacity: 2^16, doubled whenever count reaches 20 * capacity.
        let mut cap: u64 = 1 << 16;
        while (self.map.len() as u64) > cap * 20 {
            cap *= 2;
        }
        let mask = cap - 1;
        let xv =
            |fp: u64| -> i64 { (((fp >> 32) as i32 as i64) << 32) | ((fp as u32) as i32 as i64) };
        let mut buckets: Vec<(u64, i64)> = self.map.keys().map(|&fp| (fp & mask, xv(fp))).collect();
        buckets.sort();
        let mut dis = i64::MAX;
        let n = buckets.len();
        if n <= 20000 {
            for a in 0..n {
                for b in a + 1..n {
                    let (ba, x) = buckets[a];
                    let (bb, y) = buckets[b];
                    if ba == bb {
                        dis = dis.min(x.wrapping_sub(y).wrapping_abs());
                    } else {
                        let d = if x > y {
                            x.wrapping_sub(y)
                        } else {
                            y.wrapping_sub(x)
                        };
                        if d >= 0 {
                            dis = dis.min(d);
                        }
                    }
                }
            }
        } else {
            let mut xs: Vec<i64> = buckets.iter().map(|b| b.1).collect();
            xs.sort();
            for w in xs.windows(2) {
                let d = w[1].wrapping_sub(w[0]);
                if d >= 0 {
                    dis = dis.min(d);
                }
            }
        }
        dis
    }
}

/// `BigDecimal.valueOf(1d).divide(BigDecimal.valueOf(dis), new MathContext(2)).doubleValue()`.
fn one_over_2sig(dis: i64) -> f64 {
    if dis <= 0 {
        return 1.0 / dis as f64;
    }
    let d = dis as u128;
    // Smallest k with 10^k >= d, so 10^(k+1)/d is in [1, 10] * 10.
    let mut k = 0u32;
    while 10u128.pow(k) < d {
        k += 1;
    }
    let num = 10u128.pow(k + 1);
    let mut m = num / d;
    let rem = num % d;
    let mut e = k + 1;
    if m < 10 {
        // 10^k == d exactly handled below; otherwise scale once more.
        let num2 = num * 10;
        m = num2 / d;
        let rem2 = num2 % d;
        e += 1;
        if rem2 * 2 >= d {
            m += 1;
        }
    } else if rem * 2 >= d {
        m += 1;
    }
    if m >= 100 {
        m /= 10;
        e -= 1;
    }
    format!("{}E-{}", m, e).parse::<f64>().unwrap_or(0.0)
}

pub fn print_banner(seed: i64, workers: usize, fp_index: usize) {
    print_mc_banner(
        ec::TLC_MODE_MC_DFS,
        seed,
        workers,
        fp_index,
        "MemFPIntSet",
        "",
    );
}

/// `TLC.printStartupBanner(TLC_MODE_MC | TLC_MODE_MC_DFS, ...)`.
pub fn print_mc_banner(
    mode: i32,
    seed: i64,
    workers: usize,
    fp_index: usize,
    fpset: &str,
    queue: &str,
) {
    let p = crate::simulate::runtime_params();
    mp::print_message(
        mode,
        &[
            workers.to_string(),
            if workers == 1 {
                String::new()
            } else {
                "s".into()
            },
            p.cores,
            p.os_name,
            p.os_version,
            p.os_arch,
            "Rust".into(),
            "".into(),
            "64bit".into(),
            "0".into(),
            "0".into(),
            seed.to_string(),
            fp_index.to_string(),
            std::process::id().to_string(),
            fpset.into(),
            queue.into(),
        ],
    );
}

struct Dfid<'m> {
    m: &'m Model,
    fpset: FpIntSet,
    gen: i64,
    init_states: Vec<State>,
    init_fps: Vec<u64>,
    // worker state
    state_stack: Vec<State>,
    fp_stack: Vec<u64>,
    succ_states: Vec<Vec<State>>,
    succ_fps: Vec<Vec<u64>>,
    cur_level: usize,
    stop_code: i32,
    more_level: bool,
    err: Option<i32>,
    /// `keepCallStack` and `predErrState` of the reported error.
    keep: bool,
    pred_err: Option<State>,
    /// The `CallStackTool` replay of `doNext` is running (1), and an error
    /// path was taken in it (2). DFIDModelChecker resets `done` after each
    /// level, so in the replay `setErrState` succeeds again and `printTrace`,
    /// called from the main thread, throws a `ClassCastException`
    /// (`IdThread.GetId`): nothing is printed and doNext rethrows, which
    /// makes the replay print the call stack (TLC_NESTED_EXPRESSION).
    replay: std::cell::Cell<u8>,
}

/// `MP.ECGeneralMsg(cause, e)` for an evaluation error.
fn general_msg(cause: &str, e: &EvalError) -> String {
    if e.is_stack_overflow() {
        // A StackOverflowError has no message: ECGeneralMsg prints its
        // stack trace (JVM frames, not reproduced).
        return mp::ec_general_msg(cause, e.exception_class(), None);
    }
    mp::ec_general_msg(cause, e.exception_class(), Some(&error_text(e)))
}

enum Stop {
    /// An error was found and reported (EC code).
    Err(i32),
}

fn complete(st: &[Option<Value>]) -> Option<Vec<Value>> {
    st.iter().cloned().collect()
}

impl<'m> Dfid<'m> {
    fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        crate::checker::state_fingerprint(&self.m.spec, &self.m.fp, s)
    }

    fn holds(
        &self,
        ir: &crate::ir::IrRef,
        env: &Env,
        s0: &[Value],
        s1: Option<&[Value]>,
    ) -> VResult<bool> {
        let ctx = Ctx::new(
            &self.m.spec,
            StateView::Full(s0),
            s1.map(StateView::Full).unwrap_or(StateView::None),
        );
        eval_bool(&ctx, ir, env)
    }

    fn update_runtime(&self) {
        runtime().generated.store(self.gen, Relaxed);
        runtime().distinct.store(self.fpset.size(), Relaxed);
    }

    /// `doInit`.
    fn do_init(&mut self) -> Result<(), Stop> {
        let spec = self.m.spec.clone();
        let mut raw: Vec<Vec<Option<Value>>> = vec![];
        {
            // tool.getInitStates(): a `new StateVec(0)`.
            let lim = crate::value::vv_limit(0);
            let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                crate::value::sv_check(raw.len(), lim)?;
                raw.push(st.to_vec());
                Ok(true)
            };
            crate::modules::set_current_state_fp(None);
            runtime().level.store(0, Relaxed);
            if let Err(e) = init_states(&spec, &self.m.init, &mut sink) {
                mp::print_error(ec::GENERAL, &[general_msg("computing initial states", &e)]);
                return Err(self.init_failed());
            }
        }
        self.gen = raw.len() as i64;
        for st in raw {
            let s = match complete(&st) {
                Some(s) => VArc::new(s),
                None => {
                    let text: String = spec
                        .vars
                        .iter()
                        .zip(st.iter())
                        .map(|(v, x)| {
                            format!(
                                "/\\ {} = {}\n",
                                v,
                                x.as_ref()
                                    .map(crate::pretty::ppr)
                                    .unwrap_or_else(|| "null".into())
                            )
                        })
                        .collect();
                    return Err(Stop::Err(mp::print_error(
                        ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL,
                        &[text],
                    )));
                }
            };
            let init_err = |me: &mut Self, e: &EvalError| -> Stop {
                if e.is_stack_overflow() {
                    // modelCheckImpl: new String[] { e.getMessage(), ..}
                    // with a null message, at which MP.replaceString stops
                    // (both placeholders stay).
                    mp::print_error(ec::TLC_INITIAL_STATE, &[]);
                    return me.init_failed();
                }
                mp::print_error(
                    ec::TLC_INITIAL_STATE,
                    &[error_text(e), state_to_string(&spec, &s)],
                );
                me.init_failed()
            };
            runtime().level.store(1, Relaxed);
            let mut in_model = true;
            for c in &self.m.constraints {
                let c = crate::checker::constraint_body(&spec, c);
                match self.holds(c, &Env::empty(), &s, None) {
                    Ok(true) => {}
                    Ok(false) => {
                        in_model = false;
                        break;
                    }
                    Err(e) => return Err(init_err(&mut *self, &e)),
                }
            }
            let mut status = NEW;
            if in_model {
                let fp = match self.fingerprint(&s) {
                    Ok(f) => f,
                    Err(e) => return Err(init_err(&mut *self, &e)),
                };
                status = self.fpset.set_status(fp, NEW);
                if status == NEW {
                    self.init_states.push(s.clone());
                    self.init_fps.push(fp);
                }
            }
            if status == NEW {
                for (name, inv, ienv) in &self.m.invariants {
                    match self.holds(inv, ienv, &s, None) {
                        Ok(true) => {}
                        Ok(false) => {
                            let text = crate::checker::shown_to_string(
                                &spec,
                                &crate::checker::eval_alias(&spec, &s, &s, 1),
                                None,
                            );
                            mp::print_error(
                                ec::TLC_INVARIANT_VIOLATED_INITIAL,
                                &[name.clone(), text],
                            );
                            if !crate::checker::features().cont {
                                return Err(Stop::Err(ec::TLC_INVARIANT_VIOLATED_INITIAL));
                            }
                        }
                        Err(e) => return Err(init_err(&mut *self, &e)),
                    }
                }
                for (name, p, penv) in &self.m.implied_inits {
                    match self.holds(p, penv, &s, None) {
                        Ok(true) => {}
                        Ok(false) => {
                            let text = crate::checker::shown_to_string(
                                &spec,
                                &crate::checker::eval_alias(&spec, &s, &s, 1),
                                None,
                            );
                            return Err(Stop::Err(mp::print_error(
                                ec::TLC_PROPERTY_VIOLATED_INITIAL,
                                &[name.clone(), text],
                            )));
                        }
                        Err(e) => return Err(init_err(&mut *self, &e)),
                    }
                }
            }
        }
        Ok(())
    }

    /// `modelCheckImpl`'s handler for exceptions while computing the initial
    /// states: re-run with the CallStackTool and print the (Java object)
    /// "nested expressions".
    fn init_failed(&mut self) -> Stop {
        self.gen = 0;
        // The replay's StateVec fails like the first one.
        let lim = crate::value::vv_limit(0);
        let mut n = 0usize;
        let mut sink = |_: &[Option<Value>]| -> VResult<bool> {
            crate::value::sv_check(n, lim)?;
            n += 1;
            Ok(true)
        };
        let failed = init_states(&self.m.spec, &self.m.init, &mut sink).is_err();
        if !failed {
            // doInit: numOfGenStates.set(states.size()) (the states the
            // replay then checks are known: no new error).
            self.gen = n as i64;
        }
        let code = if failed {
            mp::print_error(
                ec::TLC_NESTED_EXPRESSION,
                // DFIDModelChecker prints `this.tool.toString()` (not the
                // CallStackTool's): the FastTool's Object.toString().
                &[mp::java_object_string(
                    "tlc2.tool.impl.FastTool",
                    self as *const Self as usize,
                )],
            )
        } else {
            0
        };
        self.print_summary();
        Stop::Err(code)
    }

    fn print_summary(&self) {
        if mp::is_tool() {
            mp::print_message(
                ec::TLC_PROGRESS_STATS_DFID,
                &[self.gen.to_string(), self.fpset.size().to_string()],
            );
        }
        mp::print_message(
            ec::TLC_STATS_DFID,
            &[self.gen.to_string(), self.fpset.size().to_string()],
        );
    }

    fn report_success(&self) {
        let n = self.fpset.size();
        let g = self.gen;
        if n == 0 && g == 0 {
            mp::print_message(ec::TLC_SUCCESS, &["val = 0.0".into(), "val = 0.0".into()]);
            return;
        }
        let optimistic = n as f64 * ((g - n) as f64 / 2f64.powi(64));
        let actual = one_over_2sig(self.fpset.check_fps());
        mp::print_message(
            ec::TLC_SUCCESS,
            &[
                format!("val = {}", probability_to_string(optimistic, 2)),
                format!("val = {}", probability_to_string(actual, 2)),
            ],
        );
    }

    /// `DFIDWorker.printErrorTrace` (states printed with TLC_STATE_PRINT1).
    fn print_error_trace(&self, code: i32, params: &[String], s1: &State, s2: Option<&State>) {
        if self.replay.get() != 0 {
            self.replay.set(2);
            return;
        }
        let spec = &self.m.spec;
        mp::print_error(code, params);
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        let mut idx = 0;
        while idx < self.cur_level {
            idx += 1;
            mp::print_state(
                ec::TLC_STATE_PRINT1,
                &[
                    idx.to_string(),
                    state_to_string(spec, &self.state_stack[idx - 1]),
                ],
            );
        }
        idx += 1;
        mp::print_state(
            ec::TLC_STATE_PRINT1,
            &[idx.to_string(), state_to_string(spec, s1)],
        );
        if let Some(s2) = s2 {
            mp::print_state(
                ec::TLC_STATE_PRINT1,
                &[(idx + 1).to_string(), state_to_string(spec, s2)],
            );
        }
    }

    /// `DFIDWorker.printInvariantTrace`.
    fn print_invariant_trace(&self, code: i32, params: &[String], s2: &State) {
        if self.replay.get() != 0 {
            self.replay.set(2);
            return;
        }
        let spec = &self.m.spec;
        mp::print_error(code, params);
        mp::print_error(ec::TLC_BEHAVIOR_UP_TO_THIS_POINT, &[]);
        for idx in 0..=self.cur_level {
            let prev = if idx == 0 {
                None
            } else {
                Some(&self.state_stack[idx - 1][..])
            };
            crate::spec_te::record_state(idx + 1, &self.state_stack[idx]);
            mp::print_state(
                ec::TLC_STATE_PRINT2,
                &[
                    (idx + 1).to_string(),
                    String::new(),
                    trace_state_string(spec, &self.state_stack[idx], prev),
                ],
            );
        }
        let prev = &self.state_stack[self.cur_level];
        crate::spec_te::record_state(self.cur_level + 2, s2);
        mp::print_state(
            ec::TLC_STATE_PRINT2,
            &[
                (self.cur_level + 2).to_string(),
                String::new(),
                trace_state_string(spec, s2, Some(&prev[..])),
            ],
        );
    }

    fn print_trace(&self, code: i32, params: &[String], s1: &State, s2: Option<&State>) {
        if code == ec::TLC_INVARIANT_VIOLATED_BEHAVIOR {
            self.print_invariant_trace(code, params, s2.unwrap());
        } else {
            self.print_error_trace(code, params, s1, s2);
        }
    }

    /// `setErrState(curState, succState, keep, errorCode)`.
    fn set_err_k(&mut self, code: i32, keep: bool, cur: &State) -> bool {
        match self.replay.get() {
            0 => {}
            1 => return true,
            _ => return false,
        }
        if self.err.is_some() {
            return false;
        }
        self.err = Some(code);
        self.keep = keep;
        self.pred_err = Some(cur.clone());
        self.stop_code = 2;
        true
    }

    /// `DFIDModelChecker.doNext`'s `catch (Throwable e)` for a
    /// `StackOverflowError`: kept (no call-stack replay), reported with
    /// EC.SYSTEM_STACK_OVERFLOW and the trace to `succ`.
    #[cold]
    fn stack_overflow(&mut self, cur: &State, succ: Option<&State>) -> Result<bool, ()> {
        if self.set_err_k(ec::SYSTEM_STACK_OVERFLOW, false, cur) {
            self.print_error_trace(ec::SYSTEM_STACK_OVERFLOW, &[], cur, succ);
        }
        Err(())
    }

    /// `DFIDModelChecker.doNext`: returns allSuccNonLeaf (also after reporting
    /// an error: the worker finishes its current DFS); Err on exceptions.
    fn do_next(&mut self, cur: &State, cfp: u64, is_leaf: bool, slot: usize) -> Result<bool, ()> {
        let spec = self.m.spec.clone();
        let mut dead = true;
        let mut all_done = true;
        let mut all_non_leaf = true;
        let level = self.cur_level as i64 + 1;
        for (ai, a) in self.m.actions.iter().enumerate() {
            let mut succs: Vec<Vec<Option<Value>>> = vec![];
            runtime().level.store(level, Relaxed);
            let r = {
                // tool.getNextStates(action, curState): a `new StateVec(0)`.
                let lim = crate::value::vv_limit(0);
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    crate::value::sv_check(succs.len(), lim)?;
                    succs.push(st.to_vec());
                    Ok(true)
                };
                next_states(&spec, &a.ir, &a.env, cur, &mut sink)
            };
            if let Err(e) = r {
                if e.is_stack_overflow() {
                    return self.stack_overflow(cur, None);
                }
                if self.set_err_k(ec::GENERAL, true, cur) {
                    self.print_error_trace(
                        ec::GENERAL,
                        &[general_msg("computing the set of next states", &e)],
                        cur,
                        None,
                    );
                }
                return Err(());
            }
            self.gen += succs.len() as i64;
            dead = dead && succs.is_empty();
            for st in succs {
                let succ = match complete(&st) {
                    Some(s) => VArc::new(s),
                    None => {
                        if self.set_err_k(ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT, false, cur) {
                            let missing: Vec<String> = st
                                .iter()
                                .enumerate()
                                .filter(|(_, v)| v.is_none())
                                .map(|(i, _)| spec.vars[i].to_string())
                                .collect();
                            let plural = if missing.len() > 1 { "s are" } else { " is" };
                            let params = if self.m.actions.len() == 1 {
                                vec![plural.to_string(), missing.join(", ")]
                            } else {
                                vec![
                                    self.m.actions[ai]
                                        .name
                                        .clone()
                                        .unwrap_or_else(|| "UnnamedAction".into()),
                                    plural.to_string(),
                                    missing.join(", "),
                                ]
                            };
                            self.print_error_trace(
                                ec::TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT,
                                &params,
                                cur,
                                None,
                            );
                        }
                        return Ok(all_non_leaf);
                    }
                };
                let general = |me: &mut Self, e: EvalError| {
                    if e.is_stack_overflow() {
                        let _ = me.stack_overflow(cur, Some(&succ));
                        return;
                    }
                    if me.set_err_k(ec::GENERAL, true, cur) {
                        let msg = general_msg("computing the set of next states", &e);
                        me.print_error_trace(ec::GENERAL, &[msg], cur, Some(&succ));
                    }
                };
                runtime().level.store(level + 1, Relaxed);
                let mut in_model = true;
                for c in &self.m.constraints {
                    let c = crate::checker::constraint_body(&spec, c);
                    match self.holds(c, &Env::empty(), &succ, None) {
                        Ok(true) => {}
                        Ok(false) => {
                            in_model = false;
                            break;
                        }
                        Err(e) => {
                            general(self, e);
                            return Err(());
                        }
                    }
                }
                runtime().level.store(level, Relaxed);
                if in_model {
                    for c in &self.m.action_constraints {
                        let c = crate::checker::constraint_body(&spec, c);
                        match self.holds(c, &Env::empty(), cur, Some(&succ)) {
                            Ok(true) => {}
                            Ok(false) => {
                                in_model = false;
                                break;
                            }
                            Err(e) => {
                                general(self, e);
                                return Err(());
                            }
                        }
                    }
                }
                let mut status = NEW;
                if in_model {
                    let fp = match self.fingerprint(&succ) {
                        Ok(f) => f,
                        Err(e) => {
                            general(self, e);
                            return Err(());
                        }
                    };
                    status = self.fpset.set_status(fp, NEW);
                    all_done = all_done && FpIntSet::is_done(status);
                    all_non_leaf = all_non_leaf && !self.fpset.is_leaf(status);
                    if !self.fpset.is_completed(status) {
                        // states (a `new StateVec(1)`).addElement(succState)
                        let lim = crate::value::vv_limit(1);
                        if let Err(e) = crate::value::sv_check(self.succ_states[slot].len(), lim) {
                            general(self, e);
                            return Err(());
                        }
                        self.succ_states[slot].push(succ.clone());
                        self.succ_fps[slot].push(fp);
                    }
                }
                if status == NEW {
                    runtime().level.store(level + 1, Relaxed);
                    for (name, inv, ienv) in &self.m.invariants {
                        match self.holds(inv, ienv, &succ, None) {
                            Ok(true) => {}
                            Ok(false) => {
                                if crate::checker::features().cont {
                                    self.print_trace(
                                        ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                                        std::slice::from_ref(name),
                                        cur,
                                        Some(&succ),
                                    );
                                    break;
                                }
                                if self.set_err_k(ec::TLC_INVARIANT_VIOLATED_BEHAVIOR, false, cur) {
                                    self.print_trace(
                                        ec::TLC_INVARIANT_VIOLATED_BEHAVIOR,
                                        std::slice::from_ref(name),
                                        cur,
                                        Some(&succ),
                                    );
                                }
                                return Ok(all_non_leaf);
                            }
                            Err(e) if e.is_stack_overflow() => {
                                // Not caught by doNextCheckInvariants'
                                // `catch (Exception e)`.
                                return self.stack_overflow(cur, Some(&succ));
                            }
                            Err(_) => {
                                if self.set_err_k(ec::TLC_INVARIANT_EVALUATION_FAILED, true, cur) {
                                    self.print_trace(
                                        ec::TLC_INVARIANT_EVALUATION_FAILED,
                                        std::slice::from_ref(name),
                                        cur,
                                        Some(&succ),
                                    );
                                }
                                return Ok(all_non_leaf);
                            }
                        }
                    }
                    runtime().level.store(level, Relaxed);
                }
                runtime().level.store(level, Relaxed);
                for (name, act, aenv) in &self.m.implied_actions {
                    match self.holds(act, aenv, cur, Some(&succ)) {
                        Ok(true) => {}
                        Ok(false) => {
                            if crate::checker::features().cont {
                                self.print_trace(
                                    ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                                    std::slice::from_ref(name),
                                    cur,
                                    Some(&succ),
                                );
                                break;
                            }
                            if self.set_err_k(ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR, false, cur)
                            {
                                self.print_trace(
                                    ec::TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR,
                                    std::slice::from_ref(name),
                                    cur,
                                    Some(&succ),
                                );
                            }
                            return Ok(all_non_leaf);
                        }
                        Err(e) if e.is_stack_overflow() => {
                            return self.stack_overflow(cur, Some(&succ));
                        }
                        Err(_) => {
                            if self.set_err_k(ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED, true, cur)
                            {
                                self.print_trace(
                                    ec::TLC_ACTION_PROPERTY_EVALUATION_FAILED,
                                    std::slice::from_ref(name),
                                    cur,
                                    Some(&succ),
                                );
                            }
                            return Ok(all_non_leaf);
                        }
                    }
                }
            }
        }
        if dead && self.m.check_deadlock {
            if self.set_err_k(ec::TLC_DEADLOCK_REACHED, false, cur) {
                self.print_trace(ec::TLC_DEADLOCK_REACHED, &[], cur, None);
            }
            return Ok(all_non_leaf);
        }
        if all_done || (is_leaf && all_non_leaf) {
            self.fpset.set_status(cfp, DONE);
        }
        self.update_runtime();
        Ok(all_non_leaf)
    }

    fn get_init(
        &mut self,
        rng: &mut RandomGenerator,
        init_len: &mut usize,
        inits: &mut [(State, u64)],
    ) -> Option<usize> {
        while *init_len > 0 {
            let index = (rng.next_double() * *init_len as f64).floor() as usize;
            let st = self.fpset.get_status(inits[index].1);
            if !self.fpset.is_completed(st) {
                return Some(index);
            }
            *init_len -= 1;
            inits[index] = inits[*init_len].clone();
        }
        None
    }

    fn get_next(&mut self, rng: &mut RandomGenerator) -> Option<usize> {
        let slot = self.cur_level - 1;
        let mut len = self.succ_fps[slot].len();
        while len > 0 {
            let index = (rng.next_double() * len as f64).floor() as usize;
            let st = self.fpset.get_status(self.succ_fps[slot][index]);
            if !self.fpset.is_completed(st) && (self.cur_level as i32) < FpIntSet::get_level(st) {
                return Some(index);
            }
            // Vect.removeElement: shift the remaining elements.
            self.succ_states[slot].remove(index);
            self.succ_fps[slot].remove(index);
            len -= 1;
        }
        None
    }

    /// `DFIDWorker.run` up to `to_level`.
    fn run_worker(&mut self, to_level: usize, max: usize) {
        let mut rng = RandomGenerator::new(0);
        let t = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        rng.set_seed(t as i64);
        let s = rng.next_long();
        rng.set_seed(s);
        // Every slot starts out sharing one empty placeholder; slots are replaced, never mutated.
        let empty = VArc::new(vec![]);
        self.state_stack = vec![empty; max.max(1)];
        self.fp_stack = vec![0; max.max(1)];
        self.succ_states = vec![vec![]; max.max(1)];
        self.succ_fps = vec![vec![]; max.max(1)];
        self.cur_level = 0;
        self.stop_code = 0;
        self.more_level = false;
        let mut inits: Vec<(State, u64)> = self
            .init_states
            .iter()
            .cloned()
            .zip(self.init_fps.iter().cloned())
            .collect();
        let mut init_len = inits.len();
        while self.stop_code == 0 {
            let index = match self.get_init(&mut rng, &mut init_len, &mut inits) {
                Some(i) => i,
                None => {
                    self.stop_code = 1;
                    return;
                }
            };
            let (mut cur, mut cfp) = inits[index].clone();
            self.cur_level = 0;
            self.state_stack[0] = cur.clone();
            self.fp_stack[0] = cfp;
            self.succ_states[0].clear();
            self.succ_fps[0].clear();
            let mut is_leaf = to_level < 2;
            let no_leaf = match self.do_next(&cur, cfp, is_leaf, 0) {
                Ok(b) => b,
                Err(()) => return,
            };
            self.more_level = self.more_level || !no_leaf;
            self.cur_level = 1;
            while !is_leaf {
                match self.get_next(&mut rng) {
                    None => {
                        self.fpset.set_leveled(cfp);
                        if self.cur_level == 1 {
                            break;
                        }
                        self.cur_level -= 1;
                        cfp = self.fp_stack[self.cur_level - 1];
                    }
                    Some(index) => {
                        let slot = self.cur_level - 1;
                        cur = self.succ_states[slot][index].clone();
                        cfp = self.succ_fps[slot][index];
                        let cl = self.cur_level;
                        if cl >= self.state_stack.len() {
                            break;
                        }
                        self.state_stack[cl] = cur.clone();
                        self.fp_stack[cl] = cfp;
                        self.succ_states[cl].clear();
                        self.succ_fps[cl].clear();
                        is_leaf = cl >= to_level - 1;
                        let no_leaf = match self.do_next(&cur, cfp, is_leaf, cl) {
                            Ok(b) => b,
                            Err(()) => return,
                        };
                        self.more_level = self.more_level || !no_leaf;
                        self.cur_level += 1;
                    }
                }
            }
        }
    }
}

/// `DFIDModelChecker` constructor + `modelCheck`. Returns the EC code.
pub fn run(built: &Built, has_liveness: bool, opts: &Options) -> i32 {
    if opts.workers != 1 {
        return mp::print_error(
            ec::GENERAL,
            &["Depth-First Iterative Deepening mode does not support multiple workers (https://github.com/tlaplus/tlaplus/issues/548).  Please run TLC with a single worker.".into()],
        );
    }
    if has_liveness {
        return mp::print_error(
            ec::GENERAL,
            &["Depth-First Iterative Deepening mode does not support checking liveness properties (https://github.com/tlaplus/tlaplus/issues/548).  Please check liveness properties in Breadth-First-Search mode.".into()],
        );
    }
    let m = &built.model;
    let max = opts.sim.dfid_max.max(0) as usize;
    let mut d = Dfid {
        m,
        fpset: FpIntSet::new(),
        gen: 0,
        init_states: vec![],
        init_fps: vec![],
        state_stack: vec![],
        fp_stack: vec![],
        succ_states: vec![],
        succ_fps: vec![],
        cur_level: 0,
        stop_code: 0,
        more_level: false,
        err: None,
        keep: false,
        replay: std::cell::Cell::new(0),
        pred_err: None,
    };
    runtime().level.store(0, Relaxed);
    match crate::driver::check_assumptions_so(&m.spec) {
        Ok(Some(code)) => return code,
        Ok(None) => {}
        Err(e) => {
            // modelCheckImpl's catch (Throwable) around checkAssumptions and
            // doInit: no errState yet. Its CallStackTool replay of doInit
            // succeeds (the initial states are computed and stored), so the
            // result stays NO_ERROR.
            mp::print_error(ec::GENERAL, &[general_msg("computing initial states", &e)]);
            let code = match d.do_init() {
                Ok(()) => 0,
                Err(Stop::Err(code)) => return code,
            };
            d.print_summary();
            return code;
        }
    }
    if let Err(Stop::Err(code)) = d.do_init() {
        return code;
    }
    mp::print_message(
        ec::TLC_INIT_GENERATED4,
        &[d.gen.to_string(), d.init_states.len().to_string()],
    );
    d.update_runtime();
    if m.actions.is_empty() {
        d.report_success();
        d.print_summary();
        return 0;
    }
    // Each level runs in a new DFIDWorker thread (a fresh random generator,
    // see `reset_random` below); the main thread's generator (used by the
    // initial states) is used again by the call-stack replay.
    struct MainRand;
    impl Drop for MainRand {
        fn drop(&mut self) {
            crate::modules::unpark_main_rand();
        }
    }
    crate::modules::park_main_rand();
    let main_rand = MainRand;
    let mut result = ec::GENERAL;
    let mut terminated = false;
    let mut level = 2usize;
    while level <= max {
        if terminated {
            if d.err.is_none() {
                result = 0;
                d.report_success();
            } else if d.keep {
                // Re-run the failing step with the CallStackTool.
                let pred = d.pred_err.clone().unwrap();
                let pfp = d.fingerprint(&pred).unwrap_or(0);
                crate::eval::callstack::start();
                d.replay.set(1);
                let failed = crate::modules::with_main_rand(|| {
                    d.do_next(&pred, pfp, true, 0).is_err() || d.replay.get() == 2
                });
                d.replay.set(0);
                let stack = crate::eval::callstack::take(&m.spec);
                if failed {
                    mp::print_error(ec::TLC_NESTED_EXPRESSION, &[stack]);
                }
            }
            break;
        }
        mp::print_message(
            ec::TLC_PROGRESS_START_STATS_DFID,
            &[
                level.to_string(),
                d.gen.to_string(),
                d.fpset.size().to_string(),
            ],
        );
        d.fpset.inc_level();
        crate::modules::reset_random();
        crate::modules::set_current_state_fp(None);
        d.run_worker(level, max);
        result = if d.keep { 0 } else { d.err.unwrap_or(0) };
        if result != 0 {
            break;
        }
        terminated = d.stop_code == 2 || !d.more_level;
        level += 1;
    }
    drop(main_rand);
    d.print_summary();
    // AbstractChecker.modelCheck: fall back to the error code of setErrState.
    if result == 0 {
        result = d.err.unwrap_or(0);
    }
    result
}

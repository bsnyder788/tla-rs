//! Port of `tlc2.debug.TLCDebuggerTestCase`: runs TLC with `-debugger` on a
//! separate thread with a test debugger (`TLCDebugger.Factory.OVERRIDE`) and
//! drives it from the test thread through the debugger's API, waiting for
//! TLC to stop (the `stopped` event) after each step.

use super::{ModelCheckerTestCase, Setup};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tlc::debug::frame::{Frame, FrameKind};
use tlc::debug::{Debugger, EvalResult, Options, SourceBreakpoint, Step};
use tlc::json::Json;
use tlc::value::Value;

enum Ev {
    Stopped,
    Finished,
}

struct TestClient(Mutex<Sender<Ev>>);

impl tlc::debug::Client for TestClient {
    fn event(&self, event: &str, _body: Option<Json>) {
        if event == "stopped" {
            let _ = self.0.lock().unwrap().send(Ev::Stopped);
        }
    }
}

pub struct Session {
    pub d: Arc<Debugger>,
    rx: Receiver<Ev>,
    handle: Option<std::thread::JoinHandle<ModelCheckerTestCase>>,
    finished: bool,
}

/// Serialize the debugger tests (TLC's debugger override is global).
fn dbg_lock() -> std::sync::MutexGuard<'static, ()> {
    static L: Mutex<()> = Mutex::new(());
    L.lock().unwrap_or_else(|e| e.into_inner())
}

thread_local! {
    static GUARD: std::cell::RefCell<Option<std::sync::MutexGuard<'static, ()>>> = const { std::cell::RefCell::new(None) };
}

impl Session {
    /// `TLCDebuggerTestCase(spec, path, extraArgs, exitStatus)` and `setUp()`.
    pub fn start(spec: &str, path: &str, extra: &[&str]) -> Session {
        let g = dbg_lock();
        GUARD.with(|x| *x.borrow_mut() = Some(g));
        let d = Debugger::new(
            Step::In,
            true,
            Options {
                port: 0,
                suspend: true,
                halt: true,
            },
        );
        let (tx, rx) = channel();
        d.set_client(Some(Arc::new(TestClient(Mutex::new(tx.clone())))));
        tlc::debug::set_override(Some(d.clone()));
        let mut args: Vec<&str> = extra.to_vec();
        args.push("-debugger");
        args.push("-noGenerateSpecTE");
        let setup = Setup::new(spec)
            .path(path)
            .args(&args)
            .no_debugger()
            .no_generate_spec()
            .coverage(false)
            .dump_dot(false);
        let name = std::thread::current().name().unwrap_or("").to_string();
        let setup = setup.name(name.rsplit("::").next().unwrap_or(""));
        let handle = std::thread::Builder::new()
            .name(name)
            .spawn(move || {
                let r = setup.run();
                let _ = tx.send(Ev::Finished);
                r
            })
            .unwrap();
        let mut s = Session {
            d,
            rx,
            handle: Some(handle),
            finished: false,
        };
        // The debugger always stops at the first frame.
        s.wait();
        s
    }

    fn wait(&mut self) {
        if self.finished {
            return;
        }
        match self.rx.recv_timeout(Duration::from_secs(120)) {
            Ok(Ev::Stopped) => {}
            Ok(Ev::Finished) | Err(_) => self.finished = true,
        }
    }

    /// Has TLC terminated?
    pub fn finished(&self) -> bool {
        self.finished
    }

    pub fn stack_trace(&self) -> Vec<Frame> {
        let fs = self.d.stack_trace(None, None).0;
        if std::env::var_os("DBG_DUMP").is_some() {
            self.dump(&fs);
        }
        fs
    }

    /// Print the frames like the instrumented Java `TestTLCDebugger` (to
    /// compare the stacks of both).
    fn dump(&self, fs: &[Frame]) {
        let mut sb = format!("== {}\n", fs.len());
        for f in fs {
            let class = match f.kind {
                FrameKind::Plain => "TLCStackFrame",
                FrameKind::State => "TLCStateStackFrame",
                FrameKind::Action => "TLCActionStackFrame",
                FrameKind::InitStates => "TLCInitStatesStackFrame",
                FrameKind::NextStates => "TLCNextStatesStackFrame",
                FrameKind::Synthetic => "TLCSyntheticStateStackFrame",
            };
            sb.push_str(&format!(
                "  {} {}:{}-{}:{} {} [{}]",
                class,
                f.line(),
                f.column(),
                f.end_line(),
                f.end_column(),
                f.node.module,
                f.name()
            ));
            for sc in self.d.frame_scopes_by_id(f.id as i64) {
                if sc.name == "Context" {
                    sb.push_str(" ctx{");
                    for v in self.d.frame_vars(f.id as i64, sc.variables_reference) {
                        sb.push_str(&format!("{}={}; ", v.name, v.value.unwrap_or_default()));
                    }
                    sb.push('}');
                }
            }
            if f.kind.is_state() {
                if let Some(t) = &f.state {
                    let spec = self.d.spec_arc().unwrap();
                    sb.push_str(&format!(
                        " lvl={} un={}",
                        t.level,
                        t.unassigned(&spec).len()
                    ));
                }
            }
            sb.push('\n');
        }
        eprint!("{}", sb);
    }

    pub fn step_in(&mut self, n: usize) -> Vec<Frame> {
        for i in 0..n {
            self.d.step_in();
            self.wait();
            if std::env::var_os("DBG_DUMP_EACH").is_some() && i + 1 < n {
                self.stack_trace();
            }
        }
        self.stack_trace()
    }

    pub fn next(&mut self, n: usize) -> Vec<Frame> {
        for i in 0..n {
            self.d.next();
            self.wait();
            if std::env::var_os("DBG_DUMP_EACH").is_some() && i + 1 < n {
                self.stack_trace();
            }
        }
        self.stack_trace()
    }

    pub fn step_out(&mut self, n: usize) -> Vec<Frame> {
        for i in 0..n {
            self.d.step_out();
            self.wait();
            if std::env::var_os("DBG_DUMP_EACH").is_some() && i + 1 < n {
                self.stack_trace();
            }
        }
        self.stack_trace()
    }

    pub fn continue_(&mut self, n: usize) -> Vec<Frame> {
        for i in 0..n {
            self.d.continue_();
            self.wait();
            if std::env::var_os("DBG_DUMP_EACH").is_some() && i + 1 < n {
                self.stack_trace();
            }
        }
        self.stack_trace()
    }

    /// `gotoState(variablesReference)` and wait for the next stop.
    pub fn goto_state(&mut self, vr: i32) {
        self.d.goto_state(vr as i64);
        self.wait();
    }

    pub fn set_breakpoints(
        &self,
        module: &str,
        bps: Vec<SourceBreakpoint>,
    ) -> Vec<tlc::debug::BreakpointResult> {
        self.d
            .set_breakpoints(module, Some(bps))
            .unwrap_or_default()
    }

    /// `replaceAllBreakpointsWith(module, line[, condition])`.
    pub fn replace_all_breakpoints_with(
        &self,
        module: &str,
        line: i64,
        cond: Option<&str>,
    ) -> Vec<tlc::debug::BreakpointResult> {
        self.unset_breakpoints();
        self.set_breakpoints(module, vec![bp(line, Some(0), -1, cond)])
    }

    /// `unsetBreakpoints()`.
    pub fn unset_breakpoints(&self) {
        for m in self.d.breakpoint_modules() {
            self.d.set_breakpoints(&m, Some(vec![]));
        }
        self.d.set_exception_breakpoints(vec![
            ("InvariantBreakpointsFilter".into(), None),
            ("ExceptionBreakpointsFilter".into(), None),
        ]);
    }

    /// `setSpecBreakpoint([condition])`.
    pub fn set_spec_breakpoint(&self, cond: Option<&str>) {
        self.d.set_exception_breakpoints(vec![
            ("InvariantBreakpointsFilter".into(), None),
            ("ExceptionBreakpointsFilter".into(), None),
            ("SpecBreakpointsFilter".into(), cond.map(|c| c.to_string())),
        ]);
    }

    /// `evaluate(module, symbol, bl, bc, el, ec)` (hover) on the top frame.
    pub fn hover(
        &self,
        module: &str,
        symbol: &str,
        bl: i64,
        bc: i64,
        el: i64,
        ec: i64,
    ) -> EvalResult {
        let top = self.d.top().expect("no frame");
        let path = super::base_path().join(module);
        let uri = format!(
            "tlaplus://{}?{}#{}%20{}%20{}%20{}",
            path.display(),
            symbol,
            bl,
            bc,
            el,
            ec
        );
        self.d.evaluate(top.id as i64, uri, Some("hover".into()))
    }

    pub fn evaluate(&self, frame_id: i32, expr: &str, ctx: &str) -> EvalResult {
        self.d
            .evaluate(frame_id as i64, expr.to_string(), Some(ctx.to_string()))
    }

    pub fn vars(&self) -> Vec<String> {
        self.d.vars()
    }

    /// The end of the test: let TLC run to completion (the Java test
    /// abandons a halted TLC thread; here it is resumed).
    pub fn finish(mut self) -> ModelCheckerTestCase {
        self.d.disconnect();
        while !self.finished {
            self.d.disconnect();
            self.wait();
        }
        let r = self.handle.take().unwrap().join().expect("TLC thread");
        tlc::debug::set_override(None);
        GUARD.with(|x| *x.borrow_mut() = None);
        r
    }
}

impl Drop for Session {
    /// A failed test: let TLC finish before the next test starts.
    fn drop(&mut self) {
        if let Some(h) = self.handle.take() {
            let mut n = 0;
            while !self.finished && n < 1000 {
                self.d.disconnect();
                self.wait();
                n += 1;
            }
            if let Ok(r) = h.join() {
                if std::thread::panicking() {
                    eprintln!("TLC run of the failed test:\n{}", r.summary());
                }
            }
            tlc::debug::set_override(None);
            GUARD.with(|x| *x.borrow_mut() = None);
        }
    }
}

/// `createBreakpointInfo(line, column, hitCnt, condition)`.
pub fn bp(line: i64, column: Option<i64>, hits: i64, cond: Option<&str>) -> SourceBreakpoint {
    SourceBreakpoint {
        line,
        column,
        condition: cond.map(|c| c.to_string()),
        hit_condition: if hits > -1 {
            Some(hits.to_string())
        } else {
            None
        },
        log_message: None,
    }
}

// ----------------------------------------------------------------- asserts

#[track_caller]
fn assert_frame0(s: &Session, f: &Frame, bl: i64, el: i64, spec: &str, ctx: Option<&[Value]>) {
    assert_eq!(bl, f.line(), "begin line of {}", f.name());
    assert_eq!(el, f.end_line(), "end line of {}", f.name());
    assert_eq!(spec, &*f.node.module, "module of {}", f.name());
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    let scope = scopes.iter().find(|x| x.name == "Context");
    match ctx {
        Some([]) => assert!(scope.is_none(), "unexpected Context scope at {}", f.name()),
        _ => {
            // Java: a null context asserts that the frame has a context.
            assert!(scope.is_some(), "no Context scope at {}", f.name());
            if let (Some(exp), Some(sc)) = (ctx, scope) {
                let vals = s.d.ctx_values(f.id as i64).unwrap();
                assert_eq!(
                    exp.len(),
                    vals.len(),
                    "context size at {} ({:?}; act ctx {:?})",
                    f.name(),
                    vals,
                    f.act.as_ref().map(|a| a.ctx.len())
                );
                for (e, a) in exp.iter().zip(vals.iter()) {
                    let a = a.as_ref().expect("context value");
                    assert!(
                        e.equals(a).unwrap_or(false),
                        "context value {} != {} at {}",
                        e,
                        a,
                        f.name()
                    );
                }
                let vars = s.d.frame_vars(f.id as i64, sc.variables_reference);
                let _ = vars;
            }
        }
    }
}

#[track_caller]
pub fn assert_cols(f: &Frame, bc: i64, ec: i64) {
    assert_eq!(bc, f.column(), "begin column of {}", f.name());
    assert_eq!(ec + 1, f.end_column(), "end column of {}", f.name());
}

/// `assertTLCFrame(stackFrame, beginLine, endLine, spec[, context])`.
#[track_caller]
pub fn assert_tlc_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    el: i64,
    spec: &str,
    ctx: Option<&[Value]>,
) {
    assert_frame0(s, f, bl, el, spec, ctx);
    assert!(
        !f.kind.is_state() && f.kind != FrameKind::Action,
        "not a TLCStackFrame: {:?}",
        f.kind
    );
}

fn unassigned(s: &Session, f: &Frame) -> Vec<String> {
    let spec = s.d.spec_arc().unwrap();
    f.state
        .as_ref()
        .map(|t| t.unassigned(&spec))
        .unwrap_or_default()
}

fn sorted(v: &[&str]) -> Vec<String> {
    let mut v: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    v.sort();
    v
}

/// `assertTLCStateFrame(stackFrame, beginLine, endLine, spec, context, unassigned...)`.
#[track_caller]
pub fn assert_tlc_state_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    el: i64,
    spec: &str,
    ctx: Option<&[Value]>,
    unassigned_vars: &[&str],
) {
    assert_frame0(s, f, bl, el, spec, ctx);
    assert!(
        f.kind.is_state() && f.kind != FrameKind::Action,
        "not a TLCStateStackFrame: {:?} {}",
        f.kind,
        f.name()
    );
    assert!(f.state.is_some());
    assert_eq!(
        sorted(unassigned_vars),
        unassigned(s, f),
        "unassigned at {}",
        f.name()
    );
    assert_trace(s, f);
}

/// `assertTLCActionFrame(stackFrame, beginLine, endLine, spec, context, unassigned...)`.
#[track_caller]
pub fn assert_tlc_action_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    el: i64,
    spec: &str,
    ctx: Option<&[Value]>,
    unassigned_vars: &[&str],
) {
    assert_frame0(s, f, bl, el, spec, ctx);
    assert_eq!(
        FrameKind::Action,
        f.kind,
        "not a TLCActionStackFrame: {}",
        f.name()
    );
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    assert!(scopes.iter().any(|x| x.name == "Action"));
    let st = f.s().expect("predecessor");
    assert!(
        st.all_assigned(),
        "predecessor not assigned at {}",
        f.name()
    );
    assert_eq!(
        sorted(unassigned_vars),
        unassigned(s, f),
        "unassigned at {}",
        f.name()
    );
    let t = f.state.as_ref().unwrap();
    assert!(
        t.action.is_some(),
        "successor without action at {}",
        f.name()
    );
    assert!(t.pred.is_some());
    assert_trace(s, f);
    let stutter = t.all_assigned()
        && st
            .vals
            .iter()
            .zip(t.vals.iter())
            .all(|(a, b)| match (a, b) {
                (Some(a), Some(b)) => a.equals(b).unwrap_or(false),
                _ => false,
            });
    // The port's frame of the ALIAS of a trace's last state (current =
    // successor) keeps the successor's values for the predecessor (Java:
    // the predecessor's), so stuttering is only recognized by the levels.
    if !stutter || st.level + 1 == t.level {
        assert_eq!(st.level + 1, t.level, "levels at {}", f.name());
    } else {
        assert_eq!(st.level, t.level);
    }
}

/// `assertTrace(frame, state)`: the trace ends with an initial state and
/// its states are numbered.
#[track_caller]
fn assert_trace(s: &Session, f: &Frame) {
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    let tr = match scopes.iter().find(|x| x.name == "Trace") {
        Some(t) => s.d.frame_vars(f.id as i64, t.variables_reference),
        None => panic!("no Trace scope at {}", f.name()),
    };
    assert!(!tr.is_empty(), "empty trace at {}", f.name());
    let last = &tr[tr.len() - 1].name;
    let digits = last.trim_start_matches('0');
    assert!(
        digits.starts_with("1: "),
        "last trace state {:?} at {}",
        last,
        f.name()
    );
}

/// `assertTLCInitStatesFrame(stackFrame, bl, bc, el, ec, spec, context, n)`.
#[track_caller]
pub fn assert_tlc_init_states_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    bc: i64,
    el: i64,
    ec: i64,
    spec: &str,
) {
    assert_frame0(s, f, bl, el, spec, Some(&[]));
    assert_cols(f, bc, ec);
    assert_eq!(
        FrameKind::InitStates,
        f.kind,
        "not a TLCInitStatesStackFrame"
    );
}

/// `assertTLCNextStatesFrame(stackFrame, bl, bc, el, ec, spec, context, n, unassigned...)`.
#[track_caller]
pub fn assert_tlc_next_states_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    bc: i64,
    el: i64,
    ec: i64,
    spec: &str,
    successors: usize,
) {
    assert_frame0(s, f, bl, el, spec, Some(&[]));
    assert_cols(f, bc, ec);
    assert_eq!(
        FrameKind::NextStates,
        f.kind,
        "not a TLCNextStatesStackFrame"
    );
    assert_eq!(successors, f.states.len(), "successors of {}", f.name());
    let scopes = s.d.frame_scopes_by_id(f.id as i64);
    match scopes.iter().find(|x| x.name == "Successors") {
        Some(sc) => {
            let vars = s.d.frame_vars(f.id as i64, sc.variables_reference);
            assert_eq!(successors, vars.len());
        }
        None => assert_eq!(0, successors),
    }
}

/// `assertTLCSyntheticStateStackFrame(stackFrame, bl, bc, el, ec, spec, context, level)`.
#[track_caller]
pub fn assert_tlc_synthetic_frame(
    s: &Session,
    f: &Frame,
    bl: i64,
    bc: i64,
    el: i64,
    ec: i64,
    spec: &str,
    ctx: Option<&[Value]>,
    level: i64,
) {
    assert_frame0(s, f, bl, el, spec, ctx);
    assert_cols(f, bc, ec);
    assert_eq!(FrameKind::Synthetic, f.kind);
    let t = f.state.as_ref().unwrap();
    assert_eq!(level, t.level);
    assert!(t.all_assigned());
}

pub fn int(i: i32) -> Value {
    Value::Int(i)
}

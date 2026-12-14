//! Liveness checking (port of `tlc2.tool.liveness`): fairness and temporal
//! property processing, tableau construction, the behavior graph built during
//! BFS, SCC-based detection of fair cycles violating a property, and the
//! lasso-shaped counterexample.

pub mod astlive;
pub mod expr;
pub mod graph;
pub mod level;
pub mod solution;
pub mod specproc;
pub mod tableau;
mod worker;

use crate::checker::{error_text, Action};
use crate::compile::Spec;
use crate::ec;
use crate::eval::{eval_bool, Ctx, Env, StateView};
use crate::fp64::Fp64;
use crate::ir::IrRef;
use crate::mp;
use crate::value::{EvalError, VResult, Value};
use crate::varc::VArc;
use graph::{BGraph, GNode};
pub use solution::{OrderOfSolution, TemporalPred};
use std::sync::Arc;

pub type State = VArc<Vec<Value>>;

/// The parts of the model needed to evaluate and regenerate states.
#[derive(Clone)]
pub struct LiveTool {
    pub spec: Arc<Spec>,
    pub init: IrRef,
    pub actions: Vec<Action>,
    pub constraints: Vec<IrRef>,
    pub action_constraints: Vec<IrRef>,
    pub fp: Fp64,
}

/// `TLCGet("level")` (Java keeps the level in the state).
fn set_level(level: i64) {
    crate::eval::runtime()
        .level
        .store(level, std::sync::atomic::Ordering::Relaxed);
}

/// Run `f` with `TLCGet("level")` set to `level`, restoring it afterwards.
fn with_level<T>(level: i64, f: impl FnOnce() -> T) -> T {
    let saved = crate::eval::runtime()
        .level
        .swap(level, std::sync::atomic::Ordering::Relaxed);
    let r = f();
    set_level(saved);
    r
}

fn complete(st: &[Option<Value>]) -> Option<Vec<Value>> {
    st.iter().cloned().collect()
}

impl LiveTool {
    pub fn fingerprint(&self, s: &[Value]) -> VResult<u64> {
        crate::checker::state_fingerprint(&self.spec, &self.fp, s)
    }

    fn holds(&self, ir: &IrRef, s0: &[Value], s1: Option<&[Value]>) -> VResult<bool> {
        let ctx = Ctx::new(
            &self.spec,
            StateView::Full(s0),
            s1.map(StateView::Full).unwrap_or(StateView::None),
        );
        eval_bool(&ctx, ir, &Env::empty())
    }

    fn in_model(&self, s: &[Value]) -> VResult<bool> {
        for c in &self.constraints {
            if !self.holds(c, s, None)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn in_actions(&self, s0: &[Value], s1: &[Value]) -> VResult<bool> {
        for c in &self.action_constraints {
            if !self.holds(c, s0, Some(s1))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn next_states(&self, a: &Action, s: &[Value]) -> VResult<Vec<Vec<Value>>> {
        let mut out = vec![];
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            if let Some(x) = complete(st) {
                out.push(x);
            }
            Ok(true)
        };
        crate::enumerate::next_states(&self.spec, &a.ir, &a.env, s, &mut sink)?;
        Ok(out)
    }

    /// `Tool.getState(fp)`: the initial state with the given fingerprint.
    fn get_init_state(&self, fp: u64) -> VResult<Option<Vec<Value>>> {
        // TLCGet("level") is 0 in the initial predicate and 1 for an initial
        // state (e.g. when a VIEW is fingerprinted).
        with_level(0, || self.get_init_state0(fp))
    }

    fn get_init_state0(&self, fp: u64) -> VResult<Option<Vec<Value>>> {
        let mut cands = vec![];
        let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
            if let Some(s) = complete(st) {
                cands.push(s);
            }
            Ok(true)
        };
        crate::modules::reset_random();
        crate::modules::set_current_state_fp(None);
        crate::checker::recon_init_states(&self.spec, &self.init, &mut sink)?;
        set_level(1);
        for s in cands {
            if self.fingerprint(&s)? == fp {
                return Ok(Some(s));
            }
        }
        Ok(None)
    }

    /// `Tool.getState(fp, sinfo)`: a successor of `prev` with the given
    /// fingerprint, with its action info.
    /// `prev_level` is `TLCGet("level")` of `prev` (its successors have
    /// level `prev_level + 1`, which matters if a VIEW refers to it).
    fn get_succ_state(
        &self,
        fp: u64,
        prev: &[Value],
        prev_level: usize,
    ) -> VResult<Option<(Vec<Value>, String)>> {
        let prev_level = prev_level as i64;
        with_level(prev_level, || {
            crate::modules::set_current_state_fp(Some(self.fingerprint(prev)?));
            for (ai, a) in self.actions.iter().enumerate() {
                set_level(prev_level);
                let mut succs = vec![];
                let mut sink = |st: &[Option<Value>]| -> VResult<bool> {
                    if let Some(x) = complete(st) {
                        succs.push(x);
                    }
                    Ok(true)
                };
                crate::checker::recon_next_states(&self.spec, &self.actions, ai, prev, &mut sink)?;
                for s in succs {
                    set_level(prev_level + 1);
                    if self.fingerprint(&s)? == fp {
                        return Ok(Some((s, a.location(&self.spec))));
                    }
                }
            }
            Ok(None)
        })
    }

    /// Fingerprint of a state of the given level.
    fn fingerprint_at(&self, s: &[Value], level: usize) -> VResult<u64> {
        with_level(level as i64, || self.fingerprint(s))
    }
}

/// `TLCStateMut.equals` (SetOfStates compares the states, not their
/// fingerprints): with SYMMETRY or a VIEW, distinct states share a
/// fingerprint and are all kept. A failing comparison (incompatible values)
/// counts as different.
#[cold]
#[inline(never)]
fn same_state(a: &State, b: &State) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| matches!(x.equals(y), Ok(true)))
}

/// Port of `tlc2.util.SetOfStates` (open addressing, Java iteration order).
pub struct SetOfStates {
    slots: Vec<Option<(u64, State)>>,
    count: usize,
    thresh: usize,
}

impl SetOfStates {
    pub fn new(size: usize) -> Self {
        SetOfStates {
            slots: vec![None; size],
            count: 0,
            thresh: size / 2,
        }
    }
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        let len = ((2 * old.len() as u64 + 1).min(i32::MAX as u64)) as usize;
        self.slots = vec![None; len];
        self.count = 0;
        self.thresh = len / 2;
        for (fp, s) in old.into_iter().flatten() {
            self.put0(fp, s);
        }
    }
    pub fn put(&mut self, fp: u64, s: State) -> bool {
        if self.count >= self.thresh {
            self.grow();
        }
        self.put0(fp, s)
    }
    fn put0(&mut self, fp: u64, s: State) -> bool {
        let len = self.slots.len();
        let mut loc = (((fp as i32) & 0x7FFFFFFF) as usize) % len;
        loop {
            match &self.slots[loc] {
                None => {
                    self.slots[loc] = Some((fp, s));
                    self.count += 1;
                    return false;
                }
                Some((f, e)) if *f == fp && (crate::checker::plain_fp() || same_state(e, &s)) => {
                    return true
                }
                _ => loc = (loc + 1) % len,
            }
        }
    }
    pub fn items(&self) -> Vec<(u64, State)> {
        self.slots.iter().flatten().cloned().collect()
    }
    pub fn into_items(self) -> Vec<(u64, State)> {
        let mut out = Vec::with_capacity(self.count);
        for s in self.slots.into_iter().flatten() {
            out.push(s);
        }
        out
    }
}

pub struct LiveCheck {
    pub tool: LiveTool,
    pub oss: Arc<Vec<OrderOfSolution>>,
    graphs: Vec<BGraph>,
    /// Implied temporals (properties), for violation attribution.
    pub checks: Vec<TemporalPred>,
    /// Fairness is part of the behavior spec.
    pub has_fairness: bool,
    /// SPECIFICATION name and its location (for the stuttering warning).
    pub spec_name: String,
    pub spec_loc: String,
    /// Java's `printedLivenessErrorStack`: an early (finite) counterexample
    /// was printed while building the graph.
    pub early_error: bool,
    /// `-lncheck off`: skip the final check.
    pub check_off: bool,
    /// `TLCGlobals.doLiveness()`: check liveness periodically during model
    /// checking (not with `-lncheck final`/`seqfinal`/`off`).
    pub periodic: bool,
    /// `AddAndCheckLiveCheck` (see [`TESTING`]): check after every added state.
    pub testing: bool,
    /// `LiveWorker.errFoundByThread`: a violation has been found (and
    /// printed); later checks report it again without searching.
    err_found: bool,
    /// The info of a regenerated initial state if not `checker::init_label`
    /// (the simulator's states are `TLCStateMutExt`s that know their
    /// initial predicate, see [`LiveCheck::new_like`]).
    init_label: Option<String>,
}

/// `AbstractChecker.LIVENESS_TESTING_IMPLEMENTATION` (the Java system property
/// `tlc2.tool.liveness.ILiveCheck.testing`, set by unit tests): use
/// `AddAndCheckLiveCheck`, which runs a liveness check on the partial
/// behavior graph after every state added to it.
pub static TESTING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `TLCGlobals.livenessThreshold` (default 0.1): the relative growth of a
/// behavior graph since the last check that triggers a periodic check.
/// Stored as `f64` bits; see [`set_liveness_threshold`].
static LIVENESS_THRESHOLD: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0x3FB999999999999A); // 0.1

/// The default `TLCGlobals.livenessThreshold`.
pub const DEFAULT_LIVENESS_THRESHOLD: f64 = 0.1;

/// Set `TLCGlobals.livenessThreshold` (Java's ModelCheckerTestCase raises it
/// to prevent liveness checking of an incomplete graph).
pub fn set_liveness_threshold(t: f64) {
    LIVENESS_THRESHOLD.store(t.to_bits(), std::sync::atomic::Ordering::Relaxed);
}

pub fn liveness_threshold() -> f64 {
    f64::from_bits(LIVENESS_THRESHOLD.load(std::sync::atomic::Ordering::Relaxed))
}

/// Outcome of the final liveness check.
pub enum LiveResult {
    Ok,
    Violated,
}

impl LiveCheck {
    pub fn new(tool: LiveTool, oss: Vec<OrderOfSolution>, checks: Vec<TemporalPred>) -> Self {
        let graphs = oss
            .iter()
            .map(|o| BGraph::new(o.tableau.is_some(), o.check_action.len()))
            .collect();
        LiveCheck {
            tool,
            oss: Arc::new(oss),
            graphs,
            checks,
            has_fairness: false,
            spec_name: String::new(),
            spec_loc: String::new(),
            early_error: false,
            check_off: false,
            periodic: true,
            testing: false,
            err_found: false,
            init_label: None,
        }
    }

    pub fn num_checkers(&self) -> usize {
        self.oss.len()
    }

    /// A LiveCheck of the same properties with empty behavior graphs (the
    /// simulator's per-worker `new LiveCheck(tool.noDebug(), ...)` with
    /// `Simulator.EXPERIMENTAL_LIVENESS_SIMULATION`).
    pub fn new_like(&self) -> LiveCheck {
        let mut lc = LiveCheck::new(self.tool.clone(), vec![], self.checks.clone());
        lc.oss = self.oss.clone();
        lc.reset();
        lc.has_fairness = self.has_fairness;
        lc.spec_name = self.spec_name.clone();
        lc.spec_loc = self.spec_loc.clone();
        // Simulation: TLCStateMutExt (TLCStateInfo.toInfo of an initial state).
        lc.init_label = crate::checker::features().init_label.clone();
        lc
    }

    /// `LiveCheck.reset`: empty behavior graphs.
    fn reset(&mut self) {
        self.graphs = self
            .oss
            .iter()
            .map(|o| BGraph::new(o.tableau.is_some(), o.check_action.len()))
            .collect();
    }

    /// `LiveCheck.checkTrace` (the simulator with
    /// `Simulator.EXPERIMENTAL_LIVENESS_SIMULATION`): the behavior graph of
    /// one behavior (`trace`: fingerprint and state, initial state first),
    /// each state with its successor in the trace and itself (stuttering),
    /// the last state without successors; then `check0(tool, true)`. A
    /// violation has been printed when this returns `Violated` (Java throws
    /// a `LiveException` before resetting the graphs); otherwise the graphs
    /// are reset for the next behavior.
    pub fn check_trace(&mut self, trace: &[(u64, State)]) -> VResult<LiveResult> {
        let Some((fp0, s0)) = trace.first() else {
            return Ok(LiveResult::Ok);
        };
        self.add_init_state(s0, *fp0)?;
        for w in trace.windows(2) {
            let mut succs = SetOfStates::new(trace.len() * 2);
            succs.put(w[0].0, w[0].1.clone());
            succs.put(w[1].0, w[1].1.clone());
            self.add_next_state(&w[0].1, w[0].0, &succs.into_items())?;
        }
        let (fpn, sn) = trace.last().expect("non-empty trace");
        self.add_next_state(sn, *fpn, &[])?;
        if let LiveResult::Violated = self.check0(true)? {
            return Ok(LiveResult::Violated);
        }
        self.reset();
        Ok(LiveResult::Ok)
    }

    /// `LiveCheck.addInitState`.
    pub fn add_init_state(&mut self, s: &State, fp: u64) -> VResult<()> {
        let spec = self.tool.spec.clone();
        for (i, oos) in self.oss.iter().enumerate() {
            let g = &mut self.graphs[i];
            match &oos.tableau {
                None => g.add_init_node(fp, -1),
                Some(tb) => {
                    for t in 0..tb.init_cnt {
                        if tb.nodes[t].is_consistent(&spec, s)? {
                            g.add_init_node(fp, t as i32);
                            g.record_node(fp, t as i32);
                        }
                    }
                }
            }
        }
        if self.testing {
            // AddAndCheckLiveCheck.addInitState (the result is ignored).
            self.check0(false)?;
        }
        Ok(())
    }
}

/// Pre-evaluated action/state/tableau predicates for one `OrderOfSolution`,
/// computed lock-free across workers before inserting into the shared `BGraph`.
pub struct PreparedOos {
    acts: Vec<bool>,
    cs: Vec<bool>,
    consistency: Vec<bool>,
}

/// Evaluate all read-only liveness predicates (`check_action`, `check_state`,
/// and tableau `is_consistent`) for `(s0, succs)` without holding the `LiveCheck` lock.
pub fn prepare_next_state(
    spec: &Arc<Spec>,
    oss: &[OrderOfSolution],
    s0: &State,
    succs: &[(u64, State)],
) -> VResult<Vec<PreparedOos>> {
    let mut out = Vec::with_capacity(oss.len());
    let n = succs.len();
    for oos in oss {
        let alen = oos.check_action.len();
        let mut acts = Vec::with_capacity(n * alen);
        if alen > 0 {
            for (_, s1) in succs {
                oos.check_action_into(spec, s0, s1, &mut acts)?;
            }
        }
        let cs = oos.check_state(spec, s0)?;
        let consistency = if let Some(tb) = &oos.tableau {
            let tb_len = tb.nodes.len();
            let mut c = vec![false; tb_len * n];
            for t in 0..tb_len {
                for (sidx, (_, s1)) in succs.iter().enumerate() {
                    if tb.nodes[t].is_consistent(spec, s1)? {
                        c[t * n + sidx] = true;
                    }
                }
            }
            c
        } else {
            Vec::new()
        };
        out.push(PreparedOos {
            acts,
            cs,
            consistency,
        });
    }
    Ok(out)
}

impl LiveCheck {
    /// Insert pre-evaluated `(s0, fp0, succs)` into the behavior graphs.
    /// Returns true if an error trace has been printed.
    pub fn insert_prepared_next_state(
        &mut self,
        s0: &State,
        fp0: u64,
        succs: &[(u64, State)],
        prepared: &[PreparedOos],
    ) -> VResult<bool> {
        for (i, p) in prepared.iter().enumerate() {
            let printed = if self.oss[i].tableau.is_none() {
                self.add_next_plain(i, fp0, succs, &p.acts, &p.cs);
                false
            } else {
                self.add_next_tableau(i, s0, fp0, succs, &p.acts, &p.cs, &p.consistency)?
            };
            if printed {
                return Ok(true);
            }
        }
        if self.testing {
            // AddAndCheckLiveCheck.addNextState (the result is ignored).
            self.check0(false)?;
        }
        Ok(false)
    }

    /// `LiveCheck.addNextState`: `succs` includes the stuttering step.
    /// Returns true if an error trace has been printed.
    pub fn add_next_state(
        &mut self,
        s0: &State,
        fp0: u64,
        succs: &[(u64, State)],
    ) -> VResult<bool> {
        let prepared = prepare_next_state(&self.tool.spec, &self.oss, s0, succs)?;
        self.insert_prepared_next_state(s0, fp0, succs, &prepared)
    }

    fn add_next_plain(
        &mut self,
        i: usize,
        fp0: u64,
        succs: &[(u64, State)],
        acts: &[bool],
        cs: &[bool],
    ) {
        let g = &mut self.graphs[i];
        let alen = g.alen;
        // A new node gets every transition, unless (SYMMETRY/VIEW) `succs`
        // holds several states with one fingerprint: Java then skips the
        // repeated transitions to a successor that is already written.
        if !g.is_written(fp0, -1) && crate::checker::plain_fp() {
            let mut node0 = GNode::with_capacity(alen, succs.len());
            node0.set_check_state(cs);
            for (sidx, (fp1, _)) in succs.iter().enumerate() {
                let slice = &acts[sidx * alen..(sidx + 1) * alen];
                node0.add_transition(*fp1, -1, Some(slice));
            }
            g.add_node(fp0, -1, node0);
            return;
        }
        let mut node0 = g.get_node(fp0, -1);
        let s = node0.succ_size();
        node0.set_check_state(cs);
        for (sidx, (fp1, _)) in succs.iter().enumerate() {
            if !g.is_written(*fp1, -1) || !node0.trans_exists(*fp1, -1) {
                let slice = &acts[sidx * alen..(sidx + 1) * alen];
                node0.add_transition(*fp1, -1, Some(slice));
            }
        }
        if (s == 0 && node0.succ_size() == 0) || s < node0.succ_size() {
            g.add_node(fp0, -1, node0);
        }
    }

    fn add_next_tableau(
        &mut self,
        i: usize,
        _s0: &State,
        fp0: u64,
        succs: &[(u64, State)],
        acts: &[bool],
        cs: &[bool],
        consistency: &[bool],
    ) -> VResult<bool> {
        let n = succs.len();
        let alen = self.graphs[i].alen;
        // `s == 0` (no transitions before) stands for `!transExists` unless
        // (SYMMETRY/VIEW) `succs` holds several states with one fingerprint.
        let plain = crate::checker::plain_fp();
        let tidxs = self.graphs[i].set_done(fp0);
        let mut error_node: Option<(u64, i32)> = None;
        for tidx0 in tidxs {
            let mut node0 = self.graphs[i].get_node(fp0, tidx0);
            let s = node0.succ_size();
            node0.set_check_state(cs);
            let nexts = self.oss[i].tableau.as_ref().unwrap().nodes[tidx0 as usize]
                .nexts
                .clone();
            for (sidx, (fp1, s1)) in succs.iter().enumerate() {
                let is_done = self.graphs[i].is_done(*fp1);
                let act_slice = &acts[sidx * alen..(sidx + 1) * alen];
                for &t1 in &nexts {
                    let t1 = t1 as i32;
                    let recorded = self.graphs[i].is_recorded(*fp1, t1);
                    if consistency[t1 as usize * n + sidx]
                        && (!recorded || (s == 0 && plain) || !node0.trans_exists(*fp1, t1))
                    {
                        node0.add_transition(*fp1, t1, Some(act_slice));
                        if !recorded {
                            self.graphs[i].record_node(*fp1, t1);
                            if is_done {
                                self.add_next_done(i, s1, *fp1, t1, &mut error_node)?;
                            }
                        }
                    }
                }
            }
            if (s == 0 && node0.succ_size() == 0) || s < node0.succ_size() {
                self.graphs[i].add_node(fp0, tidx0, node0);
            }
        }
        if let Some((efp, et)) = error_node {
            let prefix = self.graphs[i].get_path(efp, et).ok_or_else(|| {
                EvalError::new(format!(
                    "Couldn't re-create liveness trace (path) starting at: {} and tidx: {}",
                    efp, et
                ))
            })?;
            self.print_finite_trace(&prefix)?;
            self.early_error = true;
            return Ok(true);
        }
        Ok(false)
    }

    /// `TableauLiveChecker.addNextState(tool, s, fp, tnode, oos, dgraph)`:
    /// a new <<state, tableau>> node for a state that is already done.
    fn add_next_done(
        &mut self,
        i: usize,
        s: &State,
        fp: u64,
        tidx: i32,
        error_node: &mut Option<(u64, i32)>,
    ) -> VResult<()> {
        let spec = self.tool.spec.clone();
        let check_state = self.oss[i].check_state(&spec, s)?;
        let mut node = self.graphs[i].get_node(fp, tidx);
        let num_succ = node.succ_size();
        node.set_check_state(&check_state);
        let tnexts = self.oss[i].tableau.as_ref().unwrap().nodes[tidx as usize]
            .nexts
            .clone();
        let stut_acts = if !tnexts.is_empty() {
            Some(self.oss[i].check_action(&spec, s, s)?)
        } else {
            None
        };
        for &t1 in &tnexts {
            let t1i = t1 as i32;
            let recorded = self.graphs[i].is_recorded(fp, t1i);
            let tb = self.oss[i].tableau.as_ref().unwrap();
            if tb.nodes[t1].is_consistent(&spec, s)? {
                if tb.is_accepting(t1) && error_node.is_none() && self.oss[i].has_empty_pem() {
                    *error_node = Some((fp, tidx));
                    return Ok(());
                }
                if !recorded || !node.trans_exists(fp, t1i) {
                    node.add_transition(fp, t1i, stut_acts.as_deref());
                    if !recorded {
                        self.graphs[i].record_node(fp, t1i);
                        self.add_next_done(i, s, fp, t1i, error_node)?;
                    }
                }
            }
        }
        let actions = self.tool.actions.clone();
        for a in &actions {
            for s1 in self.tool.next_states(a, s)? {
                if self.tool.in_model(&s1)? && self.tool.in_actions(s, &s1)? {
                    let fp1 = self.tool.fingerprint(&s1)?;
                    let s1 = VArc::new(s1);
                    let acts = self.oss[i].check_action(&spec, s, &s1)?;
                    let is_done = self.graphs[i].is_done(fp1);
                    for &t1 in &tnexts {
                        let t1i = t1 as i32;
                        let recorded = self.graphs[i].is_recorded(fp1, t1i);
                        let cons = self.oss[i].tableau.as_ref().unwrap().nodes[t1]
                            .is_consistent(&spec, &s1)?;
                        if cons && (!recorded || !node.trans_exists(fp1, t1i)) {
                            node.add_transition(fp1, t1i, Some(&acts));
                            if !recorded {
                                self.graphs[i].record_node(fp1, t1i);
                                if is_done {
                                    self.add_next_done(i, &s1, fp1, t1i, error_node)?;
                                }
                            }
                        }
                    }
                }
            }
        }
        if num_succ < node.succ_size() {
            self.graphs[i].add_node(fp, tidx, node);
        }
        Ok(())
    }

    /// `LiveCheck.beginChkpt`: write the behavior graphs (`nodes_<i>`,
    /// `ptrs_<i>`, `dgraph_<i>.chkpt.tmp`).
    pub fn begin_chkpt(&self, dir: &std::path::Path) -> std::io::Result<()> {
        for (i, g) in self.graphs.iter().enumerate() {
            let slen = self.oss[i].check_state.len();
            let alen = self.oss[i].check_action.len();
            let nodes = g.written_nodes().into_iter().map(|(fp, tidx, ai)| {
                let n = &g.arena[ai];
                let mut checks = vec![false; slen + alen * n.succ.len()];
                for (j, c) in checks.iter_mut().enumerate().take(slen) {
                    *c = n.get_check_state(j);
                }
                for k in 0..n.succ.len() {
                    for j in 0..alen {
                        checks[slen + alen * k + j] = n.check_action(k, j);
                    }
                }
                crate::checkpoint::DiskNode {
                    fp,
                    tidx,
                    succ: n.succ.clone(),
                    checks,
                }
            });
            crate::checkpoint::graph_begin_chkpt(dir, i, nodes)?;
        }
        Ok(())
    }

    /// `LiveCheck.commitChkpt`.
    pub fn commit_chkpt(&self, dir: &std::path::Path) -> std::io::Result<()> {
        for i in 0..self.graphs.len() {
            crate::checkpoint::graph_commit_chkpt(dir, i)?;
        }
        Ok(())
    }

    /// `LiveCheck.recover`: read the behavior graphs of a checkpoint (after
    /// the initial states were added again).
    pub fn recover(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        for i in 0..self.graphs.len() {
            mp::print_message(ec::TLC_AAAAAAA, &[]);
            let slen = self.oss[i].check_state.len();
            let alen = self.oss[i].check_action.len();
            let nodes = crate::checkpoint::graph_recover(dir, i)?
                .into_iter()
                .map(|d| {
                    let bit = |k: usize| d.checks.get(k).copied().unwrap_or(false);
                    let mut n = GNode::new(alen);
                    n.check_state = (0..slen).map(bit).collect();
                    for k in 0..d.succ.len() {
                        n.acts.extend((0..alen).map(|j| bit(slen + alen * k + j)));
                    }
                    n.succ = d.succ;
                    (d.fp, d.tidx, n)
                })
                .collect();
            self.graphs[i].recover_nodes(nodes);
        }
        Ok(())
    }

    /// `LiveCheck.doLiveCheck`: has a behavior graph grown by more than
    /// [`liveness_threshold`] since the last check?
    pub fn do_live_check(&self) -> bool {
        let threshold = liveness_threshold();
        self.graphs.iter().any(|g| {
            let delta = (g.size() as f64 - g.size_at_check as f64) / g.size_at_check as f64;
            delta > threshold
        })
    }

    /// `LiveCheck.check(tool, false)`: the periodic check on the current
    /// (partial) behavior graphs.
    pub fn periodic_check(&mut self) -> VResult<LiveResult> {
        if !self.periodic || !self.do_live_check() {
            return Ok(LiveResult::Ok);
        }
        self.check0(false)
    }

    /// `LiveCheck.finalCheck` / `check0(tool, true)`.
    pub fn final_check(&mut self) -> VResult<LiveResult> {
        if self.check_off {
            return Ok(LiveResult::Ok);
        }
        self.check0(true)
    }

    fn check0(&mut self, final_check: bool) -> VResult<LiveResult> {
        let start = std::time::Instant::now();
        let sum: usize = self.graphs.iter().map(|g| g.size()).sum();
        let n = self.oss.len();
        mp::print_message(
            ec::TLC_CHECKING_TEMPORAL_PROPS,
            &[
                if final_check { "complete" } else { "current" }.into(),
                sum.to_string(),
                if n == 1 {
                    String::new()
                } else {
                    format!("{} branches of ", n)
                },
            ],
        );
        let mut graphs = std::mem::take(&mut self.graphs);
        let mut found = self.err_found;
        let mut res: VResult<()> = Ok(());
        'outer: for (i, g) in graphs.iter_mut().enumerate() {
            if found {
                break;
            }
            let oos = &self.oss[i];
            for pem in &oos.pems {
                let mut w = worker::Worker {
                    lc: self,
                    oos,
                    pem,
                    dg: g,
                };
                match w.check_sccs() {
                    Ok(true) => {
                        found = true;
                        break 'outer;
                    }
                    Ok(false) => {}
                    Err(e) => {
                        res = Err(e);
                        break 'outer;
                    }
                }
            }
            // LiveWorker: record the size at the time of the check (see
            // `do_live_check`).
            g.size_at_check = g.size();
        }
        self.graphs = graphs;
        self.err_found = found;
        res?;
        let elapsed = start.elapsed().as_millis() as i64;
        mp::print_message(
            ec::TLC_CHECKING_TEMPORAL_PROPS_END,
            &[crate::driver::format_duration(elapsed)],
        );
        Ok(if found {
            LiveResult::Violated
        } else {
            LiveResult::Ok
        })
    }

    // ---------------------------------------------------------- traces

    /// Reconstruct states along `fps` (initial state first, consecutive
    /// duplicates already removed).
    fn states_for(&self, fps: &[u64]) -> VResult<Vec<(State, String)>> {
        let mut out: Vec<(State, String)> = vec![];
        let first = self
            .tool
            .get_init_state(fps[0])?
            .ok_or_else(|| EvalError::code(ec::TLC_FAILED_TO_RECOVER_INIT, vec![]))?;
        let label = match &self.init_label {
            Some(l) => l.clone(),
            None => crate::checker::init_label(),
        };
        out.push((VArc::new(first), label));
        for &fp in &fps[1..] {
            let prev = out.last().unwrap().0.clone();
            let (s, info) = self
                .tool
                .get_succ_state(fp, &prev, out.len())?
                .ok_or_else(|| EvalError::code(ec::TLC_FAILED_TO_RECOVER_NEXT, vec![]))?;
            out.push((VArc::new(s), info));
        }
        Ok(out)
    }

    /// Prefix (reverse order from `getPath`) to forward list of distinct fps.
    fn prefix_fps(prefix: &[u64]) -> Vec<u64> {
        let mut fps = vec![];
        for &fp in prefix.iter().rev() {
            if fps.last() != Some(&fp) {
                fps.push(fp);
            }
        }
        fps
    }

    /// `Liveness.findViolatedProperties`.
    pub(crate) fn violated_properties(&self, states: &[State], cycle_pos: usize) -> Vec<String> {
        let mut out: Vec<String> = vec![];
        for c in &self.checks {
            let r = solution::property_expr(&self.tool.spec, c)
                .and_then(|p| expr::eval_on_lasso(&self.tool.spec, &p, states, cycle_pos, 0));
            match r {
                Ok(true) => {}
                Ok(false) => {
                    if !out.contains(&c.name) {
                        out.push(c.name.clone());
                    }
                }
                Err(e) => match e.code {
                    Some(code) => {
                        mp::print_error(code, &e.params);
                    }
                    None => {
                        mp::print_error(ec::GENERAL, std::slice::from_ref(&e.msg));
                    }
                },
            }
        }
        out
    }

    /// Print trace states; the ALIAS of state `i` is evaluated on the step to
    /// state `i+1`, and on the step to `last_succ` for the final state.
    fn print_states(&self, states: &[(State, String)], last_succ: &State) {
        let spec = &self.tool.spec;
        let mut prev: Option<crate::checker::Shown> = None;
        for (i, (s, info)) in states.iter().enumerate() {
            let succ = if i + 1 < states.len() {
                &states[i + 1].0
            } else {
                last_succ
            };
            let prefix: Vec<State> = states[..=i].iter().map(|x| x.0.clone()).collect();
            let shown = crate::checker::eval_alias_trace(spec, s, succ, i + 1, &prefix);
            crate::checker::print_shown(spec, i + 1, info, &shown, prev.as_ref());
            prev = Some(shown);
        }
    }

    /// `TableauLiveChecker.printErrorTrace`: a finite counterexample.
    fn print_finite_trace(&self, prefix: &[u64]) -> VResult<()> {
        let fps = Self::prefix_fps(prefix);
        let states = self.states_for(&fps)?;
        let ss: Vec<State> = states.iter().map(|x| x.0.clone()).collect();
        let violated = self.violated_properties(&ss, ss.len() - 1);
        mp::print_error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &violated);
        mp::print_error(ec::TLC_COUNTER_EXAMPLE, &[]);
        let last = states.last().unwrap().0.clone();
        self.print_states(&states, &last);
        // LiveCheck: checkPostConditionWithCounterExample(new CounterExample(states))
        // with the states after evalAlias.
        if crate::checker::has_post_conditions() {
            let spec = &self.tool.spec;
            let steps = crate::checker::ce_steps(spec, &self.tool.actions, &states, None);
            let _ = crate::checker::check_post_conditions_ce(
                spec,
                crate::ce::build(&steps, None, true),
            );
        } else {
            crate::ce::intern_unbuilt();
        }
        Ok(())
    }

    /// Final part of `LiveWorker.printTrace`.
    fn print_lasso(
        &self,
        prefix: &[u64],
        mut postfix: Vec<u64>,
        oos: &OrderOfSolution,
    ) -> VResult<()> {
        let fps = Self::prefix_fps(prefix);
        let mut states = self.states_for(&fps)?;
        let cycle_pos = states.len() - 1;
        let cycle_state = states[cycle_pos].0.clone();
        let cycle_fp = *fps.last().unwrap();
        if !postfix.is_empty() {
            // pack + removeLastIf
            if postfix.last() == Some(&cycle_fp) {
                postfix.pop();
            }
            for i in (0..postfix.len()).rev() {
                let prev = states.last().unwrap().0.clone();
                let (s, info) = self
                    .tool
                    .get_succ_state(postfix[i], &prev, states.len())?
                    .ok_or_else(|| EvalError::code(ec::TLC_FAILED_TO_RECOVER_NEXT, vec![]))?;
                states.push((VArc::new(s), info));
            }
        }
        let ss: Vec<State> = states.iter().map(|x| x.0.clone()).collect();
        let violated = self.violated_properties(&ss, cycle_pos);
        mp::print_error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &violated);
        mp::print_error(ec::TLC_COUNTER_EXAMPLE, &[]);
        self.print_states(&states, &cycle_state);
        let state_number = cycle_pos + 1;
        let last = states.last().unwrap().0.clone();
        let last_fp = self.tool.fingerprint_at(&last, states.len())?;
        let back_info = if last_fp == cycle_fp {
            mp::print_state(ec::TLC_STATE_PRINT3, &[(state_number + 1).to_string()]);
            if !oos.has_empty_pem_and_box_free_promises() {
                self.print_stuttering_warning();
            }
            states.last().unwrap().1.clone()
        } else {
            let (_, info) = self
                .tool
                .get_succ_state(cycle_fp, &last, states.len())?
                .ok_or_else(|| EvalError::code(ec::TLC_FAILED_TO_RECOVER_NEXT, vec![]))?;
            let _ = cycle_state;
            mp::print_back_to_state(state_number, &info);
            info
        };
        // LiveWorker.printTrace: checkPostConditionWithCounterExample(new
        // CounterExample(states, sinfo.getAction(), stateNumber)), with the
        // states as reconstructed (no ALIAS).
        if crate::checker::has_post_conditions() {
            let spec = &self.tool.spec;
            let acts = &self.tool.actions;
            let steps: Vec<crate::ce::Step> = states
                .iter()
                .enumerate()
                .map(|(i, (s, info))| crate::ce::Step {
                    num: i + 1,
                    state: crate::ce::state_record(spec, s),
                    action: if i == 0 {
                        crate::ce::unknown_action()
                    } else {
                        crate::ce::label_action(spec, acts, info)
                    },
                })
                .collect();
            let back = crate::ce::label_action(spec, acts, &back_info);
            let ce = crate::ce::build(&steps, Some((&back, state_number)), true);
            let _ = crate::checker::check_post_conditions_ce(spec, ce);
        } else {
            crate::ce::intern_unbuilt();
        }
        Ok(())
    }

    /// `Liveness.printStutteringCounterExampleWarning`.
    fn print_stuttering_warning(&self) {
        if !self.spec_name.is_empty() && !self.has_fairness {
            let _ = mp::print_warning(
                ec::TLC_CONFIG_NO_FAIRNESS_BUT_LIVE_PROPERTY,
                &[self.spec_name.clone(), self.spec_loc.clone()],
            );
        } else if self.spec_name.is_empty() {
            let _ = mp::print_warning(ec::TLC_CONFIG_NO_SPEC_BUT_PROPERTY, &[String::new()]);
        }
    }
}

/// Print a liveness-related error and return its code.
pub fn report_error(e: &EvalError) -> i32 {
    // TLC.process: an EvalException (or any non-TLCRuntimeException) is
    // printed with MP.printError(EC.GENERAL, e) (ECGeneralMsg); a
    // TLCRuntimeException with MP.printTLCRuntimeException, which does the
    // same for one without parameters (`Assert.fail(msg)`).
    if e.code == Some(ec::SYSTEM_STACK_OVERFLOW) {
        // TLC.process: MP.printError(EC.SYSTEM_STACK_OVERFLOW, e).
        return mp::print_error(ec::SYSTEM_STACK_OVERFLOW, &e.params);
    }
    if !e.is_stateful() || e.eval_exception || e.code.is_none() {
        return mp::print_error(
            ec::GENERAL,
            &[mp::ec_general_msg(
                "",
                e.exception_class(),
                Some(&error_text(e)),
            )],
        );
    }
    mp::print_error(e.code.unwrap_or(ec::GENERAL), &e.params)
}

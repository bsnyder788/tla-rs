//! Port of `tlc2.tool.liveness.LiveCheck1.checkTrace`: liveness checking of a
//! single (finite) behavior, as done by the simulator after each generated
//! trace. The behavior graph is built from the trace (optionally as the
//! product with the tableau), and its SCCs are searched for a "bad" cycle
//! (Manna/Pnueli). A found cycle is printed as a lasso-shaped counterexample.

use crate::varc::VArc;
use crate::ec;
use crate::liveness::tableau::is_fulfilling;
use crate::liveness::{LiveCheck, OrderOfSolution};
use crate::mp;
use crate::value::{VResult, Value};
use std::collections::HashMap;

const MAX_FIRST: u64 = 0x2000000000000000;
const MAX_SECOND: u64 = 0x5000000000000000;
const MSB: u64 = 0x8000000000000000;

/// One state of the behavior to check, as handed over by the simulator.
pub struct TraceState {
    pub state: VArc<Vec<Value>>,
    pub fp: u64,
}

/// Renders the counterexample (the simulator owns ALIAS evaluation and the
/// action info of each trace state).
pub trait TracePrinter {
    /// Print the states `trace[idxs[0]], trace[idxs[1]], ...` as states 1..n
    /// (the lasso: prefix followed by the cycle); returns them as records
    /// (`TLCStateInfo.toRecordValue()` after `evalAlias`).
    fn print_states(&self, idxs: &[usize]) -> Vec<Value>;
    /// Info (`<Action loc>`) of the trace state at `idx`.
    fn info(&self, idx: usize) -> String;
    /// `RecordValue(Action)` of the action that generated the trace state at
    /// `idx`.
    fn action(&self, idx: usize) -> Value;
}

struct BNode {
    fp: u64,
    tidx: i32,
    checks: Vec<bool>,
    nexts: Vec<usize>,
    /// Check-action bits, `alen` per transition.
    acts: Vec<bool>,
    number: u64,
    parent: Option<usize>,
}

impl BNode {
    fn new(fp: u64, tidx: i32, slen: usize) -> Self {
        BNode {
            fp,
            tidx,
            checks: vec![false; slen],
            nexts: vec![],
            acts: vec![],
            number: 0,
            parent: None,
        }
    }
    fn get_number(&self) -> u64 {
        self.number & !MSB
    }
    fn set_number(&mut self, n: u64) {
        self.number = if self.number & MSB != 0 { n | MSB } else { n };
    }
    fn visited(&self) -> bool {
        self.number & MSB != 0
    }
    fn flip_visited(&mut self) {
        self.number ^= MSB;
    }
}

struct Graph {
    nodes: Vec<BNode>,
    alen: usize,
}

impl Graph {
    fn add_transition(&mut self, from: usize, to: usize, acts: &[bool]) {
        let n = &mut self.nodes[from];
        n.nexts.push(to);
        for i in 0..self.alen {
            n.acts.push(acts.get(i).copied().unwrap_or(false));
        }
    }
    /// `transExists`: by node equality, i.e. (fp, tableau index).
    fn trans_exists(&self, from: usize, to: usize) -> bool {
        self.nodes[from].nexts.contains(&to)
    }
    fn check_action(&self, node: usize, i: usize, idx: usize) -> bool {
        self.nodes[node].acts[i * self.alen + idx]
    }
    fn check_actions(&self, node: usize, i: usize, idxs: &[usize]) -> bool {
        idxs.iter().all(|&k| self.check_action(node, i, k))
    }
}

pub struct LiveCheck1<'a> {
    lc: &'a LiveCheck,
    trace: &'a [TraceState],
    g: Graph,
    oos: usize,
    pem: usize,
    com_stack: Vec<usize>,
    first_num: u64,
    second_num: u64,
    third_num: u64,
    start_second_num: u64,
    start_third_num: u64,
    num_first_com: u64,
    num_second_com: u64,
    init_node: usize,
    printer: &'a dyn TracePrinter,
    /// The counterexample of the violation (`printErrorTrace`'s result).
    ce: Option<Value>,
}

/// Outcome of checking one behavior.
pub enum Live1Result {
    Ok,
    /// A counterexample has been printed (`TLCExt!CounterExample`).
    Violated(Value),
}

/// `LiveCheck1.checkTrace`.
pub fn check_trace(
    lc: &LiveCheck,
    trace: &[TraceState],
    printer: &dyn TracePrinter,
) -> VResult<Live1Result> {
    if trace.is_empty() {
        return Ok(Live1Result::Ok);
    }
    for soln in 0..lc.oss.len() {
        let mut c = LiveCheck1 {
            lc,
            trace,
            g: Graph {
                nodes: vec![],
                alen: lc.oss[soln].check_action.len(),
            },
            oos: soln,
            pem: 0,
            com_stack: vec![],
            first_num: 1,
            second_num: MAX_FIRST + 1,
            third_num: MAX_SECOND + 1,
            start_second_num: MAX_FIRST + 1,
            start_third_num: MAX_SECOND + 1,
            num_first_com: MAX_FIRST + 1,
            num_second_com: MAX_SECOND + 1,
            init_node: 0,
            printer,
            ce: None,
        };
        let inits = c.construct()?;
        for n in inits {
            c.init_node = n;
            if c.g.nodes[n].get_number() == 0 && c.check_sccs(n)?.is_none() {
                let ce = c.ce.take().unwrap_or_else(crate::ce::current);
                return Ok(Live1Result::Violated(ce));
            }
        }
    }
    Ok(Live1Result::Ok)
}

impl<'a> LiveCheck1<'a> {
    fn os(&self) -> &'a OrderOfSolution {
        &self.lc.oss[self.oos]
    }

    /// `constructBEGraph`.
    fn construct(&mut self) -> VResult<Vec<usize>> {
        let spec = self.lc.tool.spec.clone();
        let os = self.os();
        let slen = os.check_state.len();
        let mut init_nodes = vec![];
        let mut src_state = &self.trace[0];
        let src_fp = src_state.fp;
        let mut check_state_res = os.check_state(&spec, &src_state.state)?;
        let mut check_action_res = os.check_action(&spec, &src_state.state, &src_state.state)?;
        match &os.tableau {
            None => {
                let mut all: HashMap<u64, usize> = HashMap::new();
                let mut src = self.new_node(src_fp, -1, slen);
                self.g.nodes[src].checks = check_state_res;
                self.g.add_transition(src, src, &check_action_res);
                all.insert(src_fp, src);
                init_nodes.push(src);
                for i in 1..self.trace.len() {
                    let dest_state = &self.trace[i];
                    let dest_fp = dest_state.fp;
                    match all.get(&dest_fp).copied() {
                        None => {
                            let d = self.new_node(dest_fp, -1, slen);
                            self.g.nodes[d].checks = os.check_state(&spec, &dest_state.state)?;
                            let a = os.check_action(&spec, &dest_state.state, &dest_state.state)?;
                            self.g.add_transition(d, d, &a);
                            let a = os.check_action(&spec, &src_state.state, &dest_state.state)?;
                            self.g.add_transition(src, d, &a);
                            all.insert(dest_fp, d);
                            src = d;
                        }
                        Some(d) => {
                            if !self.g.trans_exists(src, d) {
                                let a =
                                    os.check_action(&spec, &src_state.state, &dest_state.state)?;
                                self.g.add_transition(src, d, &a);
                            }
                            src = d;
                        }
                    }
                    src_state = dest_state;
                }
            }
            Some(tb) => {
                let mut all: HashMap<(u64, i32), usize> = HashMap::new();
                let mut src_nodes = vec![];
                for i in 0..tb.init_cnt {
                    if tb.nodes[i].is_consistent(&spec, &src_state.state)? {
                        let d = self.new_node(src_fp, i as i32, slen);
                        self.g.nodes[d].checks = check_state_res.clone();
                        init_nodes.push(d);
                        src_nodes.push(d);
                        all.insert((src_fp, i as i32), d);
                    }
                }
                for &src in &src_nodes {
                    let t = self.g.nodes[src].tidx as usize;
                    for &t1 in &tb.nodes[t].nexts {
                        if let Some(&d) = all.get(&(src_fp, t1 as i32)) {
                            self.g.add_transition(src, d, &check_action_res);
                        }
                    }
                }
                for i in 1..self.trace.len() {
                    let mut dest_nodes: Vec<usize> = vec![];
                    let dest_state = &self.trace[i];
                    let dfp = dest_state.fp;
                    check_state_res = os.check_state(&spec, &dest_state.state)?;
                    check_action_res =
                        os.check_action(&spec, &src_state.state, &dest_state.state)?;
                    for &src in &src_nodes {
                        let t = self.g.nodes[src].tidx as usize;
                        for &t1 in &tb.nodes[t].nexts {
                            match all.get(&(dfp, t1 as i32)).copied() {
                                None => {
                                    if tb.nodes[t1].is_consistent(&spec, &dest_state.state)? {
                                        let d = self.new_node(dfp, t1 as i32, slen);
                                        self.g.nodes[d].checks = check_state_res.clone();
                                        self.g.add_transition(src, d, &check_action_res);
                                        dest_nodes.push(d);
                                        all.insert((dfp, t1 as i32), d);
                                    }
                                }
                                Some(d) => {
                                    if !self.g.trans_exists(src, d) {
                                        self.g.add_transition(src, d, &check_action_res);
                                    }
                                }
                            }
                        }
                    }
                    check_action_res =
                        os.check_action(&spec, &dest_state.state, &dest_state.state)?;
                    let mut j = 0;
                    while j < dest_nodes.len() {
                        let src = dest_nodes[j];
                        let t = self.g.nodes[src].tidx as usize;
                        for &t1 in &tb.nodes[t].nexts {
                            match all.get(&(dfp, t1 as i32)).copied() {
                                None => {
                                    if tb.nodes[t1].is_consistent(&spec, &dest_state.state)? {
                                        let d = self.new_node(dfp, t1 as i32, slen);
                                        self.g.nodes[d].checks = check_state_res.clone();
                                        self.g.add_transition(src, d, &check_action_res);
                                        dest_nodes.push(d);
                                        all.insert((dfp, t1 as i32), d);
                                    }
                                }
                                Some(d) => {
                                    if !self.g.trans_exists(src, d) {
                                        self.g.add_transition(src, d, &check_action_res);
                                    }
                                }
                            }
                        }
                        j += 1;
                    }
                    src_nodes = dest_nodes;
                    src_state = dest_state;
                }
            }
        }
        Ok(init_nodes)
    }

    fn new_node(&mut self, fp: u64, tidx: i32, slen: usize) -> usize {
        self.g.nodes.push(BNode::new(fp, tidx, slen));
        self.g.nodes.len() - 1
    }

    fn fulfills(&self, node: usize, promise: usize) -> bool {
        let os = self.os();
        match &os.tableau {
            Some(tb) => is_fulfilling(
                &tb.nodes[self.g.nodes[node].tidx as usize].par,
                &os.promises[promise],
            ),
            None => true,
        }
    }

    /// `checkSccs` (Tarjan). Returns None if a counterexample was printed.
    fn check_sccs(&mut self, node: usize) -> VResult<Option<u64>> {
        let mut lowlink = self.first_num;
        self.first_num += 1;
        self.g.nodes[node].set_number(lowlink);
        self.com_stack.push(node);
        let nsz = self.g.nodes[node].nexts.len();
        for i in 0..nsz {
            let dest = self.g.nodes[node].nexts[i];
            let mut dest_num = self.g.nodes[dest].get_number();
            if dest_num == 0 {
                match self.check_sccs(dest)? {
                    Some(n) => dest_num = n,
                    None => return Ok(None),
                }
            }
            if dest_num < lowlink {
                lowlink = dest_num;
            }
        }
        if lowlink == self.g.nodes[node].get_number() && !self.check_component(node)? {
            return Ok(None);
        }
        Ok(Some(lowlink))
    }

    /// Returns false if a counterexample was printed.
    fn check_component(&mut self, node: usize) -> VResult<bool> {
        if let Some(nodes) = self.extract_component(node) {
            for p in 0..self.os().pems.len() {
                self.pem = p;
                self.start_second_num = self.second_num;
                self.start_third_num = self.third_num;
                for j in (0..nodes.len()).rev() {
                    let n1 = nodes[j];
                    if self.g.nodes[n1].get_number() < self.start_third_num
                        && self.check_sccs1(n1)?.is_none()
                    {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn extract_component(&mut self, node: usize) -> Option<Vec<usize>> {
        let mut node1 = self.com_stack.pop().unwrap();
        if node == node1 && !self.g.trans_exists(node, node) {
            self.g.nodes[node].set_number(MAX_FIRST);
            return None;
        }
        let mut nodes = vec![];
        self.num_first_com = self.second_num;
        self.second_num += 1;
        self.num_second_com = self.third_num;
        self.g.nodes[node1].set_number(self.num_first_com);
        nodes.push(node1);
        while node != node1 {
            node1 = self.com_stack.pop().unwrap();
            self.g.nodes[node1].set_number(self.num_first_com);
            nodes.push(node1);
        }
        Some(nodes)
    }

    fn check_sccs1(&mut self, node: usize) -> VResult<Option<u64>> {
        let mut lowlink = self.second_num;
        self.second_num += 1;
        self.g.nodes[node].set_number(lowlink);
        self.com_stack.push(node);
        let nsz = self.g.nodes[node].nexts.len();
        let ea = self.os().pems[self.pem].ea_action.clone();
        for i in 0..nsz {
            let dest = self.g.nodes[node].nexts[i];
            let mut dest_num = self.g.nodes[dest].get_number();
            if self.num_first_com <= dest_num && self.g.check_actions(node, i, &ea) {
                if dest_num < self.start_second_num
                    || (self.num_second_com <= dest_num && dest_num < self.start_third_num)
                {
                    match self.check_sccs1(dest)? {
                        Some(n) => dest_num = n,
                        None => return Ok(None),
                    }
                }
                if dest_num < lowlink {
                    lowlink = dest_num;
                }
            }
        }
        if lowlink == self.g.nodes[node].get_number()
            && self.extract_component1(node)
            && self.check_subcomponent(node)?
        {
            return Ok(None);
        }
        Ok(Some(lowlink))
    }

    fn extract_component1(&mut self, node: usize) -> bool {
        let mut node1 = self.com_stack.pop().unwrap();
        if node == node1 && !self.can_stutter(node) {
            let t = self.third_num;
            self.third_num += 1;
            self.g.nodes[node].set_number(t);
            return false;
        }
        let t = self.third_num;
        self.g.nodes[node1].set_number(t);
        while node != node1 {
            node1 = self.com_stack.pop().unwrap();
            self.g.nodes[node1].set_number(t);
        }
        true
    }

    fn can_stutter(&self, node: usize) -> bool {
        let ea = &self.os().pems[self.pem].ea_action;
        for (i, &n1) in self.g.nodes[node].nexts.iter().enumerate() {
            if n1 == node {
                let num = self.g.nodes[node].get_number();
                return self.num_first_com <= num && self.g.check_actions(node, i, ea);
            }
        }
        false
    }

    /// Returns true if a counterexample was found (and printed).
    fn check_subcomponent(&mut self, node: usize) -> VResult<bool> {
        let os = self.os();
        let pem = &os.pems[self.pem];
        let mut ae_state = vec![false; pem.ae_state.len()];
        let mut ae_action = vec![false; pem.ae_action.len()];
        let mut prom = vec![false; os.promises.len()];
        let mut stack = vec![];
        self.g.nodes[node].number = self.g.nodes[node].number.wrapping_add(1);
        stack.push(node);
        while let Some(cur) = stack.pop() {
            for (i, &idx) in pem.ae_state.iter().enumerate() {
                if !ae_state[i] {
                    ae_state[i] = self.g.nodes[cur].checks[idx];
                }
            }
            let nsz = self.g.nodes[cur].nexts.len();
            for i in 0..nsz {
                let n1 = self.g.nodes[cur].nexts[i];
                let num = self.g.nodes[n1].get_number();
                if num >= self.third_num {
                    for (j, &idx) in pem.ae_action.iter().enumerate() {
                        if !ae_action[j] {
                            ae_action[j] = self.g.check_action(cur, i, idx);
                        }
                    }
                }
                if num == self.third_num {
                    self.g.nodes[n1].number = self.g.nodes[n1].number.wrapping_add(1);
                    stack.push(n1);
                }
            }
            for (i, p) in prom.iter_mut().enumerate().take(os.promises.len()) {
                if self.fulfills(cur, i) {
                    *p = true;
                }
            }
        }
        self.third_num += 2;
        if ae_state.iter().any(|x| !x) || ae_action.iter().any(|x| !x) || prom.iter().any(|x| !x) {
            return Ok(false);
        }
        self.print_error_trace(node)?;
        Ok(true)
    }

    /// `BEGraph.getPath`.
    fn get_path(&mut self, start: usize, end: usize) -> Vec<usize> {
        if start == end {
            self.g.nodes[start].parent = None;
        } else {
            let unseen = self.g.nodes[start].visited();
            let mut queue = std::collections::VecDeque::new();
            self.g.nodes[start].flip_visited();
            queue.push_back((start, None));
            let mut found = false;
            while !found {
                let (cur, parent) = match queue.pop_front() {
                    Some(x) => x,
                    None => break,
                };
                for i in 0..self.g.nodes[cur].nexts.len() {
                    let nn = self.g.nodes[cur].nexts[i];
                    if self.g.nodes[nn].visited() == unseen {
                        if nn == end {
                            self.g.nodes[end].parent = Some(cur);
                            found = true;
                            break;
                        }
                        self.g.nodes[nn].flip_visited();
                        queue.push_back((nn, Some(cur)));
                    }
                }
                self.g.nodes[cur].parent = parent;
            }
        }
        let mut path = vec![];
        let mut cur = Some(end);
        while let Some(c) = cur {
            path.push(c);
            cur = self.g.nodes[c].parent;
            if path.len() > self.g.nodes.len() + 1 {
                break;
            }
        }
        path.reverse();
        path
    }

    /// `printErrorTrace`.
    fn print_error_trace(&mut self, node: usize) -> VResult<()> {
        let os = self.os();
        let pem = &os.pems[self.pem];
        let mut cycle_stack: Vec<usize> = vec![];
        let low_num = self.third_num - 1;
        let mut ae_state = vec![false; pem.ae_state.len()];
        let mut ae_action = vec![false; pem.ae_action.len()];
        let mut prom = vec![false; os.promises.len()];
        let mut cnt = ae_state.len() + ae_action.len() + prom.len();
        let mut cur = node;
        while cnt > 0 {
            self.g.nodes[cur].set_number(self.third_num);
            let cnt0 = cnt;
            'next: loop {
                for (i, &idx) in pem.ae_state.iter().enumerate() {
                    if !ae_state[i] && self.g.nodes[cur].checks[idx] {
                        ae_state[i] = true;
                        cnt -= 1;
                    }
                }
                for (i, p) in prom.iter_mut().enumerate().take(os.promises.len()) {
                    if !*p && self.fulfills(cur, i) {
                        *p = true;
                        cnt -= 1;
                    }
                }
                if cnt == 0 {
                    break;
                }
                let mut next1: Option<usize> = None;
                let mut next2: Option<usize> = None;
                let cnt1 = cnt;
                for i in 0..self.g.nodes[cur].nexts.len() {
                    let n1 = self.g.nodes[cur].nexts[i];
                    let num = self.g.nodes[n1].get_number();
                    if low_num <= num && num <= self.third_num {
                        next1 = Some(n1);
                        for (j, &idx) in pem.ae_action.iter().enumerate() {
                            if !ae_action[j] && self.g.check_action(cur, i, idx) {
                                ae_action[j] = true;
                                cnt -= 1;
                            }
                        }
                    }
                    if cnt < cnt1 {
                        cycle_stack.push(cur);
                        cur = n1;
                        self.third_num += 1;
                        break 'next;
                    }
                    if low_num <= num && num < self.third_num {
                        next2 = Some(n1);
                    }
                }
                if cnt < cnt0 {
                    cycle_stack.push(cur);
                    cur = next1.unwrap();
                    self.third_num += 1;
                    break;
                }
                while next2.is_none() {
                    cur = match cycle_stack.pop() {
                        Some(c) => c,
                        None => {
                            return Err(crate::value::EvalError::code(
                                ec::TLC_LIVE_BEGRAPH_FAILED_TO_CONSTRUCT,
                                vec![],
                            ))
                        }
                    };
                    for i in 0..self.g.nodes[cur].nexts.len() {
                        let n1 = self.g.nodes[cur].nexts[i];
                        let num = self.g.nodes[n1].get_number();
                        if low_num <= num && num < self.third_num {
                            cycle_stack.push(cur);
                            next2 = Some(n1);
                            break;
                        }
                    }
                }
                cycle_stack.push(cur);
                cur = next2.unwrap();
                let t = self.third_num;
                self.g.nodes[cur].set_number(t);
            }
        }
        // Close the path to form a cycle.
        self.third_num += 1;
        let t = self.third_num;
        self.g.nodes[cur].set_number(t);
        'done: while cur != node {
            let mut found = false;
            for i in 0..self.g.nodes[cur].nexts.len() {
                let nn = self.g.nodes[cur].nexts[i];
                let num = self.g.nodes[nn].get_number();
                if low_num <= num && num < self.third_num {
                    cycle_stack.push(cur);
                    if nn == node {
                        break 'done;
                    }
                    found = true;
                    cur = nn;
                    let t = self.third_num;
                    self.g.nodes[cur].set_number(t);
                    break;
                }
            }
            if !found {
                cur = match cycle_stack.pop() {
                    Some(c) => c,
                    None => break,
                };
            }
        }
        if cycle_stack.is_empty() {
            cycle_stack.push(cur);
        }

        // Prefix: states along the path from the initial node (StateTraceResolver:
        // the k-th distinct state is the k-th state of the trace).
        let prefix = self.get_path(self.init_node, node);
        let mut idxs: Vec<usize> = vec![];
        let mut state_num = 0usize;
        let mut fp = self.g.nodes[prefix[0]].fp;
        idxs.push(state_num);
        state_num += 1;
        for &p in &prefix[1..] {
            let fp1 = self.g.nodes[p].fp;
            if fp1 != fp {
                idxs.push(state_num);
                state_num += 1;
            }
            fp = fp1;
        }
        let cycle_pos = state_num;
        let fps: Vec<u64> = cycle_stack.iter().map(|&n| self.g.nodes[n].fp).collect();
        for i in 1..fps.len() {
            if fps[i] != fps[i - 1] {
                idxs.push(state_num);
                state_num += 1;
            }
        }
        let n = self.trace.len();
        let idxs: Vec<usize> = idxs.into_iter().map(|i| i.min(n - 1)).collect();
        let states: Vec<VArc<Vec<Value>>> =
            idxs.iter().map(|&i| self.trace[i].state.clone()).collect();
        let violated = self.lc.violated_properties(&states, cycle_pos - 1);
        mp::print_error(ec::TLC_TEMPORAL_PROPERTY_VIOLATED, &violated);
        mp::print_error(ec::TLC_COUNTER_EXAMPLE, &[]);
        let recs = self.printer.print_states(&idxs);
        let steps: Vec<crate::ce::Step> = recs
            .into_iter()
            .enumerate()
            .map(|(i, state)| crate::ce::Step {
                num: i + 1,
                state,
                action: if i == 0 {
                    crate::ce::unknown_action()
                } else {
                    self.printer.action(idxs[i])
                },
            })
            .collect();
        let last_fp = self.trace[*idxs.last().unwrap()].fp;
        if self.g.nodes[node].fp == last_fp {
            mp::print_state(ec::TLC_STATE_PRINT3, &[(state_num + 1).to_string()]);
            // new CounterExample(trace, stateNum): closed by Action.UNKNOWN.
            let a = crate::ce::unknown_action();
            self.ce = Some(crate::ce::build(&steps, Some((&a, state_num)), true));
        } else {
            let info = self.printer.info(state_num.min(n - 1));
            mp::print_message(ec::TLC_BACK_TO_STATE, &[cycle_pos.to_string(), info]);
            let a = self.printer.action(state_num.min(n - 1));
            self.ce = Some(crate::ce::build(&steps, Some((&a, cycle_pos)), true));
        }
        Ok(())
    }
}

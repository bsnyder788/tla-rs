//! SCC search for fair cycles violating the properties, and counterexample
//! construction (port of `tlc2.tool.liveness.LiveWorker`).

use super::graph::*;
use super::solution::{OrderOfSolution, Pem};
use super::tableau::is_fulfilling;
use super::LiveCheck;
use crate::value::{EvalError, VResult};
use std::collections::VecDeque;

enum E {
    Node(u64, i32, usize),
    Marker(u64, i32, usize),
    Low(i64),
}

fn pop_low(st: &mut Vec<E>) -> i64 {
    match st.pop() {
        Some(E::Low(l)) => l,
        _ => panic!("liveness: corrupt DFS stack"),
    }
}

/// Nodes of a strongly connected component (`TableauNodePtrTable com`):
/// per state the tableau indices in insertion order.
struct Com {
    states: FpMap<u64, Vec<i32>>,
}

impl Com {
    fn contains(&self, s: u64, t: i32) -> bool {
        self.states.get(&s).map(|v| v.contains(&t)).unwrap_or(false)
    }
}

pub(super) struct Worker<'a> {
    pub lc: &'a LiveCheck,
    pub oos: &'a OrderOfSolution,
    pub pem: &'a Pem,
    pub dg: &'a mut BGraph,
}

impl<'a> Worker<'a> {
    /// Returns Ok(true) if a counterexample has been found (and printed).
    pub fn check_sccs(&mut self) -> VResult<bool> {
        self.dg.make_node_ptr_tbl();
        let mut node_queue: VecDeque<(u64, i32, usize)> = VecDeque::new();
        for &(s, t) in &self.dg.init_nodes {
            let (ptr, idx) = self.dg.get_link_with_idx(s, t);
            if ptr >= 0 {
                node_queue.push_back((s, t, idx));
            }
        }
        let ea = &self.pem.ea_action;
        let mut com_stack: Vec<(u64, i32, usize)> = vec![];
        let mut dfs: Vec<E> = vec![];
        while let Some((state, tidx, start_idx)) = node_queue.pop_front() {
            dfs.clear();
            dfs.push(E::Node(state, tidx, start_idx));
            dfs.push(E::Low(MAX_PTR));
            let mut new_link = MAX_PTR;
            while dfs.len() >= 2 {
                let low = pop_low(&mut dfs);
                match dfs.pop().unwrap() {
                    E::Marker(cs, ct, idx) => {
                        let cur_link = self.dg.link_at(idx);
                        if cur_link == low && !self.check_component(cs, ct, &mut com_stack)? {
                            return Ok(true);
                        }
                        let plow = pop_low(&mut dfs);
                        dfs.push(E::Low(plow.min(low)));
                    }
                    E::Node(cs, ct, idx) => {
                        let link = self.dg.put_link_at(idx, new_link);
                        if link == -1 {
                            dfs.push(E::Low(low));
                            dfs.push(E::Marker(cs, ct, idx));
                            com_stack.push((cs, ct, idx));
                            let node = &self.dg.arena[idx];
                            let mut next_low = new_link;
                            new_link += 1;
                            for i in 0..node.succ_size() {
                                let (ns, nt) = node.succ[i];
                                let (next_link, next_idx) = self.dg.get_link_with_idx(ns, nt);
                                if next_link >= 0 {
                                    if node.check_actions(i, ea) {
                                        if is_file_pointer(next_link) {
                                            dfs.push(E::Node(ns, nt, next_idx));
                                        } else {
                                            next_low = next_low.min(next_link);
                                        }
                                    } else if is_file_pointer(next_link) {
                                        node_queue.push_back((ns, nt, next_idx));
                                    }
                                }
                            }
                            dfs.push(E::Low(next_low));
                        } else {
                            dfs.push(E::Low(low.min(link)));
                        }
                    }
                    E::Low(_) => panic!("liveness: corrupt DFS stack"),
                }
            }
        }
        Ok(false)
    }

    fn is_stuttering(&self, s: u64, t: i32, idx: usize) -> bool {
        let node = &self.dg.arena[idx];
        for i in 0..node.succ_size() {
            if node.succ[i] == (s, t) {
                return node.check_actions(i, &self.pem.ea_action);
            }
        }
        false
    }

    fn check_component(
        &mut self,
        state: u64,
        tidx: i32,
        com_stack: &mut Vec<(u64, i32, usize)>,
    ) -> VResult<bool> {
        let (mut s1, mut t1, mut i1) = com_stack.pop().unwrap();
        if s1 == state && t1 == tidx && !self.is_stuttering(s1, t1, i1) {
            self.dg.set_max_link_at(i1);
            return Ok(true);
        }
        let mut com = Com {
            states: FpMap::default(),
        };
        let mut order: Vec<(u64, i32, usize)> = vec![];
        loop {
            com.states.entry(s1).or_default().push(t1);
            order.push((s1, t1, i1));
            self.dg.set_max_link_at(i1);
            if s1 == state && t1 == tidx {
                break;
            }
            let x = com_stack.pop().unwrap();
            s1 = x.0;
            t1 = x.1;
            i1 = x.2;
        }
        let pem = self.pem;
        let oos = self.oos;
        let mut ae_state = vec![false; pem.ae_state.len()];
        let mut ae_action = vec![false; pem.ae_action.len()];
        let mut prom = vec![false; oos.promises.len()];
        for &(_s, t, idx) in &order {
            let node = &self.dg.arena[idx];
            for (i, &idx) in pem.ae_state.iter().enumerate() {
                if !ae_state[i] {
                    ae_state[i] = node.get_check_state(idx);
                }
            }
            if !pem.ae_action.is_empty() {
                for i in 0..node.succ_size() {
                    let (ns, nt) = node.succ[i];
                    if !com.contains(ns, nt) {
                        continue;
                    }
                    if !node.check_actions(i, &pem.ea_action) {
                        continue;
                    }
                    for (j, &idx) in pem.ae_action.iter().enumerate() {
                        if !ae_action[j] {
                            ae_action[j] = node.check_action(i, idx);
                        }
                    }
                }
            }
            if let Some(tb) = &oos.tableau {
                for (i, p) in oos.promises.iter().enumerate() {
                    if is_fulfilling(&tb.nodes[t as usize].par, p) {
                        prom[i] = true;
                    }
                }
            }
        }
        if ae_state.iter().any(|x| !x) || ae_action.iter().any(|x| !x) || prom.iter().any(|x| !x) {
            return Ok(true);
        }
        self.print_trace(state, tidx, &com)?;
        Ok(false)
    }

    fn tnode_fulfills(&self, t: i32, i: usize) -> bool {
        match &self.oos.tableau {
            Some(tb) => is_fulfilling(&tb.nodes[t as usize].par, &self.oos.promises[i]),
            None => true,
        }
    }

    /// `dfsPostFix`: walk the SCC from (state, tidx) until all PEM conditions
    /// and promises have been witnessed. Returns the final node; `cycle`
    /// receives the visited path (bottom = start).
    fn dfs_post_fix(
        &self,
        state: u64,
        tidx: i32,
        com: &Com,
        cycle: &mut Vec<(u64, i32)>,
    ) -> VResult<(u64, i32)> {
        let pem = self.pem;
        let mut ae_state = vec![false; pem.ae_state.len()];
        let mut ae_action = vec![false; pem.ae_action.len()];
        let mut prom = vec![false; self.oos.promises.len()];
        let mut cnt = ae_state.len() + ae_action.len() + prom.len();
        let mut seen: FpSet<(u64, i32)> = FpSet::default();
        seen.insert((state, tidx));
        let mut cur = (state, tidx);
        let bug = || EvalError::new("Failed to construct the liveness counterexample (cycle).");
        while cnt > 0 {
            let cnt0 = cnt;
            loop {
                let node = self.dg.node_ref(cur.0, cur.1).unwrap();
                for (i, &idx) in pem.ae_state.iter().enumerate() {
                    if !ae_state[i] && node.get_check_state(idx) {
                        ae_state[i] = true;
                        cnt -= 1;
                    }
                }
                for (i, p) in prom.iter_mut().enumerate() {
                    if !*p && self.tnode_fulfills(cur.1, i) {
                        *p = true;
                        cnt -= 1;
                    }
                }
                if cnt == 0 {
                    break;
                }
                let mut next1: Option<(u64, i32)> = None;
                let mut next2: Option<(u64, i32)> = None;
                let cnt1 = cnt;
                let mut moved = false;
                for i in 0..node.succ_size() {
                    let (ns, nt) = node.succ[i];
                    let in_com = com.contains(ns, nt);
                    if com.states.contains_key(&ns) {
                        if !in_com {
                            continue;
                        }
                        if !node.check_actions(i, &pem.ea_action) {
                            continue;
                        }
                        next1 = Some((ns, nt));
                        for (j, &idx) in pem.ae_action.iter().enumerate() {
                            if !ae_action[j] && node.check_action(i, idx) {
                                ae_action[j] = true;
                                cnt -= 1;
                            }
                        }
                    }
                    if cnt < cnt1 {
                        cycle.push(cur);
                        cur = (ns, nt);
                        seen.clear();
                        moved = true;
                        break;
                    }
                    if in_com && !seen.contains(&(ns, nt)) {
                        next2 = Some((ns, nt));
                    }
                }
                if moved {
                    break;
                }
                if cnt < cnt0 {
                    cycle.push(cur);
                    cur = next1.ok_or_else(bug)?;
                    seen.clear();
                    break;
                }
                let mut has_unvisited = next2.is_some();
                while !has_unvisited {
                    cur = cycle.pop().ok_or_else(bug)?;
                    let n = self.dg.node_ref(cur.0, cur.1).unwrap();
                    for &(ns, nt) in &n.succ {
                        if com.contains(ns, nt) && !seen.contains(&(ns, nt)) {
                            next2 = Some((ns, nt));
                            has_unvisited = true;
                            break;
                        }
                    }
                }
                cycle.push(cur);
                cur = next2.unwrap();
                seen.insert(cur);
            }
        }
        Ok(cur)
    }

    /// `bfsPostFix`: close the cycle from `cur` back to (state, tidx).
    /// Returns the path in reverse order (excluding the target).
    fn bfs_post_fix(&self, state: u64, tidx: i32, com: &Com, cur: (u64, i32)) -> VResult<Vec<u64>> {
        let mut postfix = vec![];
        let start = cur.0;
        if cur == (state, tidx) {
            return Ok(postfix);
        }
        let mut parent: FpMap<u64, Option<u64>> = FpMap::default();
        let mut seen: FpSet<u64> = FpSet::default();
        let mut queue: VecDeque<(u64, u64)> = VecDeque::new();
        let mut cur_state = start;
        let mut ploc: Option<u64> = None;
        seen.insert(start);
        loop {
            let tidxs = com.states.get(&cur_state).cloned().unwrap_or_default();
            for ct in tidxs {
                let node = self.dg.node_ref(cur_state, ct).unwrap();
                for (j, &(ns, nt)) in node.succ.iter().enumerate() {
                    if ns == cur_state && nt == ct {
                        continue;
                    }
                    if !node.check_actions(j, &self.pem.ea_action) {
                        continue;
                    }
                    if ns == state && nt == tidx {
                        let mut cs = cur_state;
                        let mut pl = ploc;
                        while cs != start {
                            postfix.push(cs);
                            let p = pl.unwrap();
                            cs = p;
                            pl = parent[&p];
                        }
                        postfix.push(start);
                        return Ok(postfix);
                    }
                    if com.states.contains_key(&ns) && !seen.contains(&ns) {
                        seen.insert(ns);
                        queue.push_back((ns, cur_state));
                    }
                }
            }
            parent.insert(cur_state, ploc);
            let (n, p) = queue.pop_front().ok_or_else(|| {
                EvalError::new("Failed to construct the liveness counterexample (postfix).")
            })?;
            cur_state = n;
            ploc = Some(p);
        }
    }

    fn print_trace(&self, state: u64, tidx: i32, com: &Com) -> VResult<()> {
        let prefix = self.dg.get_path(state, tidx).ok_or_else(|| {
            EvalError::new(format!(
                "Couldn't re-create liveness trace (path) starting at: {} and tidx: {}",
                state, tidx
            ))
        })?;
        let mut cycle = vec![];
        let cur = self.dfs_post_fix(state, tidx, com, &mut cycle)?;
        let mut postfix = self.bfs_post_fix(state, tidx, com, cur)?;
        while let Some((fp, _)) = cycle.pop() {
            if postfix.last() != Some(&fp) {
                postfix.push(fp);
            }
        }
        self.lc.print_lasso(&prefix, postfix, self.oos)
    }
}

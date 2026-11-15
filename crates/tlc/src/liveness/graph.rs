//! The behavior graph (state graph x tableau), kept in memory. Port of
//! `AbstractDiskGraph`, `DiskGraph`, `TableauDiskGraph`, `GraphNode` and the
//! node pointer tables, with Java's insertion orders preserved.

use std::collections::HashMap;

pub const MAX_PTR: i64 = 0x4000000000000000;
pub const MAX_LINK: i64 = 0x7FFFFFFFFFFFFFFF;

pub fn is_file_pointer(l: i64) -> bool {
    l < MAX_PTR
}

#[derive(Clone, Default)]
pub struct GNode {
    pub check_state: Vec<bool>,
    pub succ: Vec<(u64, i32)>,
    /// `alen` bits per transition.
    pub acts: Vec<bool>,
    pub alen: usize,
}

impl GNode {
    pub fn new(alen: usize) -> Self {
        GNode {
            check_state: vec![],
            succ: vec![],
            acts: vec![],
            alen,
        }
    }
    pub fn succ_size(&self) -> usize {
        self.succ.len()
    }
    pub fn set_check_state(&mut self, vals: &[bool]) {
        if self.check_state.len() < vals.len() {
            self.check_state.resize(vals.len(), false);
        }
        for (i, v) in vals.iter().enumerate() {
            if *v {
                self.check_state[i] = true;
            }
        }
    }
    pub fn get_check_state(&self, i: usize) -> bool {
        self.check_state.get(i).copied().unwrap_or(false)
    }
    pub fn trans_exists(&self, fp: u64, tidx: i32) -> bool {
        self.succ.iter().any(|&(f, t)| f == fp && t == tidx)
    }
    pub fn add_transition(&mut self, fp: u64, tidx: i32, acts: Option<&[bool]>) {
        self.succ.push((fp, tidx));
        match acts {
            Some(a) => self.acts.extend_from_slice(&a[..self.alen]),
            None => self.acts.extend(std::iter::repeat_n(false, self.alen)),
        }
    }
    pub fn check_action(&self, i: usize, idx: usize) -> bool {
        self.acts[i * self.alen + idx]
    }
    pub fn check_actions(&self, i: usize, idxs: &[usize]) -> bool {
        idxs.iter().all(|&j| self.acts[i * self.alen + j])
    }
}

#[derive(Default)]
struct StateEntry {
    done: bool,
    tidxs: Vec<i32>,
}

/// In-memory behavior graph. Without a tableau all nodes have tidx -1.
pub struct BGraph {
    pub tableau: bool,
    /// Recorded nodes; `Some(i)` once written (index into `arena`).
    nodes: HashMap<(u64, i32), Option<usize>>,
    pub arena: Vec<GNode>,
    states: HashMap<u64, StateEntry>,
    pub init_nodes: Vec<(u64, i32)>,
    pub alen: usize,
    /// SCC links (`putLink` / `setMaxLink`), reset by `make_node_ptr_tbl`.
    links: HashMap<(u64, i32), i64>,
    /// `sizeAtCheck`: the size when liveness was last checked.
    pub size_at_check: usize,
}

impl BGraph {
    pub fn new(tableau: bool, alen: usize) -> Self {
        BGraph {
            tableau,
            nodes: HashMap::new(),
            arena: vec![],
            states: HashMap::new(),
            init_nodes: vec![],
            alen,
            links: HashMap::new(),
            size_at_check: 0,
        }
    }

    pub fn size(&self) -> usize {
        if self.tableau {
            self.states.len()
        } else {
            self.nodes.len()
        }
    }

    pub fn add_init_node(&mut self, fp: u64, tidx: i32) {
        self.init_nodes.push((fp, tidx));
    }

    /// Node has been recorded (`getPtr != -1`).
    pub fn is_recorded(&self, fp: u64, tidx: i32) -> bool {
        self.nodes.contains_key(&(fp, tidx))
    }

    pub fn is_written(&self, fp: u64, tidx: i32) -> bool {
        matches!(self.nodes.get(&(fp, tidx)), Some(Some(_)))
    }

    /// `getNode(fp, tidx)`: a copy of the written node or a fresh one.
    pub fn get_node(&self, fp: u64, tidx: i32) -> GNode {
        match self.nodes.get(&(fp, tidx)) {
            Some(Some(i)) => self.arena[*i].clone(),
            _ => GNode::new(self.alen),
        }
    }

    pub fn node_ref(&self, fp: u64, tidx: i32) -> Option<&GNode> {
        match self.nodes.get(&(fp, tidx)) {
            Some(Some(i)) => Some(&self.arena[*i]),
            _ => None,
        }
    }

    /// `addNode`: write (or overwrite) a node.
    pub fn add_node(&mut self, fp: u64, tidx: i32, node: GNode) {
        match self.nodes.get(&(fp, tidx)) {
            Some(Some(i)) => self.arena[*i] = node,
            _ => {
                self.arena.push(node);
                let i = self.arena.len() - 1;
                self.nodes.insert((fp, tidx), Some(i));
                if self.tableau {
                    let e = self.states.entry(fp).or_default();
                    if !e.tidxs.contains(&tidx) {
                        e.tidxs.push(tidx);
                    }
                }
            }
        }
    }

    /// `recordNode` (tableau graphs).
    pub fn record_node(&mut self, fp: u64, tidx: i32) {
        self.nodes.entry((fp, tidx)).or_insert(None);
        let e = self.states.entry(fp).or_default();
        if !e.tidxs.contains(&tidx) {
            e.tidxs.push(tidx);
        }
    }

    pub fn is_done(&self, fp: u64) -> bool {
        self.states.get(&fp).map(|e| e.done).unwrap_or(false)
    }

    /// `setDone`; returns the tableau indices recorded for the state so far.
    pub fn set_done(&mut self, fp: u64) -> Vec<i32> {
        let e = self.states.entry(fp).or_default();
        e.done = true;
        e.tidxs.clone()
    }

    // ------------------------------------------------------------ checkpoints

    /// The written nodes `(fp, tidx, arena index)` in the order they were
    /// first written (the order of the node-pointer file `ptrs_N`).
    pub fn written_nodes(&self) -> Vec<(u64, i32, usize)> {
        let mut v: Vec<(u64, i32, usize)> = self
            .nodes
            .iter()
            .filter_map(|(k, i)| i.map(|i| (k.0, k.1, i)))
            .collect();
        v.sort_unstable_by_key(|x| x.2);
        v
    }

    /// `AbstractDiskGraph.recover` (`makeNodePtrTbl` from the node-pointer
    /// file): add the recovered nodes in file order. Java's node-pointer
    /// table then reports a state as done iff the first tableau node
    /// recorded for it has been written (its pointer replaced `UNDONE`).
    pub fn recover_nodes(&mut self, nodes: Vec<(u64, i32, GNode)>) {
        for (fp, tidx, n) in nodes {
            self.add_node(fp, tidx, n);
        }
        if self.tableau {
            let done: Vec<(u64, bool)> = self
                .states
                .iter()
                .map(|(fp, e)| {
                    (
                        *fp,
                        e.tidxs
                            .first()
                            .is_some_and(|t| matches!(self.nodes.get(&(*fp, *t)), Some(Some(_)))),
                    )
                })
                .collect();
            for (fp, d) in done {
                if let Some(e) = self.states.get_mut(&fp) {
                    e.done = d;
                }
            }
        }
    }

    // ------------------------------------------------------------ SCC links

    pub fn make_node_ptr_tbl(&mut self) {
        self.links.clear();
    }

    /// `getLink`: >= 0 and < MAX_PTR for unvisited written nodes, a link
    /// number (>= MAX_PTR) for visited ones, negative otherwise.
    pub fn get_link(&self, fp: u64, tidx: i32) -> i64 {
        if let Some(l) = self.links.get(&(fp, tidx)) {
            return *l;
        }
        match self.nodes.get(&(fp, tidx)) {
            Some(Some(_)) => 0,
            Some(None) => -2,
            None => -1,
        }
    }

    pub fn put_link(&mut self, fp: u64, tidx: i32, link: i64) -> i64 {
        if let Some(l) = self.links.get(&(fp, tidx)) {
            return *l;
        }
        self.links.insert((fp, tidx), link);
        -1
    }

    pub fn set_max_link(&mut self, fp: u64, tidx: i32) {
        self.links.insert((fp, tidx), MAX_LINK);
    }

    // ------------------------------------------------------------ paths

    /// `getPath`: shortest path (BFS) from an initial node to `(fp, tidx)`;
    /// returned in reverse (target first).
    pub fn get_path(&self, fp: u64, tidx: i32) -> Option<Vec<u64>> {
        let key = |f: u64, t: i32| if self.tableau { (f, t) } else { (f, -1) };
        for &(s0, t0) in &self.init_nodes {
            if s0 == fp && (!self.tableau || t0 == tidx) {
                return Some(vec![s0]);
            }
        }
        let mut parent: HashMap<(u64, i32), Option<(u64, i32)>> = HashMap::new();
        let mut queue = std::collections::VecDeque::new();
        for &(s0, t0) in &self.init_nodes {
            let k = key(s0, t0);
            if self.is_written(k.0, k.1) && !parent.contains_key(&k) {
                parent.insert(k, None);
                queue.push_back(k);
            }
        }
        while let Some(cur) = queue.pop_front() {
            let node = self.node_ref(cur.0, cur.1).unwrap();
            for &(ns, nt) in &node.succ {
                let nk = key(ns, nt);
                if nk == cur {
                    continue;
                }
                if ns == fp && (!self.tableau || nt == tidx) {
                    let mut res = vec![ns];
                    let mut c = Some(cur);
                    while let Some(k) = c {
                        res.push(k.0);
                        c = parent[&k];
                    }
                    return Some(res);
                }
                if !self.is_written(nk.0, nk.1) || parent.contains_key(&nk) {
                    continue;
                }
                parent.insert(nk, Some(cur));
                queue.push_back(nk);
            }
        }
        None
    }
}

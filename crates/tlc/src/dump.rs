//! `-dump [dot[,options]] file`: port of `tlc2.util.StateWriter` (every
//! distinct state, in the order TLC finds them) and
//! `tlc2.util.DotStateWriter` (the state graph in GraphViz' dot format),
//! written while model checking (breadth-first search).
//!
//! The dot file ends with the states grouped by level (`{rank = same; ...}`)
//! and, with `colorize`, a legend of the actions; both iterate Java
//! `HashMap`s/`HashSet`s, whose iteration order is emulated
//! ([`JHashSet`]).

use crate::checker::Action;
use crate::compile::Spec;
use crate::value::Value;
use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::sync::Mutex;

/// Parsed `-dump` arguments (`TLC.handleParameters`).
#[derive(Clone, Debug, Default)]
pub struct DumpArgs {
    pub file: String,
    pub dot: bool,
    pub colorize: bool,
    pub action_labels: bool,
    pub snapshot: bool,
    pub constrained: bool,
    pub stuttering: bool,
    pub strict: bool,
}

/// `TLC.getDumpFile`: require the suffix unless already given.
fn with_suffix(file: &str, suffix: &str) -> String {
    if file.ends_with(suffix) {
        file.to_string()
    } else {
        format!("{}{}", file, suffix)
    }
}

impl DumpArgs {
    pub fn plain(file: &str) -> Self {
        DumpArgs {
            file: with_suffix(file, ".dump"),
            ..Default::default()
        }
    }

    pub fn dot(opts: &str, file: &str) -> Self {
        let o = opts.to_lowercase();
        DumpArgs {
            file: with_suffix(file, ".dot"),
            dot: true,
            colorize: o.contains("colorize"),
            action_labels: o.contains("actionlabels"),
            snapshot: o.contains("snapshot"),
            constrained: o.contains("constrained"),
            stuttering: o.contains("stuttering"),
            strict: o.contains("strict"),
        }
    }
}

// ------------------------------------------------------------ Java hashing

/// The iteration order of a `java.util.HashMap`'s keys (`HashSet`): bins in
/// table order, entries of a bin in insertion order; the table doubles when
/// the size exceeds 3/4 of the capacity (or when a bin grows past 8 entries
/// while the table has fewer than 64 bins). Tree bins are not emulated.
pub struct JHashSet<K> {
    bins: Vec<Vec<(u32, K)>>,
    size: usize,
}

impl<K: PartialEq + Clone> JHashSet<K> {
    pub fn new() -> Self {
        JHashSet {
            bins: vec![Vec::new(); 16],
            size: 0,
        }
    }

    /// `HashMap.hash`: the key's `hashCode()` with its high half folded in.
    fn spread(h: i32) -> u32 {
        let h = h as u32;
        h ^ (h >> 16)
    }

    fn resize(&mut self) {
        let n = self.bins.len() * 2;
        let mut bins: Vec<Vec<(u32, K)>> = vec![Vec::new(); n];
        for bin in std::mem::take(&mut self.bins) {
            for (h, k) in bin {
                bins[(h as usize) & (n - 1)].push((h, k));
            }
        }
        self.bins = bins;
    }

    /// `add(k)`; `hash` is `k.hashCode()`. Returns true if `k` was new.
    pub fn insert(&mut self, k: K, hash: i32) -> bool {
        let h = Self::spread(hash);
        let i = (h as usize) & (self.bins.len() - 1);
        if self.bins[i].iter().any(|(hh, kk)| *hh == h && *kk == k) {
            return false;
        }
        let old_len = self.bins[i].len();
        self.bins[i].push((h, k));
        // treeifyBin: a small table is resized instead.
        if old_len >= 8 && self.bins.len() < 64 {
            self.resize();
        }
        self.size += 1;
        if self.size > self.bins.len() * 3 / 4 {
            self.resize();
        }
        true
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        self.bins.iter().flat_map(|b| b.iter().map(|(_, k)| k))
    }

    pub fn len(&self) -> usize {
        self.size
    }

    pub fn is_empty(&self) -> bool {
        self.size == 0
    }
}

impl<K: PartialEq + Clone> Default for JHashSet<K> {
    fn default() -> Self {
        Self::new()
    }
}

/// `Long.hashCode()`.
pub fn long_hash(v: i64) -> i32 {
    (v ^ ((v as u64) >> 32) as i64) as i32
}

/// `String.hashCode()` (over UTF-16 code units).
pub fn string_hash(s: &str) -> i32 {
    let mut h: i32 = 0;
    for c in s.encode_utf16() {
        h = h.wrapping_mul(31).wrapping_add(c as i32);
    }
    h
}

// ------------------------------------------------------------------ writer

const DOT_COLOR_SCHEME: &str = "paired12";

struct Dot {
    colorize: bool,
    action_labels: bool,
    snapshot: bool,
    stuttering: bool,
    /// `strict`: edges already written (`cfp ^ sfp`).
    strict: Option<std::collections::HashSet<i64>>,
    /// `actionToColors`: the keys in Java iteration order, and the colors.
    action_names: JHashSet<String>,
    action_colors: std::collections::HashMap<String, i32>,
    color_gen: i32,
    /// `rankToNodes`: levels (in Java iteration order) -> fingerprints.
    ranks: JHashSet<i32>,
    rank_nodes: std::collections::HashMap<i32, JHashSet<i64>>,
}

struct Writer {
    file: String,
    out: std::io::BufWriter<std::fs::File>,
    /// `StateWriter.stateNum`.
    state_num: u64,
    dot: Option<Dot>,
}

static WRITER: Mutex<Option<Writer>> = Mutex::new(None);
static ON: AtomicBool = AtomicBool::new(false);
/// `allStateWriter.isConstrained()`: a `-dump dot,constrained` writer.
static CONSTRAINED: AtomicBool = AtomicBool::new(false);

/// `IStateWriter.IsSeen`
pub const IS_SEEN: u16 = 1;
/// `IStateWriter.IsNotInModel`
pub const IS_NOT_IN_MODEL: u16 = 1 << 1;

/// Observes `writeState(state, successor, stateFlags, action, pred)`, the
/// writes of states excluded by a constraint or an unsatisfied conjunct
/// (receives `stateFlags`), like a test's `getStateWriter` override.
pub type WriteListener = Arc<dyn Fn(u16) + Send + Sync>;
static LISTENER: Mutex<Option<WriteListener>> = Mutex::new(None);

/// Install (or remove) the [`WriteListener`] of the next `-dump` writer.
pub fn set_write_listener(l: Option<WriteListener>) {
    *LISTENER.lock().unwrap_or_else(|e| e.into_inner()) = l;
}

/// `allStateWriter.isConstrained()`.
#[inline]
pub fn constrained() -> bool {
    CONSTRAINED.load(Ordering::Relaxed)
}

/// Is a state writer active (`-dump`)?
#[inline]
pub fn on() -> bool {
    ON.load(Ordering::Relaxed)
}

/// `new StateWriter(file)` / `new DotStateWriter(file, ...)`. Returns the
/// error message TLC prints for an invalid file name.
pub fn open(args: &DumpArgs) -> Result<(), String> {
    let f = std::fs::File::create(&args.file).map_err(|_| {
        format!(
            "Error: Given file name {} for dumping states invalid.",
            args.file
        )
    })?;
    let mut w = Writer {
        file: args.file.clone(),
        out: std::io::BufWriter::new(f),
        state_num: 1,
        dot: None,
    };
    if args.dot {
        let mut h = String::from("strict digraph DiskGraph {\n");
        h.push_str("node [shape=box,style=rounded]\n");
        if args.colorize {
            h.push_str(&format!("edge [colorscheme=\"{}\"]\n", DOT_COLOR_SCHEME));
        }
        h.push_str("nodesep=0.35;\n");
        h.push_str("subgraph cluster_graph {\n");
        h.push_str("color=\"white\";\n");
        let _ = w.out.write_all(h.as_bytes());
        w.dot = Some(Dot {
            colorize: args.colorize,
            action_labels: args.action_labels,
            snapshot: args.snapshot,
            stuttering: args.stuttering,
            strict: if args.strict {
                Some(Default::default())
            } else {
                None
            },
            action_names: JHashSet::new(),
            action_colors: Default::default(),
            color_gen: 1,
            ranks: JHashSet::new(),
            rank_nodes: Default::default(),
        });
    }
    let _ = w.out.flush();
    *WRITER.lock().unwrap_or_else(|e| e.into_inner()) = Some(w);
    ON.store(true, Ordering::Relaxed);
    CONSTRAINED.store(args.dot && args.constrained, Ordering::Relaxed);
    Ok(())
}

/// `states2dot`: the state as printed, escaped for a dot label.
fn states2dot(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .trim()
        .replace('\n', "\\n")
}

impl Dot {
    fn maintain_ranks(&mut self, level: i32, fp: i64) {
        self.ranks.insert(level, level);
        self.rank_nodes
            .entry(level)
            .or_default()
            .insert(fp, long_hash(fp));
    }

    /// `getActionColor`.
    fn action_color(&mut self, name: &str) -> i32 {
        if let Some(c) = self.action_colors.get(name) {
            return *c;
        }
        self.color_gen += 1;
        self.action_names
            .insert(name.to_string(), string_hash(name));
        self.action_colors.insert(name.to_string(), self.color_gen);
        self.color_gen
    }

    /// What `close()`/`snapshot()` append: the ranks, the legend and the
    /// closing braces.
    fn tail(&self) -> String {
        let mut s = String::new();
        for level in self.ranks.iter() {
            s.push_str("{rank = same; ");
            if let Some(set) = self.rank_nodes.get(level) {
                for fp in set.iter() {
                    s.push_str(&format!("{};", fp));
                }
            }
            s.push_str("}\n");
        }
        s.push_str("}\n");
        if self.colorize && self.action_names.len() > 1 {
            // dotLegend
            s.push_str("subgraph cluster_legend {");
            s.push_str("graph[style=bold];");
            s.push_str("label = \"Next State Actions\" style=\"solid\"\n");
            s.push_str(&format!(
                "node [ labeljust=\"l\",colorscheme=\"{}\",style=filled,shape=record ]\n",
                DOT_COLOR_SCHEME
            ));
            for a in self.action_names.iter() {
                s.push_str(&format!(
                    "{} [label=\"{}\",fillcolor={}]\n",
                    a.replace('!', ":"),
                    a,
                    self.action_colors[a]
                ));
            }
            s.push('}');
        }
        s.push('}');
        s
    }
}

impl Writer {
    /// `DotStateWriter.snapshot()`: a copy of the file, completed.
    fn snapshot(&mut self) {
        let Some(d) = &self.dot else { return };
        if !d.snapshot {
            return;
        }
        let _ = self.out.flush();
        let snap = self.file.replace(".dot", "_snapshot.dot");
        if std::fs::copy(&self.file, &snap).is_ok() {
            if let Ok(mut f) = std::fs::OpenOptions::new().append(true).open(&snap) {
                let _ = f.write_all(d.tail().as_bytes());
            }
        }
    }

    /// `StateWriter.writeState(state)`.
    fn plain(&mut self, spec: &Spec, s: &[Value]) {
        let _ = writeln!(self.out, "State {}:", self.state_num);
        let _ = writeln!(self.out, "{}", crate::checker::state_to_string(spec, s));
        self.state_num += 1;
    }
}

fn with_writer(f: impl FnOnce(&mut Writer)) {
    let mut g = WRITER.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(w) = g.as_mut() {
        f(w);
    }
}

/// `writeState(state)`: an initial state.
#[cold]
#[inline(never)]
pub fn write_init(spec: &Arc<Spec>, s: &[Value], fp: u64, level: u32) {
    with_writer(|w| {
        match &mut w.dot {
            None => w.plain(spec, s),
            Some(d) => {
                let text = crate::checker::state_level_alias_string(spec, s, level as usize);
                let _ = writeln!(
                    w.out,
                    "{} [label=\"{}\",style = filled]",
                    fp as i64,
                    states2dot(&text)
                );
                d.maintain_ranks(level as i32, fp as i64);
            }
        }
        w.snapshot();
    });
}

/// `writeState(cur, succ, seen ? IsSeen : IsUnseen, action)` of the
/// breadth-first search (`Worker.isSeenState`); `level` is `cur`'s.
#[allow(clippy::too_many_arguments)]
#[cold]
#[inline(never)]
pub fn write_edge(
    spec: &Arc<Spec>,
    cur_fp: u64,
    level: u32,
    succ: &[Value],
    succ_fp: u64,
    seen: bool,
    action: Option<&Action>,
) {
    let flags = if seen { IS_SEEN } else { 0 };
    write_state(spec, cur_fp, level, succ, succ_fp, flags, action, None);
}

/// `writeState(cur, succ, IsNotInModel, action, pred)` (`Worker.addElement`
/// for a successor excluded by the constraint `pred`, and
/// `Worker.addUnsatisfiedState`); `pred` is the predicate's location.
/// Only called for a constrained writer ([`constrained`]).
#[allow(clippy::too_many_arguments)]
#[cold]
#[inline(never)]
pub fn write_not_in_model(
    spec: &Arc<Spec>,
    cur_fp: u64,
    level: u32,
    succ: &[Value],
    succ_fp: u64,
    action: Option<&Action>,
    pred: &str,
) {
    let l = LISTENER.lock().unwrap_or_else(|e| e.into_inner()).clone();
    if let Some(l) = l {
        l(IS_NOT_IN_MODEL);
    }
    write_state(
        spec,
        cur_fp,
        level,
        succ,
        succ_fp,
        IS_NOT_IN_MODEL,
        action,
        Some(pred),
    );
}

#[allow(clippy::too_many_arguments)]
fn write_state(
    spec: &Arc<Spec>,
    cur_fp: u64,
    level: u32,
    succ: &[Value],
    succ_fp: u64,
    flags: u16,
    action: Option<&Action>,
    pred: Option<&str>,
) {
    let seen = flags & IS_SEEN != 0;
    with_writer(|w| {
        match &mut w.dot {
            None => {
                if !seen {
                    w.plain(spec, succ);
                }
                return;
            }
            Some(d) => {
                let (cfp, sfp) = (cur_fp as i64, succ_fp as i64);
                if let Some(st) = &mut d.strict {
                    if !st.insert(cfp ^ sfp) {
                        return;
                    }
                }
                let mut line = format!("{} -> {}", cfp, sfp);
                if let Some(a) = action {
                    // dotTransitionLabel
                    let name = a.name.clone().unwrap_or_else(|| "UnnamedAction".into());
                    let color = if d.colorize {
                        d.action_color(&name).to_string()
                    } else {
                        "black".to_string()
                    };
                    let label = if d.action_labels {
                        action_signature(a)
                            .replace('\\', "\\\\")
                            .replace('"', "\\\"")
                            .trim()
                            .to_string()
                    } else {
                        String::new()
                    };
                    // pred == null ? "" : "\n" + pred
                    let pred = pred.map(|p| format!("\n{}", p)).unwrap_or_default();
                    line.push_str(&format!(
                        " [label=\"{}{}\",color=\"{}\",fontcolor=\"{}\"]",
                        label, pred, color, color
                    ));
                }
                line.push_str(";\n");
                if !seen {
                    // label: through a state-level ALIAS; tooltip: the state.
                    let raw = states2dot(&crate::checker::state_to_string(spec, succ));
                    let text = if crate::checker::features().alias.is_some() {
                        states2dot(&crate::checker::state_level_alias_string(
                            spec,
                            succ,
                            level as usize + 1,
                        ))
                    } else {
                        raw.clone()
                    };
                    let fill = if flags & IS_NOT_IN_MODEL != 0 {
                        ",style = filled, fillcolor=lightyellow"
                    } else {
                        ""
                    };
                    line.push_str(&format!(
                        "{} [label=\"{}\",tooltip=\"{}\"{}];\n",
                        sfp, text, raw, fill
                    ));
                }
                let _ = w.out.write_all(line.as_bytes());
                d.maintain_ranks(level as i32, cfp);
            }
        }
        w.snapshot();
    });
}

/// `writeState(cur, cur, IsUnseen, Visualization.STUTTERING)`
/// (`Worker.doNextCheckLiveness`).
#[cold]
#[inline(never)]
pub fn write_stuttering(spec: &Arc<Spec>, cur: &[Value], fp: u64, level: u32) {
    with_writer(|w| {
        match &mut w.dot {
            // StateWriter: the (unseen) "successor" is written again.
            None => w.plain(spec, cur),
            Some(d) => {
                if !d.stuttering {
                    return;
                }
                let f = fp as i64;
                if let Some(st) = &mut d.strict {
                    if !st.insert(0) {
                        return;
                    }
                }
                let _ = writeln!(
                    w.out,
                    "{} -> {} [style=\"dashed\",color=\"lightgray\"];",
                    f, f
                );
                d.maintain_ranks(level as i32, f);
            }
        }
        w.snapshot();
    });
}

/// `Action.getInvocationSignature()`: the name and the parameter values.
fn action_signature(a: &Action) -> String {
    let name = a.name.clone().unwrap_or_else(|| "UnnamedAction".into());
    if a.params.is_empty() {
        return name;
    }
    let ps: Vec<String> = a.params.iter().map(|p| p.to_string()).collect();
    format!("{}({})", name, ps.join(","))
}

/// `IStateWriter.close()`.
pub fn close() {
    ON.store(false, Ordering::Relaxed);
    CONSTRAINED.store(false, Ordering::Relaxed);
    let mut g = WRITER.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(mut w) = g.take() {
        if let Some(d) = &w.dot {
            let t = d.tail();
            let _ = w.out.write_all(t.as_bytes());
        }
        let _ = w.out.flush();
    }
}

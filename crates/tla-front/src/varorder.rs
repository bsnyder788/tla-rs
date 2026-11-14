//! TLC's order of state variables.
//!
//! TLC orders the variables of a spec by `rootModule.getVariableDecls()`,
//! which is the *reverse* of the enumeration order of the root module's
//! `Context` — a `java.util.Hashtable<Object, Pair>` (`Context.table`). That
//! order depends on the hash of every name and on the exact sequence of
//! `put`s into the table (which decides when the table is rehashed). This
//! module replays SANY's insertion sequence into an exact emulation of
//! `java.util.Hashtable` (initial capacity 11, load factor 0.75, rehash to
//! `2n+1` walking old buckets from high to low, insertion at chain heads,
//! `elements()` walking buckets from high to low).
//!
//! Insertion sequence of a module context (SANY `Generator.generateModule`):
//! 1. the global built-in context, duplicated (`Context.duplicate`, which
//!    re-inserts the built-ins newest-first);
//! 2. for each EXTENDS, the extendee's non-LOCAL symbols in their insertion
//!    order (`mergeExtendContext`), skipping names already present;
//! 3. then per unit: VARIABLE/CONSTANT declarations, RECURSIVE declarations,
//!    operator/function definitions, named `I == INSTANCE M` (one `I!op` per
//!    non-local definition/theorem of `M`, then `I`), unnamed `INSTANCE M`
//!    (the non-local definitions/theorems of `M`), named theorems and
//!    assumptions, nested modules (a module-name key).

use crate::ast::*;
use crate::ModuleSet;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The names of `BuiltInOperators.Properties`, in order.
const BUILTIN_NAMES: &[&str] = &[
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
    "=",
    "/=",
    ".",
    "'",
    "\\lnot",
    "\\neg",
    "\\land",
    "\\lor",
    "\\equiv",
    "=>",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "\\subseteq",
    "\\in",
    "\\notin",
    "\\",
    "\\intersect",
    "\\union",
    "\\times",
    "~>",
    "[]",
    "<>",
    "ENABLED",
    "UNCHANGED",
    "\\cdot",
    "-+->",
    "$AngleAct",
    "$BoundedChoose",
    "$BoundedExists",
    "$BoundedForall",
    "$CartesianProd",
    "$Case",
    "$ConjList",
    "$DisjList",
    "$Except",
    "$FcnApply",
    "$FcnConstructor",
    "$IfThenElse",
    "$NonRecursiveFcnSpec",
    "$Pair",
    "$RcdConstructor",
    "$RcdSelect",
    "$RecursiveFcnSpec",
    "$Seq",
    "$SetEnumerate",
    "$SetOfAll",
    "$SetOfFcns",
    "$SetOfRcds",
    "$SF",
    "$SquareAct",
    "$SubsetOf",
    "$TemporalExists",
    "$TemporalForall",
    "$TemporalWhile",
    "$Tuple",
    "$UnboundedChoose",
    "$UnboundedExists",
    "$UnboundedForall",
    "$WF",
    "$Nop",
    "$Qed",
    "$Pfcase",
    "$Have",
    "$Take",
    "$Pick",
    "$Witness",
    "$Suffices",
];

/// `java.lang.String.hashCode()`.
pub fn java_string_hash(s: &str) -> i32 {
    let mut h: i32 = 0;
    for u in s.encode_utf16() {
        h = h.wrapping_mul(31).wrapping_add(u as i32);
    }
    h
}

/// A key of the context table: a symbol name or a module name
/// (`SymbolTable.ModuleName`, same hash, never equal to a symbol name).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Key {
    module: bool,
    name: String,
}

/// Exact emulation of `java.util.Hashtable` (keys only).
pub struct JavaHashtable<K> {
    /// Buckets; each chain is stored head first.
    table: Vec<Vec<(i32, K)>>,
    count: usize,
    threshold: usize,
}

impl<K: PartialEq + Clone> JavaHashtable<K> {
    pub fn new() -> Self {
        JavaHashtable {
            table: vec![Vec::new(); 11],
            count: 0,
            threshold: (11.0f32 * 0.75f32) as usize,
        }
    }

    pub fn contains(&self, hash: i32, key: &K) -> bool {
        let idx = ((hash & 0x7FFF_FFFF) as usize) % self.table.len();
        self.table[idx].iter().any(|(h, k)| *h == hash && k == key)
    }

    /// `put` of a new key (returns false if the key was present).
    pub fn put(&mut self, hash: i32, key: K) -> bool {
        if self.contains(hash, &key) {
            return false;
        }
        if self.count >= self.threshold {
            self.rehash();
        }
        let idx = ((hash & 0x7FFF_FFFF) as usize) % self.table.len();
        self.table[idx].insert(0, (hash, key));
        self.count += 1;
        true
    }

    fn rehash(&mut self) {
        let old = std::mem::take(&mut self.table);
        let new_cap = old.len() * 2 + 1;
        let mut new_map: Vec<Vec<(i32, K)>> = vec![Vec::new(); new_cap];
        for chain in old.into_iter().rev() {
            for (h, k) in chain {
                let idx = ((h & 0x7FFF_FFFF) as usize) % new_cap;
                new_map[idx].insert(0, (h, k));
            }
        }
        self.threshold = (new_cap as f32 * 0.75f32) as usize;
        self.table = new_map;
    }

    /// `elements()` / `keys()` enumeration order.
    pub fn enumerate(&self) -> Vec<K> {
        let mut out = vec![];
        for chain in self.table.iter().rev() {
            for (_, k) in chain {
                out.push(k.clone());
            }
        }
        out
    }
}

impl<K: PartialEq + Clone> Default for JavaHashtable<K> {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Variable,
    Constant,
    /// User-defined operator / function / RECURSIVE declaration.
    Def,
    /// `I == INSTANCE M` (ModuleInstanceKind).
    ModInst,
    /// Named theorem / assumption.
    Thm,
    Module,
}

#[derive(Clone, Debug)]
struct Entry {
    key: Key,
    class: Class,
    local: bool,
    /// Module where the symbol was originally defined.
    origin: String,
}

/// The successful insertions into a module's context, oldest first
/// (excluding the built-ins).
#[derive(Default, Debug)]
struct Ctx {
    seq: Vec<Entry>,
}

impl Ctx {
    fn param_free(&self) -> bool {
        !self
            .seq
            .iter()
            .any(|e| matches!(e.class, Class::Variable | Class::Constant))
    }
}

struct Sim<'a> {
    ms: &'a ModuleSet,
    done: HashMap<String, Rc<Ctx>>,
    in_progress: HashSet<String>,
}

struct Builder {
    ctx: Ctx,
    present: HashSet<Key>,
    module: String,
}

impl Builder {
    fn put(&mut self, name: &str, class: Class, local: bool, origin: &str) {
        let key = Key {
            module: class == Class::Module,
            name: name.to_string(),
        };
        if self.present.insert(key.clone()) {
            self.ctx.seq.push(Entry {
                key,
                class,
                local,
                origin: origin.to_string(),
            });
        }
    }
}

fn builtin_keys() -> HashSet<Key> {
    BUILTIN_NAMES
        .iter()
        .map(|n| Key {
            module: false,
            name: rust_name(n).to_string(),
        })
        .collect()
}

/// SANY built-in names in the Rust AST's spelling (for duplicate detection).
fn rust_name(n: &str) -> &str {
    match n {
        "\\lnot" | "\\neg" => "~",
        "\\land" => "/\\",
        "\\lor" => "\\/",
        "\\equiv" => "<=>",
        "\\times" => "\\X",
        _ => n,
    }
}

impl<'a> Sim<'a> {
    fn ctx_of(&mut self, name: &str) -> Rc<Ctx> {
        if let Some(c) = self.done.get(name) {
            return c.clone();
        }
        if self.in_progress.contains(name) {
            return Rc::new(Ctx::default());
        }
        match self.ms.get_parsed(name) {
            Some(m) => {
                let m = m.clone();
                self.module(&m, builtin_keys())
            }
            None => Rc::new(Ctx::default()),
        }
    }

    fn module(&mut self, m: &Module, present: HashSet<Key>) -> Rc<Ctx> {
        if let Some(c) = self.done.get(&m.name) {
            return c.clone();
        }
        self.in_progress.insert(m.name.clone());
        let mut b = Builder {
            ctx: Ctx::default(),
            present,
            module: m.name.clone(),
        };
        for e in &m.extends {
            let ec = self.ctx_of(e);
            for en in &ec.seq {
                if !en.local {
                    let key = en.key.clone();
                    if b.present.insert(key) {
                        b.ctx.seq.push(en.clone());
                    }
                }
            }
        }
        let me = m.name.clone();
        for u in &m.units {
            match u {
                Unit::Variables(vs) => {
                    for (n, _) in vs {
                        b.put(n, Class::Variable, false, &me);
                    }
                }
                Unit::Constants(cs) => {
                    for d in cs {
                        b.put(&d.name, Class::Constant, false, &me);
                    }
                }
                Unit::Recursive(ds) => {
                    for d in ds {
                        b.put(&d.name, Class::Def, false, &me);
                    }
                }
                Unit::Def(d) => match &d.kind {
                    DefKind::Op { .. } | DefKind::Fun { .. } => {
                        if !d.name.starts_with(crate::selectors::SYNTH_PREFIX) {
                            b.put(&d.name, Class::Def, d.local, &me)
                        }
                    }
                    DefKind::Inst { inst, .. } => {
                        let tc = self.ctx_of(&inst.module);
                        for e in &tc.seq {
                            if !e.local
                                && matches!(e.class, Class::Def | Class::ModInst)
                                && !e.key.module
                            {
                                b.put(
                                    &format!("{}!{}", d.name, e.key.name),
                                    Class::Def,
                                    d.local,
                                    &me,
                                );
                            }
                        }
                        for e in &tc.seq {
                            if !e.local && e.class == Class::Thm {
                                b.put(
                                    &format!("{}!{}", d.name, e.key.name),
                                    Class::Thm,
                                    d.local,
                                    &me,
                                );
                            }
                        }
                        b.put(&d.name, Class::ModInst, d.local, &me);
                    }
                },
                Unit::Instance(i) => {
                    let tc = self.ctx_of(&i.module);
                    let pf = tc.param_free();
                    for e in &tc.seq {
                        if !e.local && e.class == Class::Def && !e.key.module {
                            let origin = e.origin.clone();
                            b.put(&e.key.name, Class::Def, i.local, &origin);
                        }
                    }
                    for e in &tc.seq {
                        if !e.local && e.class == Class::Thm {
                            let orig_pf = self
                                .done
                                .get(&e.origin)
                                .map(|c| c.param_free())
                                .unwrap_or(true);
                            if !pf && orig_pf && !i.local {
                                continue;
                            }
                            let origin = e.origin.clone();
                            b.put(&e.key.name, Class::Thm, i.local, &origin);
                        }
                    }
                }
                Unit::Assume(Some(n), ..) | Unit::Theorem(Some(n), _) => {
                    b.put(n, Class::Thm, false, &me)
                }
                Unit::TheoremFull(t) => {
                    if let Some(n) = &t.name {
                        b.put(n, Class::Thm, false, &me);
                    }
                }
                Unit::Module(inner) => {
                    let p = b.present.clone();
                    self.module(inner, p);
                    b.put(&inner.name, Class::Module, false, &me);
                }
                _ => {}
            }
        }
        let _ = &b.module;
        self.in_progress.remove(&m.name);
        let c = Rc::new(b.ctx);
        self.done.insert(m.name.clone(), c.clone());
        c
    }
}

/// The state variables of the root module in TLC's order
/// (`rootModule.getVariableDecls()`).
pub fn java_variable_order(ms: &ModuleSet) -> Vec<String> {
    let mut sim = Sim {
        ms,
        done: HashMap::new(),
        in_progress: HashSet::new(),
    };
    let root = match ms.get_parsed(&ms.root) {
        Some(r) => r.clone(),
        None => return vec![],
    };
    let ctx = sim.module(&root, builtin_keys());
    // Replay into the emulated Hashtable: first the duplicated global
    // context (newest built-in first), then the module's insertions.
    let mut ht: JavaHashtable<(Key, bool)> = JavaHashtable::new();
    for n in BUILTIN_NAMES.iter().rev() {
        ht.put(
            java_string_hash(n),
            (
                Key {
                    module: false,
                    name: n.to_string(),
                },
                false,
            ),
        );
    }
    for e in &ctx.seq {
        let name = crate::parser::sany_canonical(&e.key.name);
        ht.put(
            java_string_hash(name),
            (
                Key {
                    module: e.key.module,
                    name: name.to_string(),
                },
                e.class == Class::Variable,
            ),
        );
    }
    let mut vars: Vec<String> = ht
        .enumerate()
        .into_iter()
        .filter(|(_, v)| *v)
        .map(|(k, _)| k.name)
        .collect();
    vars.reverse();
    vars
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_hash() {
        assert_eq!(java_string_hash("x"), 120);
        assert_eq!(java_string_hash("hello"), 99162322);
    }

    #[test]
    fn lead_example() {
        let m = crate::parse_source(
            "---- MODULE T ----\nVARIABLES x, b, aa, zz, m\n====",
            "T.tla",
        )
        .unwrap();
        let ms = crate::load_from(m, vec![]).unwrap();
        assert_eq!(java_variable_order(&ms), vec!["aa", "zz", "b", "m", "x"]);
    }
}

//! Tableau construction (port of `TBPar`, `TBParVec`, `TBTriple`,
//! `TBGraphNode`, `TBGraph`), following Manna & Pnueli's particle tableau.

use super::expr::*;
use crate::compile::Spec;
use crate::ec;
use crate::value::{VResult, Value};
use std::sync::Arc;

pub type Par = Vec<P>;

fn member(par: &Par, e: &P) -> bool {
    par.iter().any(|x| e.equals(x))
}

fn contains(a: &Par, b: &Par) -> bool {
    b.iter().all(|x| member(a, x))
}

pub fn par_equals(a: &Par, b: &Par) -> bool {
    contains(a, b) && contains(b, a)
}

fn append(p: &Par, e: P) -> Par {
    let mut r = p.clone();
    r.push(e);
    r
}

struct Triple {
    a: P,
    b: P,
    c: P,
}

fn is_locally_consistent(p: &Par) -> bool {
    let mut pos: Par = vec![];
    let mut negs: Par = vec![];
    for ln in p {
        match &**ln {
            LE::State(_) | LE::Bool(_) => pos.push(ln.clone()),
            LE::Neg(b) => {
                if matches!(&**b, LE::State(_) | LE::Bool(_)) {
                    negs.push(b.clone());
                }
            }
            _ => {}
        }
    }
    !pos.iter().any(|x| member(&negs, x))
}

fn positive_closure(p: &Par) -> VResult<Par> {
    let mut tps: Par = p.clone();
    let mut result: Par = vec![];
    while let Some(ln) = tps.pop() {
        match &*ln {
            LE::Neg(b) => tps.push(b.clone()),
            LE::Next(b) => {
                result.push(ln.clone());
                tps.push(b.clone());
            }
            LE::Even(b) | LE::All(b) => {
                result.push(ln.clone());
                result.push(next(ln.clone()));
                tps.push(b.clone());
            }
            LE::Conj(v) | LE::Disj(v) => {
                for x in v {
                    tps.push(x.clone());
                }
                result.push(ln.clone());
            }
            LE::State(_) | LE::Bool(_) => result.push(ln.clone()),
            LE::Action(_) => return Err(live_err(ec::TLC_LIVE_ENCOUNTERED_ACTIONS, vec![])),
        }
    }
    Ok(result)
}

fn alpha_triples(p: &Par) -> Vec<Triple> {
    let mut ts = vec![];
    for ln in p {
        match &**ln {
            LE::All(b) => ts.push(Triple {
                a: ln.clone(),
                b: b.clone(),
                c: next(ln.clone()),
            }),
            LE::Conj(v) => ts.push(Triple {
                a: ln.clone(),
                b: v[0].clone(),
                c: v[1].clone(),
            }),
            _ => {}
        }
    }
    ts
}

fn beta_triples(p: &Par) -> Vec<Triple> {
    let mut ts = vec![];
    for ln in p {
        match &**ln {
            LE::Even(b) => ts.push(Triple {
                a: ln.clone(),
                b: b.clone(),
                c: next(ln.clone()),
            }),
            LE::Disj(v) => ts.push(Triple {
                a: ln.clone(),
                b: v[0].clone(),
                c: v[1].clone(),
            }),
            _ => {}
        }
    }
    ts
}

fn union(a: Vec<Par>, b: Vec<Par>) -> Vec<Par> {
    let mut res = vec![];
    for p in a {
        if !b.iter().any(|q| par_equals(&p, q)) {
            res.push(p);
        }
    }
    res.extend(b);
    res
}

pub fn particle_closure(p: &Par) -> VResult<Vec<Par>> {
    let pc = positive_closure(p)?;
    let alphas = alpha_triples(&pc);
    let betas = beta_triples(&pc);
    Ok(closure(p, &alphas, &betas))
}

fn closure(terms: &Par, alphas: &[Triple], betas: &[Triple]) -> Vec<Par> {
    if !is_locally_consistent(terms) {
        return vec![];
    }
    let mut terms1 = terms.clone();
    let mut appended = false;
    let mut i = 0;
    while i < terms1.len() {
        let ln = terms1[i].clone();
        let (k1, k2) = match &*ln {
            LE::All(b) => (Some(b.clone()), Some(next(ln.clone()))),
            LE::Conj(v) => (Some(v[0].clone()), Some(v[1].clone())),
            _ => (None, None),
        };
        if let (Some(k1), Some(k2)) = (k1, k2) {
            if member(&terms1, &k1) {
                if !member(&terms1, &k2) {
                    terms1 = append(&terms1, k2);
                    appended = true;
                }
            } else if member(&terms1, &k2) {
                terms1 = append(&terms1, k1);
                appended = true;
            } else {
                terms1.push(k1);
                terms1.push(k2);
                appended = true;
            }
        }
        i += 1;
    }
    loop {
        let mut done = true;
        for a in alphas {
            if member(&terms1, &a.b) && member(&terms1, &a.c) && !member(&terms1, &a.a) {
                terms1.push(a.a.clone());
                done = false;
            }
        }
        if done {
            break;
        }
    }
    // Java mutates `terms` in place when nothing was appended above, in which
    // case the size comparison below is false.
    if appended && terms1.len() > terms.len() && !is_locally_consistent(&terms1) {
        return vec![];
    }
    closure_beta(&terms1, alphas, betas)
}

fn closure_beta(terms: &Par, alphas: &[Triple], betas: &[Triple]) -> Vec<Par> {
    for ln in terms {
        let (k1, k2) = match &**ln {
            LE::Even(b) => (Some(b.clone()), Some(next(ln.clone()))),
            LE::Disj(v) => (Some(v[0].clone()), Some(v[1].clone())),
            _ => (None, None),
        };
        if let (Some(k1), Some(k2)) = (k1, k2) {
            if !member(terms, &k1) && !member(terms, &k2) {
                let ps1 = closure(&append(terms, k1), alphas, betas);
                let ps2 = closure(&append(terms, k2), alphas, betas);
                return union(ps1, ps2);
            }
        }
    }
    for b in betas {
        if (member(terms, &b.b) || member(terms, &b.c)) && !member(terms, &b.a) {
            return closure(&append(terms, b.a.clone()), alphas, betas);
        }
    }
    vec![terms.clone()]
}

fn implied_successors(p: &Par) -> Par {
    p.iter()
        .filter_map(|ln| {
            if let LE::Next(b) = &**ln {
                Some(b.clone())
            } else {
                None
            }
        })
        .collect()
}

/// `TBPar.isFulfilling`.
pub fn is_fulfilling(p: &Par, promise: &P) -> bool {
    let body = match &**promise {
        LE::Even(b) => b,
        _ => return true,
    };
    !member(p, promise) || member(p, body)
}

pub struct TNode {
    pub par: Par,
    pub nexts: Vec<usize>,
    pub state_preds: Vec<P>,
}

impl TNode {
    fn new(par: Par) -> Self {
        let state_preds = par.iter().filter(|x| x.level() <= 1).cloned().collect();
        TNode {
            par,
            nexts: vec![],
            state_preds,
        }
    }

    pub fn is_consistent(&self, spec: &Arc<Spec>, s: &[Value]) -> VResult<bool> {
        for p in &self.state_preds {
            if !eval_le(spec, p, s, None)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

pub struct Tableau {
    pub tf: P,
    pub nodes: Vec<TNode>,
    pub init_cnt: usize,
}

impl Tableau {
    pub fn new(tf: P) -> VResult<Self> {
        let pars = particle_closure(&vec![tf.clone()])?;
        let mut nodes: Vec<TNode> = pars.into_iter().map(TNode::new).collect();
        let init_cnt = nodes.len();
        let mut i = 0;
        while i < nodes.len() {
            let imps = implied_successors(&nodes[i].par);
            let succs = particle_closure(&imps)?;
            for par in succs {
                let idx = match nodes.iter().position(|n| par_equals(&par, &n.par)) {
                    Some(k) => k,
                    None => {
                        nodes.push(TNode::new(par));
                        nodes.len() - 1
                    }
                };
                nodes[i].nexts.push(idx);
            }
            i += 1;
        }
        Ok(Tableau {
            tf,
            nodes,
            init_cnt,
        })
    }

    pub fn is_accepting(&self, i: usize) -> bool {
        let n = &self.nodes[i];
        n.par.is_empty() && n.nexts.len() == 1 && n.nexts[0] == i
    }
}

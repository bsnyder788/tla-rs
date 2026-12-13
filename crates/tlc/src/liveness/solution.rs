//! `Liveness.processLiveness`: turns fairness conditions and temporal
//! properties into a list of `OrderOfSolution`s (one per tableau).

use super::astlive::AstToLive;
use super::expr::*;
use super::tableau::Tableau;
use crate::compile::Spec;
use crate::ec;
use crate::eval::Env;
use crate::ir::IrRef;
use crate::value::{VResult, Value};
use std::sync::Arc;

/// A temporal formula with its evaluation context and (config) name.
#[derive(Clone)]
pub struct TemporalPred {
    pub name: String,
    /// The PROPERTY (or INVARIANT) of the configuration it comes from:
    /// `Action.getName()` of `new Action(.., configName)` (`TLCGet("spec")`),
    /// where `name` is what error messages print.
    pub cname: String,
    pub ir: IrRef,
    pub env: Env,
}

pub struct Pem {
    pub ea_action: Vec<usize>,
    pub ae_state: Vec<usize>,
    pub ae_action: Vec<usize>,
}

impl Pem {
    pub fn is_empty(&self) -> bool {
        self.ea_action.is_empty() && self.ae_state.is_empty() && self.ae_action.is_empty()
    }
}

pub struct OrderOfSolution {
    pub tableau: Option<Tableau>,
    pub promises: Vec<P>,
    pub contains_box_in_promise: bool,
    pub check_state: Vec<P>,
    pub check_action: Vec<P>,
    pub pems: Vec<Pem>,
}

impl OrderOfSolution {
    pub fn check_state(&self, spec: &Arc<Spec>, s: &[Value]) -> VResult<Vec<bool>> {
        self.check_state
            .iter()
            .map(|e| eval_le(spec, e, s, None))
            .collect()
    }
    pub fn check_action(&self, spec: &Arc<Spec>, s0: &[Value], s1: &[Value]) -> VResult<Vec<bool>> {
        self.check_action
            .iter()
            .map(|e| eval_le(spec, e, s0, Some(s1)))
            .collect()
    }
    pub fn check_action_into(
        &self,
        spec: &Arc<Spec>,
        s0: &[Value],
        s1: &[Value],
        out: &mut Vec<bool>,
    ) -> VResult<()> {
        for e in &self.check_action {
            out.push(eval_le(spec, e, s0, Some(s1))?);
        }
        Ok(())
    }
    pub fn has_empty_pem(&self) -> bool {
        self.pems.iter().any(|p| p.is_empty())
    }
    pub fn has_empty_pem_and_box_free_promises(&self) -> bool {
        !self.contains_box_in_promise && self.pems.iter().all(|p| p.is_empty())
    }
}

#[derive(Default)]
struct OSExprPem {
    ea_action: Vec<P>,
    ae_state: Vec<P>,
    ae_action: Vec<P>,
    tfs: Vec<P>,
}

impl OSExprPem {
    fn to_tfs(&self) -> Option<P> {
        match self.tfs.len() {
            0 => None,
            1 => Some(self.tfs[0].clone()),
            _ => {
                let mut v = vec![];
                for t in &self.tfs {
                    add_conj(&mut v, t);
                }
                Some(mk(LE::Conj(v)))
            }
        }
    }
}

fn classify(ln: &P, pem: &mut OSExprPem) -> VResult<()> {
    match &**ln {
        LE::Even(b) => {
            if let LE::All(b2) = &**b {
                if b2.level() < 3 {
                    pem.ea_action.push(b2.clone());
                    return Ok(());
                }
            }
        }
        LE::All(b) => {
            if let LE::Even(b2) = &**b {
                let level = b2.level();
                if level <= 1 {
                    pem.ae_state.push(b2.clone());
                    return Ok(());
                }
                if level == 2 {
                    pem.ae_action.push(b2.clone());
                    return Ok(());
                }
            }
        }
        _ => {}
    }
    if ln.contain_action() {
        return Err(live_err(ec::TLC_LIVE_WRONG_FORMULA_FORMAT, vec![]));
    }
    pem.tfs.push(ln.clone());
    Ok(())
}

fn add_to_bin(checks: &[P], bin: &mut Vec<P>) -> Vec<usize> {
    let mut idx = vec![];
    for c in checks {
        let i = match bin.iter().position(|x| c.equals(x)) {
            Some(i) => i,
            None => {
                bin.push(c.clone());
                bin.len() - 1
            }
        };
        idx.push(i);
    }
    idx
}

/// `Liveness.parseLiveness`: `livespec /\ ~livecheck`, or None.
fn parse_liveness(
    a2l: &mut AstToLive,
    fairs: &[TemporalPred],
    checks: &[TemporalPred],
) -> VResult<Option<P>> {
    let mut lnc: Vec<P> = vec![];
    for f in fairs {
        let ln = a2l.convert(&f.ir, &f.env)?;
        add_conj(&mut lnc, &ln);
    }
    if checks.is_empty() {
        if fairs.is_empty() {
            return Ok(None);
        }
    } else if checks.len() == 1 {
        let ln = a2l.convert(&checks[0].ir, &checks[0].env)?;
        if lnc.is_empty() {
            return Ok(Some(neg(ln)));
        }
        add_conj(&mut lnc, &neg(ln));
    } else {
        let mut lnd = vec![];
        for c in checks {
            let ln = a2l.convert(&c.ir, &c.env)?;
            add_disj(&mut lnd, &neg(ln));
        }
        let d = mk(LE::Disj(lnd));
        if lnc.is_empty() {
            return Ok(Some(d));
        }
        add_conj(&mut lnc, &d);
    }
    Ok(Some(mk(LE::Conj(lnc))))
}

/// `Liveness.processLiveness` (without its final TLC_LIVE_IMPLIED message:
/// `None` if Java returns before it, an empty order of solutions for a
/// formula that simplifies to FALSE, e.g. `<>[]TRUE => TRUE`).
pub fn process_liveness(
    spec: &Arc<Spec>,
    fairs: &[TemporalPred],
    checks: &[TemporalPred],
) -> VResult<Option<Vec<OrderOfSolution>>> {
    let mut a2l = AstToLive::new(spec);
    let lexpr = match parse_liveness(&mut a2l, fairs, checks)? {
        None => return Ok(None),
        Some(l) => l,
    };
    lexpr.tag_expr(1);
    let lexpr = to_dnf(&simplify(&push_neg(&lexpr, false)))?;
    if let LE::Bool(false) = &*lexpr {
        return Ok(None);
    }
    let dnf: Vec<P> = match &*lexpr {
        LE::Disj(v) => v.clone(),
        _ => vec![lexpr.clone()],
    };
    let mut pems = vec![];
    let mut tfs: Vec<Option<P>> = vec![];
    for d in &dnf {
        let ln = flatten_single_junctions(d);
        let mut pem = OSExprPem::default();
        if let LE::Conj(v) = &*ln {
            for x in v {
                classify(x, &mut pem)?;
            }
        } else {
            classify(&ln, &mut pem)?;
        }
        tfs.push(pem.to_tfs());
        pems.push(pem);
    }
    // Group disjuncts with syntactically equal temporal formulas.
    let mut tfbin: Vec<Option<P>> = vec![];
    let mut pembin: Vec<Vec<usize>> = vec![];
    for (i, tf) in tfs.iter().enumerate() {
        let found = tfbin.iter().position(|t0| match (tf, t0) {
            (None, None) => true,
            (Some(a), Some(b)) => a.equals(b),
            _ => false,
        });
        let f = match found {
            Some(f) => f,
            None => {
                tfbin.push(tf.clone());
                pembin.push(vec![]);
                tfbin.len() - 1
            }
        };
        pembin[f].push(i);
    }
    let mut oss = vec![];
    for (i, tf) in tfbin.iter().enumerate() {
        let (tableau, promises) = match tf {
            None => (None, vec![]),
            Some(tf) => {
                let tf1 = make_binary(tf)?;
                let tb = Tableau::new(tf1.clone())?;
                let mut promises = vec![];
                extract_promises(&tf1, &mut promises);
                (Some(tb), promises)
            }
        };
        let contains_box_in_promise = promises.iter().any(|p| match &**p {
            LE::Even(b) => contains_box(b),
            _ => false,
        });
        let mut state_bin = vec![];
        let mut action_bin = vec![];
        let mut ps = vec![];
        for &j in &pembin[i] {
            let pem = &pems[j];
            let ae_action = add_to_bin(&pem.ae_action, &mut action_bin);
            let ae_state = add_to_bin(&pem.ae_state, &mut state_bin);
            let ea_action = add_to_bin(&pem.ea_action, &mut action_bin);
            ps.push(Pem {
                ea_action,
                ae_state,
                ae_action,
            });
        }
        oss.push(OrderOfSolution {
            tableau,
            promises,
            contains_box_in_promise,
            check_state: state_bin,
            check_action: action_bin,
            pems: ps,
        });
    }
    Ok(Some(oss))
}

/// Rebuild the liveness expression of a property (for post-hoc attribution).
pub fn property_expr(spec: &Arc<Spec>, p: &TemporalPred) -> VResult<P> {
    let mut a2l = AstToLive::new(spec);
    a2l.convert(&p.ir, &p.env)
}

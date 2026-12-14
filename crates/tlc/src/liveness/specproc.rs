//! Classification of the SPECIFICATION / INIT / NEXT / INVARIANT / PROPERTY
//! entries of the configuration (port of `SpecProcessor.processConfig`,
//! `processConfigSpec`, `processConfigProps`, `processConfigInvariants`).

use super::level::Leveler;
use super::solution::TemporalPred;
use crate::checker::location;
use crate::compile::Spec;
use crate::ec;
use crate::eval::{eval, Ctx, Env, StateView};
use crate::ir::*;
use crate::mp;
use crate::value::Value;
use std::sync::Arc;

/// A configuration name resolved by the compiler.
#[derive(Clone)]
pub enum NameRef {
    Ir(IrRef),
    Undefined,
    Error(String),
}

pub struct ConfigNames {
    pub spec: Option<(String, NameRef)>,
    pub init: Option<(String, NameRef)>,
    pub next: Option<(String, NameRef)>,
    pub invariants: Vec<(String, NameRef)>,
    pub properties: Vec<(String, NameRef)>,
    /// Declaration locations of variables (`OpDeclNode.toString`-like).
    pub var_locs: std::collections::HashMap<String, String>,
}

#[derive(Default)]
pub struct Processed {
    pub init_preds: Vec<(IrRef, Env)>,
    pub next: Option<(IrRef, Env)>,
    /// The next-state relation was found inside the body of an operator of an
    /// INSTANCE with substitutions: Java's action is the `SubstInNode`
    /// itself, without a name (`new Action(.., subst, con, null)`), located
    /// at the outermost INSTANCE.
    pub next_in_subst: Option<(tla_front::ast::Span, u32)>,
    /// Fairness conditions of the behavior spec (`tool.getTemporals`).
    pub temporals: Vec<TemporalPred>,
    temporal_is_prop: Vec<bool>,
    pub invariants: Vec<TemporalPred>,
    pub implied_inits: Vec<TemporalPred>,
    pub implied_actions: Vec<TemporalPred>,
    pub implied_temporals: Vec<TemporalPred>,
    /// The predicates that come from properties (by IR node), with the
    /// location of the outermost SubstInNode (the INSTANCE) if the property
    /// is inside the body of an operator of an INSTANCE with substitutions
    /// (`Specs.addSubsts`).
    pub prop_preds: std::collections::HashMap<usize, Option<(tla_front::ast::Span, u32)>>,
    /// The location of the last initial predicate if it is a conjunct inside
    /// the body of an operator of an INSTANCE with substitutions: Java wraps
    /// it in a SubstInNode (`Specs.addSubsts`) located at the outermost
    /// INSTANCE (the location of the simulator's initial-state action).
    pub init_subst_loc: Option<(tla_front::ast::Span, u32)>,
}

pub type PErr = (i32, Vec<String>);

fn perr(code: i32, params: &[&str]) -> PErr {
    (code, params.iter().map(|s| s.to_string()).collect())
}

pub fn op_location(spec: &Spec, id: OpId) -> String {
    let op = &spec.ops[id];
    let s = op.span;
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        s.line,
        s.col,
        s.end_line,
        s.end_col.saturating_sub(1),
        spec.module_names
            .get(op.module as usize)
            .map(|s| s.as_str())
            .unwrap_or("?")
    )
}

/// What a configuration name refers to.
enum Def {
    /// A user-defined operator (OpDefNode) with its arity.
    Op(OpId, usize),
    /// A (constant) value.
    Val(Value),
    /// Some other expression.
    Expr(IrRef),
}

struct Proc<'a> {
    spec: &'a Arc<Spec>,
    var_locs: &'a std::collections::HashMap<String, String>,
    /// SANY's `getLevel`.
    lv: Leveler<'a>,
    /// TLC's `getLevelBound`.
    lvb: Leveler<'a>,
    props: Vec<String>,
    out: Processed,
    /// processConfigProps' `subs` is non-empty: the property is inside the
    /// body of an operator defined in an INSTANCE with substitutions.
    in_subs: bool,
    /// The INSTANCE of the outermost SubstInNode entered (see `in_subs`).
    subst_loc: Option<(tla_front::ast::Span, u32)>,
    /// Depth of instance operators (with substitutions) entered while the
    /// behavior spec is processed.
    spec_subs: usize,
    /// The INSTANCE of the outermost such operator (see `spec_subs`).
    spec_subst_loc: Option<(tla_front::ast::Span, u32)>,
    /// While properties are processed: the names of the operator parameters
    /// bound in the current environment, by slot position from the bottom
    /// (`None`: no parameter, or unknown). processConfigProps names a
    /// property after the formal parameter an operator argument is applied
    /// through (`opNode.getName()` of `def_arg(..)`).
    pnames: Vec<Option<String>>,
    /// Number of instance-parameter slots of the module context whose
    /// definition body is being processed (`nargs - own_params` of the
    /// operator): calls written there pass them through first, so a call's
    /// arity for TLC is `args.len() - prefix` (`IM(y)!Spec` has arity 1 in
    /// the root module, a reference to `Init` inside `IM` has arity 0).
    prefix: usize,
    /// The subscript of the next-state relation reached a cyclic
    /// redefinition (see [`IrKind::StackOverflow`]).
    overflow: std::cell::Cell<bool>,
}

impl<'a> Proc<'a> {
    fn ctx0(&self) -> Ctx<'a> {
        Ctx::new(self.spec, StateView::None, StateView::None)
    }

    /// Resolve an IR compiled from a bare name; constant-level zero-arity
    /// definitions are evaluated (Java's `processConstantDefns`).
    fn def_of(&mut self, ir: &IrRef) -> Def {
        match &ir.kind {
            IrKind::Lit(v) => Def::Val(v.clone()),
            IrKind::Call(id, args) if args.is_empty() => {
                let op = &self.spec.ops[*id];
                if op.own_params == 0 && op.body.is_some() && self.lvb.op_level(*id, vec![]) == 0 {
                    let ctx = self.ctx0();
                    if let Ok(v) = eval(&ctx, ir, &Env::empty()) {
                        return Def::Val(v);
                    }
                }
                Def::Op(*id, op.own_params)
            }
            IrKind::OpRef(id) => Def::Op(*id, self.spec.ops[*id].own_params),
            _ => Def::Expr(ir.clone()),
        }
    }

    fn level(&mut self, ir: &IrRef, env: &Env) -> u8 {
        self.lvb.level(ir, env)
    }

    // ------------------------------------------------------------ invariants

    fn invariants(&mut self, invs: &[(String, NameRef)]) -> Result<(), PErr> {
        for (name, r) in invs {
            let ir = match r {
                NameRef::Ir(ir) => ir.clone(),
                NameRef::Undefined => {
                    return Err(perr(
                        ec::TLC_CONFIG_SPECIFIED_NOT_DEFINED,
                        &["invariant", name],
                    ))
                }
                NameRef::Error(m) => return Err(crate::compile::general_error(m.clone())),
            };
            match self.def_of(&ir) {
                Def::Op(id, arity) => {
                    if arity != 0 {
                        return Err(perr(
                            ec::TLC_CONFIG_ID_REQUIRES_NO_ARG,
                            &["invariant", name],
                        ));
                    }
                    if self.lv.op_level(id, vec![]) >= 2 {
                        return Err(perr(
                            ec::TLC_INVARIANT_VIOLATED_LEVEL,
                            &[&self.spec.ops[id].name],
                        ));
                    }
                    // Tool.getInvariants: the Action is the definition's body.
                    let ir = self.spec.ops[id].body.clone().unwrap_or(ir);
                    self.out.invariants.push(TemporalPred {
                        name: name.clone(),
                        cname: name.clone(),
                        ir,
                        env: Env::empty(),
                    });
                }
                Def::Val(Value::Bool(true)) => {
                    let _ = mp::print_warning(
                        ec::TLC_INVARIANT_CONSTANT_LEVEL,
                        &[name.clone(), "TRUE".into()],
                    );
                }
                Def::Val(v) => {
                    return Err(perr(
                        ec::TLC_CONFIG_ID_HAS_VALUE,
                        &["invariant", name, &crate::value::ppr(&v)],
                    ));
                }
                Def::Expr(e) => {
                    if self.level(&e, &Env::empty()) >= 2 {
                        return Err(perr(ec::TLC_INVARIANT_VIOLATED_LEVEL, &[name]));
                    }
                    self.out.invariants.push(TemporalPred {
                        name: name.clone(),
                        cname: name.clone(),
                        ir: e,
                        env: Env::empty(),
                    });
                }
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------ spec

    fn spec_formula(&mut self, ir: &IrRef, env: &Env, stack: &mut Vec<String>) -> Result<(), PErr> {
        use IrKind::*;
        match &ir.kind {
            Let(defs, body) => {
                let e2 = crate::eval::push_let_nocache(env, defs);
                return self.spec_formula(body, &e2, stack);
            }
            Local(k) => {
                if let Some((b, e)) = expand_let(self.spec, env, *k, &[]) {
                    return self.spec_formula(&b, &e, stack);
                }
            }
            CallLocal(k, args) => {
                if let Some((b, e)) = expand_let(self.spec, env, *k, args) {
                    return self.spec_formula(&b, &e, stack);
                }
            }
            Call(id, args) => {
                let op = &self.spec.ops[*id];
                if args.is_empty() {
                    let name = op.name.clone();
                    if let Some(body) = op.body.clone() {
                        let l = self.lvb.op_level(*id, vec![]);
                        if l == 1 {
                            self.out.init_subst_loc = None;
                            self.out.init_preds.push((ir.clone(), env.clone()));
                            return Ok(());
                        }
                        if l == 0 {
                            let ctx = self.ctx0();
                            match eval(&ctx, ir, &Env::empty()) {
                                Ok(Value::Bool(true)) => return Ok(()),
                                Ok(Value::Bool(false)) => {
                                    return Err(perr(ec::TLC_CONFIG_SPEC_IS_TRIVIAL, &[&name]));
                                }
                                Ok(v) => {
                                    return Err(perr(
                                        ec::TLC_CONFIG_OP_IS_EQUAL,
                                        &[&name, &crate::value::ppr(&v), "spec"],
                                    ))
                                }
                                Err(_) => {}
                            }
                        }
                        let inst = self.enter_spec_inst(*id);
                        stack.push(name);
                        let saved = std::mem::replace(&mut self.prefix, 0);
                        let r = self.spec_formula(&body, &Env::empty(), stack);
                        self.prefix = saved;
                        self.leave_spec_inst(inst);
                        stack.pop();
                        return r;
                    }
                } else if let (Some(body), true) = (
                    op.body.clone(),
                    args.len() <= self.prefix || self.spec_subs == 0,
                ) {
                    // Parameterized operators (also `IM(y)!Spec` of a
                    // parameterized INSTANCE) are inlined only outside a
                    // SubstInNode (`subs.isEmpty()`); a definition of the
                    // current instance (only the passed-through instance
                    // parameters) is a zero-arity reference for TLC.
                    let e2 = bind_lazy(args, env);
                    let name = op.name.clone();
                    let inst = self.enter_spec_inst(*id);
                    stack.push(name);
                    let saved = std::mem::replace(&mut self.prefix, op.nargs - op.own_params);
                    let r = self.spec_formula(&body, &e2, stack);
                    self.prefix = saved;
                    self.leave_spec_inst(inst);
                    stack.pop();
                    return r;
                }
            }
            TemporalExists(..) | TemporalForall(..) => {
                return Err(perr(
                    ec::TLC_SPECIFICATION_FEATURES_TEMPORAL_QUANTIFIER,
                    &[],
                ));
            }
            Var(i) => {
                // A zero-arity symbol whose value is not an operator definition.
                let name = self.spec.vars[*i].to_string();
                let loc = self
                    .var_locs
                    .get(&name)
                    .cloned()
                    .unwrap_or_else(|| location(self.spec, ir));
                return Err(perr(ec::TLC_CONFIG_OP_IS_EQUAL, &[&name, &loc, "spec"]));
            }
            And(items) => {
                for i in items {
                    let mut st2 = stack.clone();
                    self.spec_formula(i, env, &mut st2)?;
                }
                return Ok(());
            }
            Always(arg) => {
                if let BoxAction(a, v) = &arg.kind {
                    self.check_subscript(v, env)?;
                    if self.out.next.is_some() {
                        return Err(perr(ec::TLC_CANT_HANDLE_TOO_MANY_NEXT_STATE_RELS, &[]));
                    }
                    self.out.next = Some((a.clone(), env.clone()));
                    self.out.next_in_subst = if self.spec_subs > 0 {
                        self.spec_subst_loc
                    } else {
                        None
                    };
                    return Ok(());
                }
                if self.lv.level(arg, env) <= 1 {
                    return Err(perr(
                        ec::TLC_LIVE_CANNOT_HANDLE_FORMULA,
                        &[&location(self.spec, arg)],
                    ));
                }
                self.push_temporal(ir, env, stack);
                return Ok(());
            }
            _ => {}
        }
        let level = self.level(ir, env);
        if level <= 1 {
            self.out.init_subst_loc = if self.spec_subs > 0 {
                self.spec_subst_loc
            } else {
                None
            };
            self.out.init_preds.push((ir.clone(), env.clone()));
        } else if level == 3 {
            self.push_temporal(ir, env, stack);
        } else {
            return Err(perr(
                ec::TLC_CANT_HANDLE_CONJUNCT,
                &[&location(self.spec, ir)],
            ));
        }
        Ok(())
    }

    /// Enter the body of operator `id` of the behavior spec (a SubstInNode
    /// if it is defined in an INSTANCE with substitutions).
    fn enter_spec_inst(&mut self, id: OpId) -> bool {
        let inst = self.spec.ops[id]
            .inst_action
            .as_ref()
            .map(|(_, sp, m)| (*sp, *m));
        if inst.is_some() {
            if self.spec_subs == 0 {
                self.spec_subst_loc = inst;
            }
            self.spec_subs += 1;
        }
        inst.is_some()
    }

    fn leave_spec_inst(&mut self, inst: bool) {
        if inst {
            self.spec_subs -= 1;
        }
    }

    fn push_temporal(&mut self, ir: &IrRef, env: &Env, stack: &[String]) {
        let is_prop = stack.iter().any(|n| self.props.contains(n));
        self.out.temporals.push(TemporalPred {
            name: location(self.spec, ir),
            cname: String::new(),
            ir: ir.clone(),
            env: env.clone(),
        });
        self.out.temporal_is_prop.push(is_prop);
    }

    /// Warn if the subscript of `[][Next]_v` does not contain all variables.
    fn check_subscript(&mut self, sub: &IrRef, env: &Env) -> Result<(), PErr> {
        let mut vars = vec![];
        let mut ok = true;
        self.collect_vars(sub, env, &mut vars, &mut ok, 0);
        if self.overflow.get() {
            return Err(perr(ec::SYSTEM_STACK_OVERFLOW, &[]));
        }
        if !ok {
            let _ = mp::print_warning(ec::TLC_COULD_NOT_DETERMINE_SUBSCRIPT, &[]);
            return Ok(());
        }
        for (i, v) in self.spec.vars.iter().enumerate() {
            if !vars.contains(&i) {
                let _ = mp::print_warning(ec::TLC_SUBSCRIPT_CONTAIN_NO_STATE_VAR, &[v.to_string()]);
            }
        }
        Ok(())
    }

    fn collect_vars(&self, e: &IrRef, env: &Env, out: &mut Vec<usize>, ok: &mut bool, depth: u32) {
        if depth > 64 {
            return;
        }
        match &e.kind {
            IrKind::Var(i) => out.push(*i),
            IrKind::Tuple(items) => {
                for i in items {
                    self.collect_vars(i, env, out, ok, depth + 1);
                }
            }
            // A constant definition evaluated at startup
            // (processConstantDefns): lookup yields its value, which the
            // SubscriptCollector ignores ("overridden operators etc").
            IrKind::Call(id, args) if args.is_empty() && self.spec.ops[*id].constant => {}
            IrKind::Call(id, args) => {
                if let Some(b) = &self.spec.ops[*id].body {
                    let ctx = self.ctx0();
                    if let Ok(e2) = crate::eval::bind_args_nocache(&ctx, args, env) {
                        self.collect_vars(b, &e2, out, ok, depth + 1);
                    }
                }
            }
            IrKind::Local(k) => {
                if !env.is_empty() {
                    match env.resolved(*k) {
                        crate::eval::SlotRef::Thunk(t) => {
                            self.collect_vars(&t.ir, &t.env, out, ok, depth + 1)
                        }
                        // A component bound to a value (e.g. an instance
                        // parameter): Java's SubscriptCollector gives up.
                        crate::eval::SlotRef::Val(_) => *ok = false,
                        _ => {}
                    }
                }
            }
            IrKind::SubstRef(_, inner) => self.collect_vars(inner, env, out, ok, depth + 1),
            IrKind::Let(defs, b) => self.collect_vars(
                b,
                &crate::eval::push_let_nocache(env, defs),
                out,
                ok,
                depth + 1,
            ),
            IrKind::Lit(_) => *ok = false,
            // The SubscriptCollector recurses through the cyclic
            // redefinition until a StackOverflowError, which is no Exception
            // it catches.
            IrKind::StackOverflow(_) => self.overflow.set(true),
            _ => {}
        }
    }

    // ------------------------------------------------------------ properties

    /// [`Self::props`] on an operator body; `inst` if the operator is defined
    /// in an INSTANCE with substitutions (its body is a SubstInNode).
    fn props_in(
        &mut self,
        inst: Option<(tla_front::ast::Span, u32)>,
        name: &str,
        cname: &str,
        ir: &IrRef,
        env: &Env,
    ) -> Result<(), PErr> {
        let saved = (self.in_subs, self.subst_loc);
        if inst.is_some() && !self.in_subs {
            self.subst_loc = inst;
        }
        self.in_subs |= inst.is_some();
        let r = self.props(name, cname, ir, env);
        (self.in_subs, self.subst_loc) = saved;
        r
    }

    /// Remember a property's predicate and its SubstInNode (`prop_preds`).
    fn note_subst(&mut self, ir: &IrRef) {
        let l = if self.in_subs { self.subst_loc } else { None };
        self.out
            .prop_preds
            .insert(Arc::as_ptr(ir) as *const u8 as usize, l);
    }

    fn props(&mut self, name: &str, cname: &str, ir: &IrRef, env: &Env) -> Result<(), PErr> {
        use IrKind::*;
        match &ir.kind {
            Let(defs, body) => {
                let e2 = crate::eval::push_let_nocache(env, defs);
                return self.props(name, cname, body, &e2);
            }
            Local(k) => {
                if let Some((b, e)) = expand_let(self.spec, env, *k, &[]) {
                    // A LET definition is an OpDefNode (named after it); a
                    // parameter bound to an argument is a LazyValue (the
                    // name stays).
                    let n = match env.try_slot(*k) {
                        Some(crate::eval::SlotRef::Let(defs, j, _)) => defs[j].name.clone(),
                        _ => name.to_string(),
                    };
                    let names = self.names_after(env, *k, &[], &e);
                    return self.with_pnames(names, |p| p.props(&n, cname, &b, &e));
                }
            }
            CallLocal(k, args) => {
                if let Some((b, e)) = expand_let(self.spec, env, *k, args) {
                    // Java's lookup yields the OpDefNode of the LET
                    // definition, or the one the parameter is bound to:
                    // the property is named after the name applied.
                    let (n, params) = match env.try_slot(*k) {
                        Some(crate::eval::SlotRef::Let(defs, j, _)) => {
                            (defs[j].name.clone(), defs[j].params.clone())
                        }
                        Some(crate::eval::SlotRef::Thunk(t)) => {
                            let params = match &t.ir.kind {
                                OpRef(id) => self.spec.ops[*id].params.clone(),
                                _ => vec![],
                            };
                            let n = self.slot_name(env, *k).unwrap_or_else(|| name.to_string());
                            (n, params)
                        }
                        _ => (name.to_string(), vec![]),
                    };
                    let names = self.names_after(env, *k, &params, &e);
                    return self.with_pnames(names, |p| p.props(&n, cname, &b, &e));
                }
            }
            Call(id, args) => {
                let op = &self.spec.ops[*id];
                // A subexpression name (`Thm!:`, ...) is no definition: TLC
                // processes the selected expression (OPCODE_nop).
                let synth = op.name.contains(tla_front::selectors::SYNTH_PREFIX);
                let opname = if synth {
                    name.to_string()
                } else {
                    op.name.clone()
                };
                if args.is_empty() {
                    if let Some(body) = op.body.clone() {
                        if self.lvb.op_level(*id, vec![]) == 0 && !synth {
                            let ctx = self.ctx0();
                            match eval(&ctx, ir, &Env::empty()) {
                                Ok(Value::Bool(true)) => return Ok(()),
                                Ok(Value::Bool(false)) => {
                                    return Err(perr(ec::TLC_CONFIG_SPEC_IS_TRIVIAL, &[&opname]));
                                }
                                Ok(v) => {
                                    return Err(perr(
                                        ec::TLC_CONFIG_OP_IS_EQUAL,
                                        &[&opname, &crate::value::ppr(&v), "property"],
                                    ))
                                }
                                Err(_) => {}
                            }
                        }
                        let inst = op.inst_action.as_ref().map(|(_, sp, m)| (*sp, *m));
                        let saved = std::mem::replace(&mut self.prefix, 0);
                        let r = self.with_pnames(vec![], |p| {
                            p.props_in(inst, &opname, cname, &body, &Env::empty())
                        });
                        self.prefix = saved;
                        return r;
                    }
                } else if let (Some(body), 0, true) = (
                    op.body.clone(),
                    op.own_params,
                    args.len() <= self.prefix || !self.in_subs,
                ) {
                    // Only the parameters of a parameterized INSTANCE
                    // (`P(n) == INSTANCE M`): `P(3)!Op` applies the Op of M
                    // (the parameters are bound by the SubstInNode's
                    // context), inlined outside a SubstInNode; a definition
                    // of the current instance is a zero-arity reference.
                    let inst = op.inst_action.as_ref().map(|(_, sp, m)| (*sp, *m));
                    let e2 = bind_lazy(args, env);
                    let saved = std::mem::replace(&mut self.prefix, op.nargs);
                    let r =
                        self.with_pnames(vec![], |p| p.props_in(inst, &opname, cname, &body, &e2));
                    self.prefix = saved;
                    return r;
                } else if let (Some(body), false) = (op.body.clone(), self.in_subs) {
                    // Parameterized operators are inlined only outside a
                    // SubstInNode (`subs.isEmpty()`).
                    let inst = op.inst_action.as_ref().map(|(_, sp, m)| (*sp, *m));
                    let e2 = bind_lazy(args, env);
                    let names = param_names(args.len(), &op.params);
                    let saved = std::mem::replace(&mut self.prefix, op.nargs - op.own_params);
                    let r =
                        self.with_pnames(names, |p| p.props_in(inst, &opname, cname, &body, &e2));
                    self.prefix = saved;
                    return r;
                }
            }
            Forall(bounds, body) => {
                let ctx = self.ctx0();
                let mut envs = vec![];
                // opDefEvaluator.contexts(pred1, c): Ordering.UNDEFINED.
                let r = crate::eval::for_each_binding_undefined(&ctx, bounds, env, &mut |e| {
                    envs.push(e.clone());
                    Ok(true)
                });
                if let Err(e) = &r {
                    // Only a TLCRuntimeException is ignored here.
                    if !e.is_stateful() {
                        return Err((
                            ec::GENERAL,
                            vec![crate::mp::ec_general_msg(
                                "",
                                e.exception_class(),
                                Some(&crate::checker::error_text(e)),
                            )],
                        ));
                    }
                }
                if r.is_ok() {
                    if envs.is_empty() {
                        return Err(perr(ec::TLC_LIVE_FORMULA_TAUTOLOGY, &[]));
                    }
                    // processConfigProps(expr.toString(), ...)
                    let bname = location(self.spec, body);
                    for e in envs {
                        self.props(&bname, cname, body, &e)?;
                    }
                    return Ok(());
                }
            }
            And(items) => {
                // processConfigProps(conj.toString(), ...): a conjunct is
                // named by its location.
                for i in items {
                    let n = location(self.spec, i);
                    self.props(&n, cname, i, env)?;
                }
                return Ok(());
            }
            Always(arg) => {
                self.note_subst(arg);
                if let BoxAction(..) = &arg.kind {
                    self.out.implied_actions.push(TemporalPred {
                        name: name.into(),
                        cname: cname.into(),
                        ir: arg.clone(),
                        env: env.clone(),
                    });
                } else if self.level(arg, env) < 2 {
                    let n = match &arg.kind {
                        Call(id, a) if a.is_empty() => self.spec.ops[*id].name.clone(),
                        _ => name.to_string(),
                    };
                    self.out.invariants.push(TemporalPred {
                        name: n,
                        cname: cname.into(),
                        ir: arg.clone(),
                        env: env.clone(),
                    });
                } else {
                    self.out.implied_temporals.push(TemporalPred {
                        name: cname.into(),
                        cname: cname.into(),
                        ir: ir.clone(),
                        env: env.clone(),
                    });
                }
                return Ok(());
            }
            _ => {}
        }
        let level = self.level(ir, env);
        if level <= 1 {
            self.note_subst(ir);
            self.out.implied_inits.push(TemporalPred {
                name: name.into(),
                cname: cname.into(),
                ir: ir.clone(),
                env: env.clone(),
            });
        } else if level == 3 {
            self.out.implied_temporals.push(TemporalPred {
                name: cname.into(),
                cname: cname.into(),
                ir: ir.clone(),
                env: env.clone(),
            });
        } else {
            let loc = location(self.spec, ir);
            let code = match &ir.kind {
                BoxAction(..) => ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL_SQUARE_A_SUB_V,
                AngleAction(..) => ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL_ANGLE_A_SUB_V,
                _ => ec::TLC_CONFIG_PROPERTY_ACTION_LEVEL,
            };
            return Err(perr(code, &[name, &loc]));
        }
        Ok(())
    }
}

impl Proc<'_> {
    fn with_pnames<R>(&mut self, names: Vec<Option<String>>, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::replace(&mut self.pnames, names);
        let r = f(self);
        self.pnames = saved;
        r
    }

    /// The name of the operator parameter in slot `k` of `env`, if known.
    fn slot_name(&self, env: &Env, k: usize) -> Option<String> {
        let pos = env_len(env).checked_sub(k + 1)?;
        self.pnames.get(pos).cloned().flatten()
    }

    /// `pnames` for the environment `e` that [`expand_let`] built for slot
    /// `k` of `env` (with an operator of parameters `params`).
    fn names_after(&self, env: &Env, k: usize, params: &[String], e: &Env) -> Vec<Option<String>> {
        let n = env_len(e);
        match env.try_slot(k) {
            Some(crate::eval::SlotRef::Let(..)) => {
                // `e` extends a prefix of `env` by the arguments.
                let keep = n - params.len().min(n);
                let mut v: Vec<Option<String>> = self.pnames.iter().take(keep).cloned().collect();
                v.resize(keep, None);
                v.extend(param_names(n - keep, params));
                v
            }
            Some(crate::eval::SlotRef::Thunk(t)) if matches!(t.ir.kind, IrKind::OpRef(_)) => {
                param_names(n, params)
            }
            // The environment of an argument (unknown names).
            _ => vec![],
        }
    }
}

fn env_len(env: &Env) -> usize {
    let mut n = 0;
    while env.try_slot(n).is_some() {
        n += 1;
    }
    n
}

/// Names of `n` argument slots whose last ones are the operator's own
/// parameters `params` (the first ones are instance parameters).
fn param_names(n: usize, params: &[String]) -> Vec<Option<String>> {
    let own = params.len().min(n);
    let mut v = vec![None; n - own];
    v.extend(params[params.len() - own..].iter().cloned().map(Some));
    v
}

/// Bind operator arguments lazily (all non-literal arguments become thunks,
/// including operator arguments so that they can be expanded later).
fn bind_lazy(args: &[IrRef], env: &Env) -> Env {
    let mut out = Env::empty();
    for a in args {
        out = match &a.kind {
            IrKind::Lit(v) => out.push(v.clone()),
            _ => out.push_slot(crate::eval::nocache_thunk(a, env)),
        };
    }
    out
}

/// Expand a reference to a LET-defined operator or an operator parameter
/// (`CallLocal(k, args)` or a zero-arity `Local(k)`) into its body and
/// environment, with the arguments bound lazily (Java's `getOpContext`).
fn expand_let(spec: &Spec, env: &Env, k: usize, args: &[IrRef]) -> Option<(IrRef, Env)> {
    match env.try_slot(k)? {
        crate::eval::SlotRef::Let(defs, j, _) => {
            let d = &defs[j];
            if d.fcn.is_some() || d.arity != args.len() {
                return None;
            }
            let n = defs.len();
            let mut e = env.drop_n(k - (n - 1 - j));
            for a in args {
                e = e.push_slot(crate::eval::nocache_thunk(a, env));
            }
            Some((d.body.clone(), e))
        }
        crate::eval::SlotRef::Thunk(t) => {
            if args.is_empty()
                && !matches!(
                    t.ir.kind,
                    IrKind::OpRef(_) | IrKind::Lambda(..) | IrKind::LocalOpRef(_)
                )
            {
                return Some((t.ir.clone(), t.env.clone()));
            }
            match &t.ir.kind {
                IrKind::OpRef(id) => {
                    let op = &spec.ops[*id];
                    if op.own_params != args.len() || op.nargs != args.len() {
                        return None;
                    }
                    Some((op.body.clone()?, bind_lazy(args, env)))
                }
                IrKind::Lambda(n, body) if *n == args.len() => {
                    let mut e = t.env.clone();
                    for a in args {
                        e = e.push_slot(crate::eval::nocache_thunk(a, env));
                    }
                    Some((body.clone(), e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve(r: &NameRef, what: &str, name: &str) -> Result<IrRef, PErr> {
    match r {
        NameRef::Ir(ir) => Ok(ir.clone()),
        NameRef::Undefined => Err(perr(ec::TLC_CONFIG_SPECIFIED_NOT_DEFINED, &[what, name])),
        NameRef::Error(m) => Err(crate::compile::general_error(m.clone())),
    }
}

/// `SpecProcessor.processConfig` (the parts concerning the behavior spec,
/// invariants and properties).
pub fn process(spec: &Arc<Spec>, names: &ConfigNames) -> Result<Processed, PErr> {
    let props: Vec<String> = names.properties.iter().map(|(n, _)| n.clone()).collect();
    let mut p = Proc {
        spec,
        var_locs: &names.var_locs,
        lv: Leveler::new(spec),
        lvb: Leveler::new_bound(spec),
        props,
        out: Processed::default(),
        in_subs: false,
        subst_loc: None,
        spec_subs: 0,
        spec_subst_loc: None,
        pnames: vec![],
        prefix: 0,
        overflow: Default::default(),
    };
    p.invariants(&names.invariants)?;

    let mut spec_def: Option<OpId> = None;
    if let Some((sname, r)) = &names.spec {
        if names.init.is_some() || names.next.is_some() {
            return Err(perr(ec::TLC_CONFIG_NOT_BOTH_SPEC_AND_INIT, &[]));
        }
        let ir = resolve(r, "name", sname)?;
        match p.def_of(&ir) {
            Def::Op(id, arity) => {
                if arity != 0 {
                    return Err(perr(ec::TLC_CONFIG_ID_REQUIRES_NO_ARG, &[sname]));
                }
                spec_def = Some(id);
                let body = spec.ops[id].body.clone();
                if let Some(b) = body {
                    let mut stack = vec![];
                    let inst = p.enter_spec_inst(id);
                    p.spec_formula(&b, &Env::empty(), &mut stack)?;
                    p.leave_spec_inst(inst);
                }
            }
            Def::Val(v) => {
                return Err(perr(
                    ec::TLC_CONFIG_ID_HAS_VALUE,
                    &["value", sname, &crate::value::ppr(&v)],
                ));
            }
            Def::Expr(e) => {
                let mut stack = vec![];
                p.spec_formula(&e, &Env::empty(), &mut stack)?;
            }
        }
    } else {
        if let Some((n, r)) = &names.init {
            let ir = resolve(r, "initial predicate", n)?;
            match p.def_of(&ir) {
                Def::Op(_, arity) if arity != 0 => {
                    return Err(perr(
                        ec::TLC_CONFIG_ID_REQUIRES_NO_ARG,
                        &["initial predicate", n],
                    ))
                }
                Def::Val(_) => {
                    return Err(perr(
                        ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT,
                        &["initial predicate", n],
                    ))
                }
                _ => {
                    p.out.init_subst_loc = None;
                    p.out.init_preds.push((ir, Env::empty()))
                }
            }
        }
        if let Some((n, r)) = &names.next {
            let ir = resolve(r, "next state action", n)?;
            match p.def_of(&ir) {
                Def::Op(_, arity) if arity != 0 => {
                    return Err(perr(
                        ec::TLC_CONFIG_ID_REQUIRES_NO_ARG,
                        &["next state action", n],
                    ))
                }
                Def::Val(_) => {
                    return Err(perr(
                        ec::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT,
                        &["next state action", n],
                    ))
                }
                _ => p.out.next = Some((ir, Env::empty())),
            }
        }
    }

    for (pname, r) in &names.properties {
        let ir = resolve(r, "property", pname)?;
        match p.def_of(&ir) {
            Def::Op(id, arity) => {
                if arity != 0 {
                    return Err(perr(ec::TLC_CONFIG_ID_REQUIRES_NO_ARG, &[pname]));
                }
                if p.lv.op_level(id, vec![]) == 1 {
                    let _ = mp::print_warning(
                        ec::TLC_LIVE_FORMULA_STATE_LEVEL,
                        std::slice::from_ref(pname),
                    );
                }
                if let Some(b) = spec.ops[id].body.clone() {
                    p.props(pname, pname, &b, &Env::empty())?;
                }
            }
            Def::Val(Value::Bool(true)) => {}
            Def::Val(v) => {
                return Err(perr(
                    ec::TLC_CONFIG_ID_HAS_VALUE,
                    &["property", pname, &crate::value::ppr(&v)],
                ));
            }
            Def::Expr(e) => p.props(pname, pname, &e, &Env::empty())?,
        }
    }

    let o = &p.out;
    if o.init_preds.is_empty()
        && (!o.implied_inits.is_empty()
            || !o.implied_actions.is_empty()
            || !spec.vars.is_empty()
            || !o.invariants.is_empty()
            || !o.implied_temporals.is_empty())
    {
        return Err(perr(ec::TLC_CONFIG_MISSING_INIT, &[]));
    }
    if o.next.is_none()
        && (!o.implied_actions.is_empty()
            || !o.invariants.is_empty()
            || !o.implied_temporals.is_empty())
    {
        return Err(perr(ec::TLC_CONFIG_MISSING_NEXT, &[]));
    }

    if let (Some((sname, _)), Some(sid)) = (&names.spec, spec_def) {
        if names.properties.len() == 1
            && !o.temporals.is_empty()
            && o.temporal_is_prop.iter().all(|x| *x)
        {
            let live = &names.properties[0].0;
            if let Some(&lid) = spec.root_ops.get(live) {
                let _ = mp::print_warning(
                    ec::TLC_LIVE_FORMULA_AND_FAIRNESS_TAUTOLOGY,
                    &[
                        live.clone(),
                        op_location(spec, lid),
                        sname.clone(),
                        op_location(spec, sid),
                    ],
                );
            }
        }
    }
    Ok(p.out)
}

//! Semantic processing of a lone operator definition or expression (SANY's
//! `Generator.processOperator` / `Generator.generateExpression` on a syntax
//! tree parsed with `TLAplusParser.OperatorOrFunctionDefinition()` /
//! `Expression()`, as in `IncrementalSemanticParseTests`).
//!
//! The fragment is parsed on its own ([`crate::parser`]'s fragment
//! parsers, so locations are those of the fragment), put into an otherwise
//! empty module and generated and level-checked with SANY's generator; the
//! modules it instantiates (`TLAplusParser.dependencies()`) are resolved
//! among the bundled standard modules and the given directories, like the
//! `ExternalModuleTable` the Java tests fill. The results describe the
//! generated semantic nodes.

use crate::ast::{DefKind, Expr, Module, OpDef, Span, Unit};
use crate::generator::Analyzer;
use crate::level::{Lit, NK};
use crate::semantic::Errors;
use std::path::PathBuf;
use std::rc::Rc;

/// A generated semantic node (the parts the incremental tests inspect).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemNode {
    /// The Java class of the node (`NumeralNode`, `LetInNode`, `OpApplNode`,
    /// `OpDefNode`, ...).
    pub class: &'static str,
    /// An id identifying the node within one [`Generated`] result.
    pub id: usize,
    /// `getName()` of symbol nodes.
    pub name: String,
    /// `getLevel()`
    pub level: u8,
    /// `getTreeNode().getLocation()`: (line, col, end line, end col).
    pub span: (u32, u32, u32, u32),
}

/// The SANY location (`getLocation()`: line, col, end line, end col, all
/// inclusive) of a syntax node with span `s` (whose end column is
/// exclusive).
pub fn location_of(s: Span) -> (u32, u32, u32, u32) {
    (s.line, s.col, s.end_line, s.end_col.saturating_sub(1))
}

/// The result of generating a fragment.
pub struct Generated {
    /// The semantic errors and warnings (generation and level checking).
    pub errors: Errors,
    /// The node generated for the fragment (`processOperator`'s `OpDefNode`
    /// or `generateExpression`'s `ExprNode`).
    pub result: SemNode,
    /// The file modules of the `ExternalModuleTable` (resolved dependencies).
    pub modules: Vec<String>,
    nodes: Vec<NodeInfo>,
    op_defs: Vec<(String, String, usize)>,
}

#[derive(Clone, Debug)]
struct NodeInfo {
    node: SemNode,
    arity: i32,
    in_recursive: bool,
    body: Option<usize>,
    operator: Option<usize>,
    source: Option<usize>,
    numeral: Option<String>,
}

impl Generated {
    fn info(&self, n: &SemNode) -> &NodeInfo {
        &self.nodes[n.id]
    }
    /// `OpDefNode.getArity()`
    pub fn arity(&self, n: &SemNode) -> i32 {
        self.info(n).arity
    }
    /// `OpDefNode.getInRecursive()`
    pub fn in_recursive(&self, n: &SemNode) -> bool {
        self.info(n).in_recursive
    }
    /// `OpDefNode.getBody()` / `LetInNode.getBody()`
    pub fn body(&self, n: &SemNode) -> Option<SemNode> {
        self.info(n).body.map(|b| self.nodes[b].node.clone())
    }
    /// `OpApplNode.getOperator()`
    pub fn operator(&self, n: &SemNode) -> Option<SemNode> {
        self.info(n).operator.map(|b| self.nodes[b].node.clone())
    }
    /// `OpDefNode.getSource()`: the definition an instantiated definition
    /// comes from (the node itself otherwise).
    pub fn source(&self, n: &SemNode) -> Option<SemNode> {
        self.info(n).source.map(|b| self.nodes[b].node.clone())
    }
    /// `ExternalModuleTable.getModuleNode(module).getOpDef(name)`
    pub fn module_op_def(&self, module: &str, name: &str) -> Option<SemNode> {
        self.op_defs
            .iter()
            .find(|(m, n, _)| m == module && n == name)
            .map(|(_, _, i)| self.nodes[*i].node.clone())
    }
    /// `NumeralNode.useVal()`: the value fits in a Java `int`.
    pub fn use_val(&self, n: &SemNode) -> Option<bool> {
        self.info(n).numeral.as_ref().map(|v| fits_int(v))
    }
    /// `NumeralNode.bigVal()` (decimal), `None` if `useVal()`.
    pub fn big_val(&self, n: &SemNode) -> Option<String> {
        let v = self.info(n).numeral.as_ref()?;
        (!fits_int(v)).then(|| v.clone())
    }
}

fn fits_int(decimal: &str) -> bool {
    let d = decimal.trim_start_matches('0');
    d.len() < 10 || (d.len() == 10 && d <= "2147483647")
}

/// `TLAplusParser.dependencies()` of a fragment: the modules its INSTANCEs
/// (and EXTENDS) name.
pub fn dependencies_of_expression(src: &str) -> Result<Vec<String>, crate::FrontError> {
    let e = crate::parser::parse_expression_fragment(src).map_err(front_error)?;
    let m = wrap(expr_def(e));
    Ok(crate::module_dependencies(&m))
}

/// `Generator.processOperator(OperatorOrFunctionDefinition())`.
pub fn process_operator(
    src: &str,
    search_path: &[PathBuf],
) -> Result<Generated, crate::FrontError> {
    let d = crate::parser::parse_definition_fragment(src).map_err(front_error)?;
    let name = d.name.clone();
    generate(wrap(d), search_path, |a, m| {
        a.g.mods[m]
            .op_defs
            .iter()
            .copied()
            .find(|&i| *a.g.nodes[i].name == *name)
    })
}

/// `Generator.generateExpression(Expression(), new ModuleNode(...))`.
pub fn generate_expression(
    src: &str,
    search_path: &[PathBuf],
) -> Result<Generated, crate::FrontError> {
    let e = crate::parser::parse_expression_fragment(src).map_err(front_error)?;
    generate(wrap(expr_def(e)), search_path, |a, m| {
        let d = a.g.mods[m]
            .op_defs
            .iter()
            .copied()
            .find(|&i| &*a.g.nodes[i].name == EXPR_DEF)?;
        match &a.g.nodes[d].kind {
            NK::OpDef(od) => od.body,
            _ => None,
        }
    })
}

/// The definition carrying an expression fragment in the synthetic module.
const EXPR_DEF: &str = "__expression";
/// The synthetic module holding the fragment (Java: `new ModuleNode(null, ...)`).
const MODULE: &str = "__Incremental";

fn front_error(e: crate::parser::ParseError) -> crate::FrontError {
    crate::FrontError {
        file: String::new(),
        msg: e.msg,
        line: e.line,
        col: e.col,
        sany_report: None,
        sany_fatal: None,
    }
}

fn expr_def(e: Expr) -> OpDef {
    OpDef {
        name: EXPR_DEF.to_string(),
        kind: DefKind::Op {
            params: vec![],
            body: e.clone(),
        },
        local: false,
        span: e.span,
    }
}

fn wrap(d: OpDef) -> Module {
    Module {
        name: MODULE.to_string(),
        extends: vec![],
        span: Span::default(),
        units: vec![Unit::Def(Rc::new(d))],
        file: Rc::from(""),
        let_recursive: vec![],
    }
}

fn generate(
    root: Module,
    search_path: &[PathBuf],
    find: impl Fn(&Analyzer, usize) -> Option<usize>,
) -> Result<Generated, crate::FrontError> {
    let ms = crate::load_from(root, search_path.to_vec())?;
    let mut a = Analyzer::new(&ms);
    a.generate_all();
    let mut errors = Errors::new();
    for m in a.errors.messages() {
        errors.add(m.code, Some(&m.location), m.message.clone());
    }
    for (m, _) in &a.level_msgs {
        errors.add(m.code, Some(&m.location), m.message.clone());
    }
    let root_mod =
        a.g.mods
            .iter()
            .position(|m| m.name == MODULE)
            .expect("the fragment's module was generated");
    let result = find(&a, root_mod).expect("the fragment was generated");
    let g = &a.g;
    let class = |id: usize| -> &'static str {
        match &g.nodes[id].kind {
            NK::Null => "OpApplNode",
            NK::Decl(_) => "OpDeclNode",
            NK::FormalParam => "FormalParamNode",
            NK::OpDef(_) => "OpDefNode",
            NK::ThmDef(_) => "ThmOrAssumpDefNode",
            NK::OpAppl(_) => "OpApplNode",
            NK::OpArg { .. } => "OpArgNode",
            NK::LetIn { .. } => "LetInNode",
            NK::Label(_) => "LabelNode",
            NK::SubstIn { ap: false, .. } => "SubstInNode",
            NK::SubstIn { ap: true, .. } => "APSubstInNode",
            NK::At { .. } => "AtNode",
            NK::Numeral => "NumeralNode",
            NK::Str => "StringNode",
            NK::Decimal => "DecimalNode",
            NK::AssumeProve(_) => "AssumeProveNode",
            NK::NewSymb { .. } => "NewSymbNode",
            NK::Theorem { .. } => "TheoremNode",
            NK::Assume { .. } => "AssumeNode",
            NK::Instance { .. } => "InstanceNode",
            NK::UseOrHide { .. } => "UseOrHideNode",
            NK::DefStep { .. } => "DefStepNode",
            NK::LeafProof { .. } => "LeafProofNode",
            NK::NonLeafProof { .. } => "NonLeafProofNode",
            NK::ModuleRef(_) => "ModuleNode",
        }
    };
    let span = |id: usize| -> (u32, u32, u32, u32) {
        // "line L, col C to line L2, col C2 of module M"
        let nums: Vec<u32> = g.nodes[id]
            .loc
            .split(|c: char| !c.is_ascii_digit())
            .filter(|x| !x.is_empty())
            .filter_map(|x| x.parse().ok())
            .collect();
        match nums[..] {
            [a, b, c, d, ..] => (a, b, c, d),
            _ => (0, 0, 0, 0),
        }
    };
    let nodes: Vec<NodeInfo> = (0..g.nodes.len())
        .map(|id| {
            let n = &g.nodes[id];
            let (arity, in_recursive, body, source) = match &n.kind {
                NK::OpDef(d) => (
                    n.arity,
                    d.in_recursive,
                    d.body,
                    Some(d.source.unwrap_or(id)),
                ),
                NK::LetIn { body, .. } => (n.arity, false, Some(*body), None),
                _ => (n.arity, false, None, None),
            };
            NodeInfo {
                node: SemNode {
                    class: class(id),
                    id,
                    name: n.name.to_string(),
                    level: n.ld.level,
                    span: span(id),
                },
                arity,
                in_recursive,
                body,
                operator: match &n.kind {
                    NK::OpAppl(d) => Some(d.op),
                    _ => None,
                },
                source,
                numeral: match g.x.lits.get(&id) {
                    Some(Lit::Num(v)) => Some(v.clone()),
                    _ => None,
                },
            }
        })
        .collect();
    let mut op_defs = vec![];
    for m in &g.mods {
        for &d in &m.op_defs {
            op_defs.push((m.name.clone(), g.nodes[d].name.to_string(), d));
        }
    }
    let modules = crate::semantic_order(&ms)
        .into_iter()
        .filter(|m| m != MODULE)
        .collect();
    Ok(Generated {
        errors,
        result: nodes[result].node.clone(),
        modules,
        nodes,
        op_defs,
    })
}

//! `formatter.TlaDocBuilder`, `formatter.constructs.ConstructContext` and the
//! construct handlers of `formatter.constructs.impl` (one method per class).
//!
//! The handlers are dispatched on the node kind like `ConstructRegistry`.
//! A Java handler that throws (an index out of bounds, a `null` heir array)
//! makes `TlaDocBuilder.build` log a warning and fall back to the generic
//! handling; the handlers here return `Err(message)` in the same places.
//! Java `assert`s are not checked (the formatter runs without `-ea`).

use crate::config::{FormatConfig, ListFormatStrategy};
use crate::doc::{jlen, Doc};
use crate::kinds::*;
use crate::log::{log, Level};
use crate::st::{NodeId, Tree};

type CR = Result<Doc, String>;

/// `TlaDocBuilder` (with its `ConstructContext`).
pub struct Builder<'a> {
    pub tree: &'a Tree,
    config: FormatConfig,
    /// `setOriginalSource`: enables the preservation of blank lines.
    source: Option<String>,
}

/// Java `Character.isWhitespace`.
pub fn java_is_whitespace(c: char) -> bool {
    matches!(
        c,
        '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{1f}'
    ) || (c.is_whitespace() && !matches!(c, '\u{a0}' | '\u{2007}' | '\u{202f}') && c != '\u{85}')
}

/// Java `String.trim()`.
pub fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// Java `String.lines().count()`.
pub fn java_lines_count(s: &str) -> i32 {
    if s.is_empty() {
        return 0;
    }
    let b = s.as_bytes();
    let mut n = 0;
    let mut i = 0;
    let mut at_line_start = true;
    while i < b.len() {
        at_line_start = false;
        if b[i] == b'\r' {
            n += 1;
            if i + 1 < b.len() && b[i + 1] == b'\n' {
                i += 1;
            }
            at_line_start = true;
        } else if b[i] == b'\n' {
            n += 1;
            at_line_start = true;
        }
        i += 1;
    }
    if !at_line_start {
        n += 1;
    }
    n
}

fn npe(what: &str) -> String {
    format!("Cannot load from object array because \"{}\" is null", what)
}

fn oob(i: i64, len: usize) -> String {
    format!("Index {} out of bounds for length {}", i, len)
}

/// `a[i]` with Java's bounds check.
fn at(a: &[NodeId], i: i64) -> Result<NodeId, String> {
    if i < 0 || i as usize >= a.len() {
        return Err(oob(i, a.len()));
    }
    Ok(a[i as usize])
}

/// `list.get(i)` with Java's bounds check.
fn get(a: &[Doc], i: i64) -> Result<Doc, String> {
    if i < 0 || i as usize >= a.len() {
        return Err(oob(i, a.len()));
    }
    Ok(a[i as usize].clone())
}

/// `ConstructContext.isCommentStart`.
fn is_comment_start(s: &str) -> bool {
    let t = s.trim_start_matches(java_is_whitespace);
    t.starts_with("(*") || t.starts_with("\\*")
}

/// `ConstructContext.normalizeCommentWhitespace`.
pub fn normalize_comment_whitespace(s: &str, is_continuation: bool) -> String {
    let mut t = s;
    if !is_continuation {
        t = t.trim_start_matches(['\n', '\r']);
    }
    t.trim_end_matches(['\n', '\r']).to_string()
}

/// `ConstructContext.stripAndNormalizeComment`.
pub fn strip_and_normalize_comment(s: &str) -> String {
    s.trim_start_matches(java_is_whitespace)
        .trim_end_matches(['\n', '\r'])
        .to_string()
}

/// The registered construct for a node kind (`ConstructRegistry`): its
/// `getName()`.
fn construct_name(kind: i32) -> Option<&'static str> {
    Some(match kind {
        N_Module => "MODULE",
        N_BeginModule => "BEGIN_MODULE",
        N_EndModule => "END_MODULE",
        N_Body => "BODY",
        N_Extends => "EXTENDS",
        N_ParamDeclaration => "N_ParamDeclaration",
        N_VariableDeclaration => "VARIABLES",
        N_OperatorDefinition => "OPERATOR",
        N_ConsDecl => "N_ConsDecl",
        N_InfixLHS => "N_InfixLHS",
        N_GeneralId => "IDENTIFIER",
        N_Number => "NUMBER",
        N_String => "STRING",
        N_Theorem => "THEOREM",
        N_FcnAppl => "FcnAppl",
        N_QuantBound => "QuantBound",
        N_FcnConst => "FcnConst",
        N_OpArgs => "OpArgs",
        N_OpApplication => "N_OpApplication",
        N_BoundQuant => "BOUNDED_QUANT",
        N_MaybeBound => "N_MaybeBound",
        N_IdentLHS => "N_IdentLHS",
        N_IdentDecl => "N_IdentDecl",
        N_SetOfFcns => "N_SetOfFcns",
        N_PrefixExpr => "N_PrefixExpr",
        N_GenPrefixOp => "N_GenInfixOp",
        N_Recursive => "N_Recursive",
        N_LetIn => "N_LetIn",
        N_LetDefinitions => "N_LetDefinitions",
        N_DisjList => "N_DisjList",
        N_DisjItem => "N_DisjItem",
        N_ConjItem => "N_ConjItem",
        N_ConjList => "N_ConjList",
        N_Assumption => "N_Assumption",
        N_PostfixExpr => "N_PostfixExpr",
        N_GenPostfixOp => "N_GenPostfixOp",
        N_SubsetOf => "N_SubsetOf",
        N_SetOfAll => "N_SetOfAll",
        N_ExceptComponent => "N_ExceptComponent",
        N_Except => "N_Except",
        N_ExceptSpec => "N_ExceptSpec",
        N_UnboundOrBoundChoose => "N_UnBoundedOrBoundedChoose",
        N_RecordComponent => "N_RecordComponent",
        N_FieldSet => "N_FieldSet",
        N_ActionExpr => "N_ActionExpr",
        N_CaseArm => "N_CaseArm",
        N_Case => "N_Case",
        N_FunctionDefinition => "N_FunctionDefinition",
        N_SetOfRcds => "N_SetOfRcds",
        N_OtherArm => "N_OtherArm",
        N_IdentifierTuple => "N_IdentifierTuple",
        N_FairnessExpr => "N_FairnessExpr",
        N_Lambda => "N_Lambda",
        N_IfThenElse => "IF_THEN_ELSE",
        N_ParenExpr => "PAREN_EXPR",
        N_InfixExpr => "INFIX_EXPR",
        N_GenInfixOp => "GEN_INFIX_OP",
        N_RcdConstructor => "RCD_CONSTRUCTOR",
        N_FieldVal => "FIELD_VAL",
        N_Tuple => "TUPLE",
        N_SetEnumerate => "SET_ENUMERATE",
        N_Times => "N_Times",
        N_IdPrefix => "N_IdPrefix",
        N_Instance => "INSTANCE",
        N_NonLocalInstance => "NON_LOCAL_INSTANCE",
        N_Proof => "N_Proof",
        N_InnerProof => "N_InnerProof",
        N_ProofStep => "N_ProofStep",
        N_DefStep => "N_DefStep",
        N_AssumeProve => "N_AssumeProve",
        N_PickStep => "N_PickStep",
        _ => return None,
    })
}

impl<'a> Builder<'a> {
    pub fn new(tree: &'a Tree, config: &FormatConfig) -> Builder<'a> {
        Builder {
            tree,
            config: config.copy(),
            source: None,
        }
    }

    pub fn set_original_source(&mut self, s: &str) {
        self.source = Some(s.to_string());
    }

    // ------------------------------------------------------ tree helpers

    fn kind(&self, n: NodeId) -> i32 {
        self.tree.kind(n)
    }
    fn image(&self, n: NodeId) -> &str {
        self.tree.image(n)
    }
    fn hri(&self, n: NodeId) -> String {
        self.tree.hri(n)
    }
    /// `node.zero()`, throwing like a Java access to a `null` array.
    fn z(&self, n: NodeId) -> Result<&'a [NodeId], String> {
        self.tree.zero(n).ok_or_else(|| npe("z"))
    }
    fn o(&self, n: NodeId) -> Result<&'a [NodeId], String> {
        self.tree.one(n).ok_or_else(|| npe("o"))
    }
    fn comments(&self, n: NodeId) -> &'a [String] {
        self.tree.comments(n)
    }
    fn has_comments(&self, n: NodeId) -> bool {
        !self.comments(n).is_empty()
    }
    /// `isValidNode`: not a placeholder without location.
    fn valid(&self, n: NodeId) -> bool {
        self.tree.begin_line(n) != i32::MAX
    }
    /// `TlaDocBuilder.getBestImage`.
    pub fn best_image(&self, n: NodeId) -> String {
        let h = self.hri(n);
        if !h.is_empty() {
            return h;
        }
        self.image(n).to_string()
    }

    // ----------------------------------------------------------- build

    /// `TlaDocBuilder.build(node)`.
    pub fn build(&self, node: Option<NodeId>) -> Doc {
        let n = match node {
            None => return Doc::empty(),
            Some(n) => n,
        };
        let kind = self.kind(n);
        if let Some(name) = construct_name(kind) {
            match self.construct(kind, n, self.config.indent_size()) {
                Ok(d) => return d,
                Err(msg) => log(
                    Level::Warning,
                    "formatter.TlaDocBuilder build",
                    &format!(
                        "Error building doc for construct {} on node kind {}: {}",
                        name, kind, msg
                    ),
                ),
            }
        }
        self.build_generic(n)
    }

    /// `ConstructContext.buildChild`.
    fn child(&self, n: NodeId) -> Doc {
        let d = self.build(Some(n));
        self.add_comments(n, &d)
    }

    /// `ConstructContext.addComments`.
    pub fn add_comments(&self, n: NodeId, main: &Doc) -> Doc {
        let pcs = self.comments(n);
        if pcs.is_empty() {
            return main.clone();
        }
        let mut result = Doc::empty();
        let mut first = true;
        for c in pcs {
            let cont = !is_comment_start(c);
            let norm = normalize_comment_whitespace(c, cont);
            if first {
                result = Doc::text(&norm);
                first = false;
            } else if cont {
                result = result.append(&Doc::text(&norm));
            } else {
                result = result.append_line(&Doc::text(&norm));
            }
        }
        result.append_line(main)
    }

    /// `TlaDocBuilder.buildGeneric`.
    fn build_generic(&self, n: NodeId) -> Doc {
        let image = self.image(n);
        let z = self.tree.zero(n);
        let o = self.tree.one(n);
        let is_leaf = z.map_or(true, |z| z.is_empty()) && o.map_or(true, |o| o.is_empty());
        if !image.is_empty() && (is_leaf || !image.starts_with("N_")) {
            return Doc::text(&self.best_image(n));
        }
        let mut children = vec![];
        for c in z.into_iter().flatten().chain(o.into_iter().flatten()) {
            if self.valid(*c) {
                children.push(self.child(*c));
            }
        }
        if children.is_empty() {
            return Doc::empty();
        }
        let mut r = children[0].clone();
        for c in &children[1..] {
            r = r.append_space(c);
        }
        r
    }

    /// `TlaDocBuilder.getSpacingAfter`: `None` is Java's `null`.
    fn spacing_after(&self, node: NodeId, next: NodeId) -> Option<Doc> {
        if self.source.is_none() {
            return Some(Doc::empty());
        }
        let node_end = self.tree.end_line(node);
        let next_start = self
            .tree
            .begin_line(next)
            .wrapping_sub(self.pre_comments_rec(next));
        if node_end == i32::MAX || next_start == i32::MAX {
            return None;
        }
        let empty_lines = next_start.wrapping_sub(node_end);
        if empty_lines == 1 {
            return None;
        }
        let mut r = Doc::empty();
        let mut i = 1;
        while i < empty_lines - 1 {
            r = r.append_line(&Doc::empty());
            i += 1;
        }
        Some(r)
    }

    /// `TlaDocBuilder.getPreCommentsRec`.
    fn pre_comments_rec(&self, n: NodeId) -> i32 {
        let cs = self.comments(n);
        if !cs.is_empty() {
            return cs.iter().map(|c| java_lines_count(c)).sum();
        }
        if let Some(z) = self.tree.zero(n) {
            if !z.is_empty() {
                return self.pre_comments_rec(z[0]);
            }
        }
        if let Some(o) = self.tree.one(n) {
            if !o.is_empty() {
                return self.pre_comments_rec(o[0]);
            }
        }
        0
    }

    // ------------------------------------------------------ dispatch

    fn construct(&self, kind: i32, n: NodeId, ind: i32) -> CR {
        match kind {
            N_Module | N_Body => self.module_main(n),
            N_BeginModule => self.begin_module(n),
            N_EndModule => Ok(self.child(at(self.z(n)?, 0)?)),
            N_Extends => self.extends(n),
            N_ParamDeclaration => self.constants(n),
            N_VariableDeclaration => self.variables(n),
            N_OperatorDefinition => self.operator(n, ind),
            N_ConsDecl => Ok(self.child(at(self.z(n)?, 0)?)),
            N_InfixLHS | N_GeneralId | N_Number | N_IdentDecl | N_GenPrefixOp | N_GenPostfixOp
            | N_GenInfixOp => self.append_image(n),
            N_String => Ok(Doc::text(&escape_string(self.image(n)))),
            N_Theorem => self.theorem(n, ind),
            N_FcnAppl => self.fcn_appl(n, ind),
            N_QuantBound => self.quant_bound(n, ind),
            N_FcnConst => self.fcn_const(n, ind),
            N_OpArgs => self.op_args(n, ind),
            N_OpApplication => {
                let z = self.z(n)?;
                Ok(self.child(at(z, 0)?).append(&self.child(at(z, 1)?)))
            }
            N_BoundQuant => self.bounded_quant(n, ind),
            N_MaybeBound => self.maybe_bound(n, ind),
            N_IdentLHS => self.ident_lhs(n),
            N_SetOfFcns => self.set_of_fcns(n),
            N_PrefixExpr => self.prefix_expr(n),
            N_Recursive => self.recursive(n),
            N_LetIn => self.let_in(n),
            N_LetDefinitions => self.let_definitions(n),
            N_DisjList | N_ConjList => self.junction_list(n),
            N_DisjItem | N_ConjItem => self.junction_item(n),
            N_Assumption => self.assumption(n),
            N_PostfixExpr => {
                let z = self.z(n)?;
                let e = self.child(at(z, 0)?);
                let op = self.child(at(z, 1)?);
                Ok(Doc::group(&e.append(&op)))
            }
            N_SubsetOf => self.subset_of(n, ind),
            N_SetOfAll => self.set_of_all(n, ind),
            N_ExceptComponent => {
                let z = self.z(n)?;
                let mut d = self.child(at(z, 0)?);
                for &c in &z[1..] {
                    d = d.append(&self.child(c));
                }
                Ok(d)
            }
            N_Except => self.except(n),
            N_ExceptSpec => self.except_spec(n),
            N_UnboundOrBoundChoose => self.choose(n, ind),
            N_RecordComponent | N_FieldSet => {
                let z = self.z(n)?;
                Ok(self
                    .child(at(z, 0)?)
                    .append(&self.child(at(z, 1)?))
                    .append(&self.child(at(z, 2)?)))
            }
            N_ActionExpr => {
                let z = self.z(n)?;
                Ok(self
                    .child(at(z, 0)?)
                    .append(&self.child(at(z, 1)?))
                    .append(&self.child(at(z, 2)?))
                    .append(&self.child(at(z, 3)?)))
            }
            N_CaseArm => {
                let z = self.z(n)?;
                Ok(Doc::group(
                    &self
                        .child(at(z, 0)?)
                        .append_space(&self.child(at(z, 1)?))
                        .append_line_or_space(&self.child(at(z, 2)?)),
                ))
            }
            N_Case => self.case(n),
            N_FunctionDefinition => self.function_definition(n, ind),
            N_SetOfRcds => self.set_of_rcds(n, ind),
            N_OtherArm => self.other_arm(n),
            N_IdentifierTuple => self.identifier_tuple(n, ind),
            N_FairnessExpr => self.fairness_expr(n, ind),
            N_Lambda => self.lambda(n),
            N_IfThenElse => self.if_then_else(n),
            N_ParenExpr => self.paren_expr(n),
            N_InfixExpr => self.infix_expr(n, ind),
            N_RcdConstructor => self.rcd_constructor(n),
            N_FieldVal => {
                let z = self.z(n)?;
                let field = self.child(at(z, 0)?);
                let op = self.child(at(z, 1)?);
                let value = self.child(at(z, 2)?);
                Ok(Doc::group(
                    &field
                        .append_space(&op)
                        .append_line_or_space(&value)
                        .indent(ind),
                ))
            }
            N_Tuple => self.tuple(n),
            N_SetEnumerate => self.set_enumerate(n),
            N_Times => self.times(n, ind),
            N_IdPrefix => Ok(self.id_prefix(n)),
            N_Instance => Ok(self.instance(n)),
            N_NonLocalInstance => Ok(self.non_local_instance(n)),
            N_Proof | N_InnerProof => Ok(self.proof(n)),
            N_ProofStep => Ok(self.proof_step(n, ind)),
            N_DefStep => self.def_step(n),
            N_AssumeProve => self.assume_prove(n),
            N_PickStep => self.pick_step(n, ind),
            _ => Ok(self.build_generic(n)),
        }
    }

    // ------------------------------------------------------- modules

    /// `ModuleConstruct.ModuleMainConstruct` (also `BodyConstruct`).
    fn module_main(&self, n: NodeId) -> CR {
        let children = match self.tree.zero(n) {
            Some(c) if !c.is_empty() => c,
            _ => return Ok(Doc::empty()),
        };
        let mut p: Option<Doc> = None;
        for i in 0..children.len() {
            let child = children[i];
            if !self.valid(child) {
                continue;
            }
            let cd = self.child(child);
            if cd.is_empty() {
                continue;
            }
            p = Some(match p {
                None => cd,
                Some(p) => p.append_line(&cd),
            });
            if i == children.len() - 1 {
                continue;
            }
            if let Some(s) = self.spacing_after(child, children[i + 1]) {
                p = Some(p.unwrap().append_line(&s));
            }
        }
        // Java returns null here when nothing was built (never for a
        // module that parses).
        Ok(p.unwrap_or_else(Doc::empty))
    }

    fn begin_module(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let docs: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        Ok(get(&docs, 0)?
            .append_space(&get(&docs, 1)?)
            .append_space(&get(&docs, 2)?))
    }

    // ------------------------------------------ declaration lists

    /// `AbstractDeclarationListConstruct.getChildren` (default).
    fn list_children(&self, n: NodeId) -> Option<&'a [NodeId]> {
        if let Some(o) = self.tree.one(n) {
            if !o.is_empty() {
                return Some(o);
            }
        }
        if let Some(z) = self.tree.zero(n) {
            if !z.is_empty() {
                return Some(z);
            }
        }
        None
    }

    /// `extractItemNodes`.
    fn item_nodes(&self, children: Option<&[NodeId]>, keywords: &[&str]) -> Vec<NodeId> {
        let mut r = vec![];
        for &c in children.into_iter().flatten() {
            if self.valid(c) {
                let img = self.hri(c);
                if img != "," && !keywords.contains(&img.as_str()) {
                    r.push(c);
                }
            }
        }
        r
    }

    /// `extractCommaPreComments`: item index -> comments of the comma before it.
    fn comma_comments(
        &self,
        children: Option<&[NodeId]>,
        keywords: &[&str],
    ) -> Vec<(i32, &'a [String])> {
        let mut r: Vec<(i32, &[String])> = vec![];
        let mut item = -1;
        for &c in children.into_iter().flatten() {
            if !self.valid(c) {
                continue;
            }
            let img = self.hri(c);
            if img == "," {
                let cs = self.comments(c);
                if !cs.is_empty() {
                    match r.iter_mut().find(|(k, _)| *k == item + 1) {
                        Some(e) => e.1 = cs,
                        None => r.push((item + 1, cs)),
                    }
                }
            } else if !keywords.contains(&img.as_str()) {
                item += 1;
            }
        }
        r
    }

    /// `DeclarationListFormatter.format` (`BaseConstructFormatter.formatList`
    /// with `Doc::text` items).
    fn declaration_list(&self, construct: &str, prefix: &Doc, items: &[String]) -> Doc {
        if items.is_empty() {
            return Doc::empty();
        }
        let strategy = if items.len() <= 3 {
            ListFormatStrategy::SingleLine
        } else {
            self.config
                .strategy_setting(construct, "breakStrategy", ListFormatStrategy::SmartBreak)
        };
        if items.len() == 1 {
            return prefix.append_space(&Doc::text(&items[0]));
        }
        match strategy {
            ListFormatStrategy::SingleLine => {
                let mut r = prefix.append_space(&Doc::text(&items[0]));
                for it in &items[1..] {
                    r = r.append(&Doc::text(", ")).append(&Doc::text(it));
                }
                r
            }
            ListFormatStrategy::SmartBreak => {
                let mut list = Doc::text(&items[0]);
                for it in &items[1..] {
                    list = list
                        .append(&Doc::text(","))
                        .append_line_or_space(&Doc::text(it));
                }
                prefix.append_space(&Doc::group(&list).indent(last_line_length(prefix) + 1))
            }
            ListFormatStrategy::AlwaysBreak => {
                let mut r = prefix.append_space(&Doc::text(&items[0]));
                for it in &items[1..] {
                    r = r
                        .append(&Doc::text(","))
                        .append_line(&Doc::text(it).indent(last_line_length(prefix)));
                }
                r
            }
        }
    }

    /// `ExtendsConstruct`.
    fn extends(&self, n: NodeId) -> CR {
        const KW: &[&str] = &["EXTENDS"];
        let prefix = self.child(at(self.z(n)?, 0)?);
        let children = self.tree.zero(n);
        let modules = self.item_nodes(children, KW);
        let commas = self.comma_comments(children, KW);
        if modules.is_empty() {
            return Ok(prefix);
        }
        let has_comments = !commas.is_empty() || modules.iter().any(|&m| self.has_comments(m));
        if has_comments {
            return Ok(self.extends_with_comments(prefix, &modules, &commas));
        }
        let names: Vec<String> = modules.iter().map(|&m| self.best_image(m)).collect();
        Ok(self.declaration_list("EXTENDS", &prefix, &names))
    }

    fn extends_with_comments(
        &self,
        prefix: Doc,
        modules: &[NodeId],
        commas: &[(i32, &[String])],
    ) -> Doc {
        let mut result = prefix;
        let indent = "        ";
        let norm = |s: &str| strip_and_normalize_comment(s);
        for (i, &m) in modules.iter().enumerate() {
            let name = self.best_image(m);
            let pcs = self.comments(m);
            let last = i == modules.len() - 1;
            let comma = if last { "" } else { "," };
            if i == 0 {
                if !pcs.is_empty() {
                    for c in pcs {
                        result = result.append_line(&Doc::text(&format!("{}{}", indent, norm(c))));
                    }
                    result =
                        result.append_line(&Doc::text(&format!("{}{}{}", indent, name, comma)));
                } else {
                    result = result.append(&Doc::text(&format!(" {}{}", name, comma)));
                }
            } else {
                if !pcs.is_empty() {
                    let first = norm(&pcs[0]);
                    if pcs.len() == 1 && first.starts_with("\\*") {
                        result = result.append(&Doc::text(&format!(" {}", first)));
                    } else {
                        for c in pcs {
                            result =
                                result.append_line(&Doc::text(&format!("{}{}", indent, norm(c))));
                        }
                    }
                }
                result = result.append_line(&Doc::text(&format!("{}{}{}", indent, name, comma)));
            }
            if let Some((_, post)) = commas.iter().find(|(k, _)| *k == i as i32 + 1) {
                if !post.is_empty() {
                    let normalized = norm(&post[0]);
                    if post.len() == 1 && normalized.starts_with("\\*") {
                        result = result.append(&Doc::text(&format!(" {}", normalized)));
                    } else {
                        for c in post.iter() {
                            result = result.append(&Doc::text(&format!(" {}", norm(c))));
                        }
                    }
                }
            }
        }
        result
    }

    /// `ConstantsConstruct.getCommentNode`.
    fn comment_node(&self, n: NodeId) -> NodeId {
        if self.kind(n) == N_IdentDecl {
            if let Some(z) = self.tree.zero(n) {
                if !z.is_empty() {
                    return z[0];
                }
            }
        }
        n
    }

    /// `ConstantsConstruct.buildConstantDeclaration`.
    fn constant_declaration(&self, n: NodeId) -> String {
        if self.kind(n) == N_IdentDecl {
            if let Some(ch) = self.tree.zero(n) {
                if ch.len() > 1 {
                    let mut s = String::new();
                    for &c in ch {
                        s.push_str(&self.best_image(c));
                    }
                    return s;
                } else if ch.len() == 1 {
                    return self.best_image(ch[0]);
                }
            }
        }
        self.best_image(n)
    }

    /// `ConstantsConstruct`.
    fn constants(&self, n: NodeId) -> CR {
        const KW: &[&str] = &["CONSTANT", "CONSTANTS"];
        let prefix = self.child(at(self.z(n)?, 0)?);
        let children = self.list_children(n);
        let consts = self.item_nodes(children, KW);
        if consts.is_empty() {
            return Ok(prefix);
        }
        let commas = self.comma_comments(children, KW);
        let has_comments = !commas.is_empty()
            || consts
                .iter()
                .any(|&c| self.has_comments(self.comment_node(c)));
        if has_comments {
            if !commas.is_empty() {
                return Ok(self.constants_comma_first(prefix, &consts, &commas));
            }
            return Ok(self.constants_comma_last(prefix, &consts));
        }
        let names: Vec<String> = consts
            .iter()
            .map(|&c| self.constant_declaration(c))
            .collect();
        Ok(self.declaration_list("CONSTANTS", &prefix, &names))
    }

    fn constants_comma_first(
        &self,
        prefix: Doc,
        consts: &[NodeId],
        commas: &[(i32, &[String])],
    ) -> Doc {
        let mut result = prefix;
        let indent = "    ";
        let comma_prefix = ",   ";
        let norm = |s: &str| normalize_comment_whitespace(s, false);
        for (i, &c) in consts.iter().enumerate() {
            let decl = self.constant_declaration(c);
            let pcs = self.comments(self.comment_node(c));
            for pc in pcs {
                result = result.append_line(&Doc::text(&format!("{}{}", indent, norm(pc))));
            }
            if i == 0 {
                result = result.append_line(&Doc::text(&format!("{}{}", indent, decl)));
            } else {
                result = result.append_line(&Doc::text(&format!("{}{}", comma_prefix, decl)));
            }
            if let Some((_, post)) = commas.iter().find(|(k, _)| *k == i as i32 + 1) {
                if !post.is_empty() {
                    let normalized = norm(&post[0]);
                    if post.len() == 1 && java_trim(&normalized).starts_with("\\*") {
                        result = result.append(&Doc::text(&format!("    {}", normalized)));
                    } else {
                        for pc in post.iter() {
                            result = result.append(&Doc::text(&format!("    {}", norm(pc))));
                        }
                    }
                }
            }
        }
        result
    }

    fn constants_comma_last(&self, prefix: Doc, consts: &[NodeId]) -> Doc {
        let mut result = prefix;
        let indent = "         ";
        let comment_indent = "    ";
        let norm = |s: &str| normalize_comment_whitespace(s, false);
        for (i, &c) in consts.iter().enumerate() {
            let decl = self.constant_declaration(c);
            let pcs = self.comments(self.comment_node(c));
            if i == 0 {
                if !pcs.is_empty() {
                    for pc in pcs {
                        result = result.append_line(&Doc::text(&format!(
                            "{}{}",
                            comment_indent,
                            norm(pc)
                        )));
                    }
                    result = result.append_line(&Doc::text(&format!("{}{}", comment_indent, decl)));
                } else {
                    result = result.append(&Doc::text(&format!(" {}", decl)));
                }
            } else if !pcs.is_empty() {
                let first = norm(&pcs[0]);
                if pcs.len() == 1 && java_trim(&first).starts_with("\\*") {
                    result = result.append(&Doc::text(&format!(",    {}", first)));
                    result = result.append_line(&Doc::text(&format!("{}{}", indent, decl)));
                } else {
                    result = result.append(&Doc::text(","));
                    for pc in pcs {
                        result = result.append_line(&Doc::text(&format!(
                            "{}{}",
                            comment_indent,
                            norm(pc)
                        )));
                    }
                    result = result.append_line(&Doc::text(&format!("{}{}", indent, decl)));
                }
            } else {
                result = result
                    .append(&Doc::text(","))
                    .append_line(&Doc::text(&format!("{}{}", indent, decl)));
            }
        }
        result
    }

    /// `VariableConstruct`.
    fn variables(&self, n: NodeId) -> CR {
        const KW: &[&str] = &["VARIABLE", "VARIABLES"];
        let prefix = self.child(at(self.z(n)?, 0)?);
        let children = self.list_children(n);
        let vars = self.item_nodes(children, KW);
        if vars.is_empty() {
            return Ok(prefix);
        }
        if vars.iter().any(|&v| self.has_comments(v)) {
            return Ok(self.variables_with_comments(prefix, &vars));
        }
        // ConstructContext.extractStringList
        let skip = [
            ",",
            "EXTENDS",
            "VARIABLES",
            "VARIABLE",
            "CONSTANT",
            "CONSTANTS",
        ];
        let mut names = vec![];
        for &c in children.into_iter().flatten() {
            if self.valid(c) {
                let img = self.best_image(c);
                if !skip.contains(&img.as_str()) {
                    names.push(img);
                }
            }
        }
        Ok(self.declaration_list("VARIABLES", &prefix, &names))
    }

    fn variables_with_comments(&self, prefix: Doc, vars: &[NodeId]) -> Doc {
        let mut result = prefix;
        let indent = "  ";
        let comment_indent = "    ";
        let norm = |s: &str| normalize_comment_whitespace(s, false);
        for (i, &v) in vars.iter().enumerate() {
            let name = self.best_image(v);
            let pcs = self.comments(v);
            if i == 0 {
                for pc in pcs {
                    result =
                        result.append_line(&Doc::text(&format!("{}{}", comment_indent, norm(pc))));
                }
                result = result.append_line(&Doc::text(&format!("{}{}", indent, name)));
            } else if !pcs.is_empty() {
                let first = norm(&pcs[0]);
                if pcs.len() == 1 && java_trim(&first).starts_with("\\*") {
                    result = result.append(&Doc::text(&format!(",    {}", first)));
                    result = result.append_line(&Doc::text(&format!("{}{}", indent, name)));
                } else {
                    result = result.append(&Doc::text(","));
                    for pc in pcs {
                        result = result.append_line(&Doc::text(&format!(
                            "{}{}",
                            comment_indent,
                            norm(pc)
                        )));
                    }
                    result = result.append_line(&Doc::text(&format!("{}{}", indent, name)));
                }
            } else {
                result = result
                    .append(&Doc::text(","))
                    .append_line(&Doc::text(&format!("{}{}", indent, name)));
            }
        }
        result
    }

    // ------------------------------------------------- definitions

    /// `OperatorConstruct`.
    fn operator(&self, n: NodeId, ind: i32) -> CR {
        let o = self.o(n)?;
        let mut qualifier = Doc::empty();
        if let Some(z) = self.tree.zero(n) {
            for &c in z {
                qualifier = qualifier.append(&self.child(c)).append_space(&Doc::empty());
            }
        }
        let name = self.child(at(o, 0)?);
        let expr = self.child(at(o, 2)?);
        let k = self.kind(o[2]);
        if k == N_ConjList || k == N_DisjList {
            return Ok(qualifier.append(
                &name
                    .append_space(&Doc::text("=="))
                    .append(&Doc::line().append(&expr).indent(ind)),
            ));
        }
        Ok(qualifier.append(
            &name
                .append_space(&Doc::text("=="))
                .append(&Doc::group(&Doc::line_or_space().append(&expr)).indent(ind)),
        ))
    }

    /// `AbstractAppendImageConstruct`.
    fn append_image(&self, n: NodeId) -> CR {
        let z = self.tree.zero(n);
        let o = self.tree.one(n);
        if z.map_or(true, |z| z.is_empty()) && o.map_or(true, |o| o.is_empty()) {
            return Ok(Doc::text(&self.best_image(n)));
        }
        let rz = self.build_children(z)?;
        // `Optional.orElse` evaluates its argument eagerly.
        let ro = self.build_children(o)?;
        Ok(rz.or(ro).unwrap_or_else(Doc::empty))
    }

    fn build_children(&self, c: Option<&[NodeId]>) -> Result<Option<Doc>, String> {
        let c = match c {
            None => return Ok(None),
            Some(c) => c,
        };
        let mut d = self.child(at(c, 0)?);
        for i in 1..c.len() {
            let next = self.child(c[i]);
            if d.is_empty() {
                d = next;
            } else if !next.is_empty() {
                if self.skip_space(c, i) {
                    d = d.append(&next);
                } else {
                    d = d.append_space(&next);
                }
            }
        }
        Ok(Some(d))
    }

    /// `AbstractAppendImageConstruct.isShouldSkipSpace`.
    fn skip_space(&self, c: &[NodeId], i: usize) -> bool {
        const SKIP: &[&str] = &[",", "]", ")", "}", "(", "[", "{"];
        let prev = self.hri(c[i - 1]);
        let curr = self.hri(c[i]);
        SKIP.contains(&curr.as_str()) || SKIP.contains(&prev.as_str()) || prev.ends_with('!')
    }

    /// `TheoremConstruct`.
    fn theorem(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let kw = self.child(at(z, 0)?);
        let mut proof = Doc::empty();
        if z.len() == 2 || z.len() == 3 {
            let expr = self.child(at(z, 1)?);
            if z.len() == 3 {
                proof = Doc::line().append(&self.child(z[2]));
            }
            return Ok(Doc::group(&kw.append_line_or_space(&expr))
                .indent(jlen(self.image(z[0])) + 1)
                .append(&proof));
        }
        let name = self.child(at(z, 1)?);
        let expr = self.child(at(z, 3)?);
        if z.len() == 5 {
            proof = Doc::line().append(&self.child(z[4]));
        }
        Ok(kw
            .append_space(&name)
            .append_space(&Doc::text("=="))
            .append(&Doc::group(&Doc::line_or_space().append(&expr)).indent(ind))
            .append(&proof))
    }

    /// Elements of `children[from..to]` that are not commas (by
    /// `getHumanReadableImage`).
    fn elements(&self, c: &[NodeId], from: usize, to: i64) -> Vec<Doc> {
        let mut v = vec![];
        let mut i = from as i64;
        while i < to {
            let ch = c[i as usize];
            if self.hri(ch) != "," {
                v.push(self.child(ch));
            }
            i += 1;
        }
        v
    }

    /// `BracketedListHelper.joinWithComma`.
    fn join_with_comma(e: &[Doc]) -> Result<Doc, String> {
        let mut c = get(e, 0)?;
        for d in &e[1..] {
            c = c.append(&Doc::text(",")).append_line_or_space(d);
        }
        Ok(c)
    }

    /// `BracketedListHelper.wrapInBrackets`.
    fn wrap_in_brackets(open: &Doc, content: &Doc, close: &Doc, w: i32) -> Doc {
        Doc::group(
            &open
                .append_space(&content.indent(w))
                .append_line_or_space(close),
        )
    }

    /// `FcnApplConstruct`.
    fn fcn_appl(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let o = self.o(n)?;
        let gid = self.child(at(z, 0)?);
        let elems = self.elements(o, 1, o.len() as i64 - 1);
        let mut content = get(&elems, 0)?;
        for e in &elems[1..] {
            content = content.append(&Doc::text(",")).append_line_or_space(e);
        }
        Ok(Doc::group(
            &gid.append(&Doc::text("["))
                .append_line_or_empty(&content)
                .indent(ind)
                .append_line_or_empty(&Doc::text("]")),
        ))
    }

    /// `QuantBoundConstruct`.
    fn quant_bound(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut i = 0i64;
        let mut elems = vec![];
        while self.image(at(z, i)?) != "\\in" {
            if self.image(z[i as usize]) != "," {
                elems.push(self.child(z[i as usize]));
            }
            i += 1;
        }
        let set = self.child(at(z, z.len() as i64 - 1)?);
        let mut content = get(&elems, 0)?;
        for e in &elems[1..] {
            content = content.append(&Doc::text(",")).append_line_or_space(e);
        }
        Ok(Doc::group(
            &content
                .append_space(&Doc::text("\\in"))
                .append_line_or_space(&set.indent(ind)),
        ))
    }

    /// `FcnConstConstruct`.
    fn fcn_const(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let map = z.len() as i64 - 3;
        let mut qb = self.child(at(z, 1)?);
        let mut i = 2i64;
        while i < map {
            qb = qb.append(&self.child(at(z, i)?));
            i += 1;
            if i < map {
                qb = qb.append_space(&self.child(at(z, i)?));
            }
            i += 1;
        }
        let map_sym = self.child(at(z, map)?);
        let map_expr = self.child(at(z, map + 1)?);
        let open = self.child(at(z, 0)?);
        let g = Doc::group(
            &open
                .append(&qb)
                .append_space(&map_sym)
                .append_line_or_space(&map_expr)
                .indent(ind),
        );
        Ok(g.append_line_or_empty(&self.child(at(z, map + 2)?)))
    }

    /// `OpArgsConstruct`.
    fn op_args(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut expr = self.child(at(z, 1)?);
        let mut i = 2i64;
        while i < z.len() as i64 - 1 {
            let c = z[i as usize];
            let d = self.child(c);
            let img = self.image(c);
            if img == "," || img == ":" {
                expr = expr.append(&d);
            } else {
                expr = expr.append_space(&d);
            }
            i += 1;
        }
        let l = self.child(at(z, 0)?);
        let r = self.child(at(z, z.len() as i64 - 1)?);
        Ok(l.append(&expr.indent(ind)).append(&r))
    }

    /// `BoundedQuantConstruct`.
    fn bounded_quant(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let ex = self.child(at(z, 0)?);
        let elems = self.elements(z, 1, z.len() as i64 - 2);
        let content = Self::join_with_comma(&elems)?;
        let body = self.child(at(z, z.len() as i64 - 1)?);
        Ok(Doc::group(
            &ex.append_space(&content)
                .append(&Doc::text(":"))
                .append_line_or_space(&body)
                .indent(ind),
        ))
    }

    /// `MaybeBoundConstruct`.
    fn maybe_bound(&self, n: NodeId, ind: i32) -> CR {
        let z = match self.tree.zero(n) {
            None => return Ok(Doc::empty()),
            Some(z) => z,
        };
        let a = self.child(at(z, 0)?);
        let b = self.child(at(z, 1)?);
        Ok(Doc::group(&a.append_space(&b.indent(ind))))
    }

    /// `IdentLHSConstruct`.
    fn ident_lhs(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let name = self.child(at(z, 0)?);
        if z.len() == 1 {
            return Ok(name);
        }
        let elems = self.elements(z, 2, z.len() as i64 - 1);
        let mut content = get(&elems, 0)?;
        for e in &elems[1..] {
            content = content.append(&Doc::text(",")).append_space(e);
        }
        Ok(name
            .append(&Doc::text("("))
            .append(&content)
            .append(&Doc::text(")")))
    }

    /// `SetOfFcnsConstruct`.
    fn set_of_fcns(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        Ok(Doc::group(
            &get(&d, 0)?
                .append(&get(&d, 1)?)
                .append_line_or_space(&get(&d, 2)?)
                .append_line_or_space(&get(&d, 3)?)
                .append(&get(&d, 4)?),
        ))
    }

    /// `PrefixExprConstruct`.
    fn prefix_expr(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let op = self.child(at(z, 0)?);
        let val = self.child(at(z, 1)?);
        let h = self.hri(z[0]);
        let first = match h.chars().next() {
            Some(c) => c,
            None => return Err("Index 0 out of bounds for length 0".into()),
        };
        if first.is_alphabetic() {
            return Ok(op.append_space(&val));
        }
        Ok(op.append(&val))
    }

    /// `RecursiveConstruct`.
    fn recursive(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let mut d = self.child(at(z, 0)?);
        for &c in &z[1..] {
            d = d.append_space(&self.child(c));
        }
        Ok(Doc::group(&d))
    }

    /// `LetInConstruct`.
    fn let_in(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        Ok(Doc::group(
            &get(&d, 0)?
                .append_space(&get(&d, 1)?.align())
                .append_line_or_space(&get(&d, 2)?)
                .append_space(&get(&d, 3)?.indent(4)),
        ))
    }

    /// `LetDefinitionsConstruct`.
    fn let_definitions(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let mut d = self.child(at(z, 0)?);
        for &c in &z[1..] {
            d = d.append_line(&self.child(c));
        }
        Ok(Doc::group(&d))
    }

    /// `DisjListConstruct`, `ConjListConstruct`.
    fn junction_list(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        Ok(Doc::intersperse(&Doc::line(), &d).align())
    }

    /// `DisjItemConstruct`, `ConjItemConstruct`.
    fn junction_item(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let sym = self.child(at(z, 0)?);
        let expr = self.child(at(z, 1)?).indent(3);
        Ok(sym.append_space(&expr))
    }

    /// `AssumptionConstruct`.
    fn assumption(&self, n: NodeId) -> CR {
        let o = self.o(n)?;
        let assume = self.child(at(o, 0)?);
        let ret = assume.append_space(&self.child(at(o, 1)?).indent(jlen(self.image(o[0])) + 1));
        if o.len() == 2 {
            return Ok(ret);
        }
        let ret = ret.append_space(&self.child(at(o, 2)?));
        let content = self.child(at(o, 3)?);
        Ok(ret.append_space(&content))
    }

    /// `SubsetOfConstruct`.
    fn subset_of(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        let header = get(&d, 0)?
            .append(&get(&d, 1)?)
            .append_space(&get(&d, 2)?)
            .append_space(&get(&d, 3)?)
            .append(&get(&d, 4)?);
        Ok(Doc::group(
            &header
                .append_line_or_space(&get(&d, 5)?)
                .indent(ind)
                .append_line_or_empty(&get(&d, 6)?),
        ))
    }

    /// `SetOfAllConstruct`.
    fn set_of_all(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut ret = self.child(at(z, 0)?);
        let mut i = 1i64;
        while i < z.len() as i64 - 1 {
            let c = z[i as usize];
            let d = self.child(c);
            let img = self.image(c);
            if img == "," || img == ":" || i == 1 {
                ret = ret.append(&d);
            } else {
                ret = ret.append_line_or_space(&d);
            }
            i += 1;
        }
        let close = self.child(at(z, z.len() as i64 - 1)?);
        Ok(ret.indent(ind).append_line_or_empty(&close))
    }

    /// `ExceptConstruct`.
    fn except(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        let l = get(&d, 0)?;
        let r = get(&d, z.len() as i64 - 1)?;
        let name = get(&d, 1)?;
        let key = get(&d, 2)?;
        let mut comps = get(&d, 3)?;
        let mut i = 4usize;
        while (i as i64) < d.len() as i64 - 1 {
            let img = self.image(z[i]);
            if img == "," {
                i += 1;
                continue;
            }
            if img == "]" {
                break;
            }
            comps = comps.append(&Doc::text(",")).append_line_or_space(&d[i]);
            i += 1;
        }
        Ok(Doc::group(
            &l.append(&name)
                .append_space(&key)
                .append_line_or_space(&comps)
                .append(&r),
        ))
    }

    /// `ExceptSpecConstruct`.
    fn except_spec(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let bang = self.child(at(z, 0)?);
        let mut comps = self.child(at(z, 1)?);
        let mut i = 2i64;
        while i < z.len() as i64 - 2 {
            comps = comps.append(&self.child(z[i as usize]));
            i += 1;
        }
        let eq = self.child(at(z, z.len() as i64 - 2)?);
        let e = self.child(at(z, z.len() as i64 - 1)?);
        Ok(bang
            .append(&comps)
            .append_space(&eq)
            .append_line_or_space(&e))
    }

    /// `UnboundedOrBoundedChooseConstruct`.
    fn choose(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let key = self.child(at(z, 0)?);
        let name = self.child(at(z, 1)?);
        let mb = self.child(at(z, 2)?);
        let colon = self.child(at(z, 3)?);
        let expr = self.child(at(z, 4)?);
        Ok(Doc::group(
            &key.append_space(&name)
                .append_space(&mb.append(&colon))
                .append_line_or_space(&Doc::group(&expr).indent(ind)),
        )
        .indent(ind))
    }

    /// `CaseConstruct`.
    fn case(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let mut docs = vec![];
        let mut i = 0i64;
        while i < z.len() as i64 {
            let b = self.child(at(z, i)?);
            let arm = self.child(at(z, i + 1)?);
            docs.push(b.append_space(&arm));
            i += 2;
        }
        Ok(Doc::intersperse(&Doc::line(), &docs).align())
    }

    /// `FunctionDefinitionConstruct`.
    fn function_definition(&self, n: NodeId, ind: i32) -> CR {
        let o = self.o(n)?;
        let d: Vec<Doc> = o.iter().map(|&c| self.child(c)).collect();
        let len = o.len() as i64;
        let mut bv = get(&d, 2)?;
        let mut i = 3i64;
        while i < len - 3 {
            if self.image(o[i as usize]) == "," {
                bv = bv.append(&d[i as usize]);
            } else {
                bv = bv.append_line_or_space(&d[i as usize]);
            }
            i += 1;
        }
        Ok(Doc::group(
            &get(&d, 0)?
                .append(&get(&d, 1)?)
                .append(&bv)
                .append(&get(&d, len - 3)?)
                .append_space(&get(&d, len - 2)?)
                .append_line_or_space(&get(&d, len - 1)?),
        )
        .indent(ind))
    }

    /// `SetOfRcdsConstruct`.
    fn set_of_rcds(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut ret = self.child(at(z, 0)?);
        let mut i = 1i64;
        while i < z.len() as i64 - 1 {
            let c = z[i as usize];
            let d = self.child(c);
            if self.image(c) == "," || i == 1 {
                ret = ret.append(&d);
            } else {
                ret = ret.append_line_or_space(&d);
            }
            i += 1;
        }
        let close = self.child(at(z, z.len() as i64 - 1)?);
        Ok(ret.indent(ind).append_line_or_space(&close))
    }

    /// `OtherArmConstruct` (indents by the length of the `OTHER` doc's
    /// `toString()`, as Java does).
    fn other_arm(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let other = self.child(at(z, 0)?);
        let arrow = self.child(at(z, 1)?);
        let value = self.child(at(z, 2)?);
        Ok(
            Doc::group(&other.append(&arrow).append_line_or_space(&value))
                .indent(jlen(&other.java_to_string()) + 1),
        )
    }

    /// `IdentifierTuple`.
    fn identifier_tuple(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut d = self.child(at(z, 0)?);
        for &c in &z[1..] {
            if self.image(c) == "," {
                d = d.append_line_or_space(&self.child(c));
            } else {
                d = d.append(&self.child(c));
            }
        }
        Ok(Doc::group(&d).indent(ind))
    }

    /// `FairnessExprConstruct`.
    fn fairness_expr(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let d: Vec<Doc> = z.iter().map(|&c| self.child(c)).collect();
        Ok(Doc::group(
            &get(&d, 0)?
                .append(&get(&d, 1)?)
                .append(&get(&d, 2)?)
                .append_line_or_empty(&get(&d, 3)?.indent(ind))
                .append(&get(&d, 4)?),
        ))
    }

    /// `LambdaConstruct`.
    fn lambda(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let mut ret = self.child(at(z, 0)?);
        let mut i = 1i64;
        while self.image(at(z, i)?) != ":" {
            let c = z[i as usize];
            let d = self.child(c);
            if self.image(c) == "," {
                ret = ret.append(&d);
            } else {
                ret = ret.append_line_or_space(&d);
            }
            i += 1;
        }
        ret = ret.append(&self.child(z[i as usize]));
        ret = ret.append(&self.child(at(z, i + 1)?));
        Ok(ret)
    }

    /// `IfThenElseConstruct`.
    fn if_then_else(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let w = 2;
        let if_key = self.child(at(z, 0)?);
        let cond = Doc::group(&self.child(at(z, 1)?)).indent(w);
        let then_key = self.child(at(z, 2)?);
        let then_e = Doc::group(&self.child(at(z, 3)?)).indent(w);
        let else_key = self.child(at(z, 4)?);
        let else_e = Doc::group(&self.child(at(z, 5)?)).indent(w);
        Ok(Doc::group(
            &if_key.append_space(&cond).append_line_or_space(
                &then_key
                    .append_space(&then_e)
                    .append_line_or_space(&else_key.append_space(&else_e)),
            ),
        ))
    }

    /// `ParenExprConstruct`.
    fn paren_expr(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let inner = self.child(at(z, 1)?);
        let open = self.child(at(z, 0)?);
        let close = self.child(at(z, z.len() as i64 - 1)?);
        Ok(Doc::group(
            &open
                .append_space(&inner.indent(2))
                .append_line_or_space(&close),
        ))
    }

    /// `InfixExprConstruct`.
    fn infix_expr(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let left_node = at(z, 0)?;
        let op_node = at(z, 1)?;
        let left = self.child(left_node);
        let op = self.child(op_node);
        let right = self.child(at(z, 2)?);
        if self.contains_junction_list(left_node, true) {
            return Ok(left.append_line(&op.append_space(&right)));
        }
        Ok(Doc::group(
            &left
                .append_space(&op)
                .append_line_or_space(&right)
                .indent(ind),
        ))
    }

    /// `containsConjDisjList` (`InfixExprConstruct`: zero and one;
    /// `ProofStepConstruct`: zero only).
    fn contains_junction_list(&self, n: NodeId, with_one: bool) -> bool {
        let k = self.kind(n);
        if k == N_ConjList || k == N_DisjList {
            return true;
        }
        if let Some(z) = self.tree.zero(n) {
            if z.iter().any(|&c| self.contains_junction_list(c, with_one)) {
                return true;
            }
        }
        if with_one {
            if let Some(o) = self.tree.one(n) {
                if o.iter().any(|&c| self.contains_junction_list(c, with_one)) {
                    return true;
                }
            }
        }
        false
    }

    /// `RcdConstructorConstruct`.
    fn rcd_constructor(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let mut fields = vec![];
        let mut comma_comments: Vec<(usize, &[String])> = vec![];
        let mut fi = 0usize;
        let mut i = 1i64;
        while i < z.len() as i64 - 1 {
            let c = z[i as usize];
            if self.hri(c) == "," {
                let pcs = self.comments(c);
                if !pcs.is_empty() {
                    match comma_comments.iter_mut().find(|(k, _)| *k == fi) {
                        Some(e) => e.1 = pcs,
                        None => comma_comments.push((fi, pcs)),
                    }
                }
                i += 1;
                continue;
            }
            fields.push(self.child(c));
            fi += 1;
            i += 1;
        }
        let mut content = get(&fields, 0)?;
        for (k, f) in fields.iter().enumerate().skip(1) {
            match comma_comments.iter().find(|(x, _)| *x == k) {
                Some((_, cs)) => {
                    for c in cs.iter() {
                        content = content.append_line(&Doc::text(&strip_and_normalize_comment(c)));
                    }
                    content = content.append_line(&Doc::text(", ").append(f));
                }
                None => {
                    content = content.append(&Doc::text(",").append_line_or_space(f));
                }
            }
        }
        let open = self.child(at(z, 0)?);
        let close = self.child(at(z, z.len() as i64 - 1)?);
        Ok(Self::wrap_in_brackets(&open, &content, &close, 2))
    }

    /// `TupleConstruct`.
    fn tuple(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let open_node = at(z, 0)?;
        let open = self.add_comments(open_node, &Doc::text("<<"));
        let elems = self.elements(z, 1, z.len() as i64 - 1);
        if elems.is_empty() {
            return Ok(self.add_comments(open_node, &Doc::text("<<>>")));
        }
        let close = self.add_comments(at(z, z.len() as i64 - 1)?, &Doc::text(">>"));
        Ok(Self::wrap_in_brackets(
            &open,
            &Self::join_with_comma(&elems)?,
            &close,
            3,
        ))
    }

    /// `SetEnumerateConstruct`.
    fn set_enumerate(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let elems = self.elements(z, 1, z.len() as i64 - 1);
        if elems.is_empty() {
            return Ok(Doc::text("{}"));
        }
        let open = self.child(at(z, 0)?);
        let content = Self::join_with_comma(&elems)?;
        let close = self.child(at(z, z.len() as i64 - 1)?);
        Ok(Self::wrap_in_brackets(&open, &content, &close, 2))
    }

    /// `TimesConstruct`.
    fn times(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut r = self.child(at(z, 0)?);
        let mut i = 1usize;
        while i + 1 < z.len() {
            let op = self.child(z[i]);
            let operand = self.child(z[i + 1]);
            r = r.append_space(&op).append_line_or_space(&operand);
            i += 2;
        }
        Ok(Doc::group(&r.indent(ind)))
    }

    /// `IdPrefixConstruct`.
    fn id_prefix(&self, n: NodeId) -> Doc {
        let img = self.hri(n);
        if img.is_empty() {
            return Doc::empty();
        }
        let main = Doc::text(&img);
        self.descendant_comments(n, &main)
    }

    fn descendant_comments(&self, n: NodeId, main: &Doc) -> Doc {
        for arr in [self.tree.zero(n), self.tree.one(n)].into_iter().flatten() {
            for &c in arr {
                if self.has_comments(c) {
                    return self.add_comments(c, main);
                }
                let r = self.descendant_comments(c, main);
                if !r.same(main) {
                    return r;
                }
            }
        }
        main.clone()
    }

    /// `InstanceConstruct` (LOCAL INSTANCE).
    fn instance(&self, n: NodeId) -> Doc {
        let mut r: Option<Doc> = None;
        for arr in [self.tree.zero(n), self.tree.one(n)].into_iter().flatten() {
            for &c in arr {
                if self.valid(c) {
                    let d = self.child(c);
                    r = Some(match r {
                        None => d,
                        Some(r) => r.append_space(&d),
                    });
                }
            }
        }
        r.unwrap_or_else(Doc::empty)
    }

    /// `InstanceConstruct.NonLocalInstanceConstruct`.
    fn non_local_instance(&self, n: NodeId) -> Doc {
        let mut children = self.tree.zero(n);
        if children.map_or(true, |c| c.is_empty()) {
            children = self.tree.one(n);
        }
        let children = match children {
            Some(c) if !c.is_empty() => c,
            _ => return Doc::text(&self.hri(n)),
        };
        let mut r: Option<Doc> = None;
        for &c in children {
            if self.valid(c) {
                let d = self.child(c);
                r = Some(match r {
                    None => d,
                    Some(r) => r.append_space(&d),
                });
            }
        }
        r.unwrap_or_else(Doc::empty)
    }

    fn collect_children(&self, n: NodeId) -> Vec<Doc> {
        let mut v = vec![];
        for arr in [self.tree.zero(n), self.tree.one(n)].into_iter().flatten() {
            for &c in arr {
                v.push(self.child(c));
            }
        }
        v
    }

    /// `ProofConstruct`, `InnerProofConstruct`.
    fn proof(&self, n: NodeId) -> Doc {
        let c = self.collect_children(n);
        if c.is_empty() {
            return Doc::empty();
        }
        let mut r = c[0].clone();
        for d in &c[1..] {
            r = r.append_line(d);
        }
        r
    }

    /// `ProofConstruct.hasPreComments`.
    fn first_has_comments(&self, n: Option<NodeId>) -> bool {
        let n = match n {
            None => return false,
            Some(n) => n,
        };
        if self.has_comments(n) {
            return true;
        }
        if let Some(z) = self.tree.zero(n) {
            if !z.is_empty() {
                return self.first_has_comments(Some(z[0]));
            }
        }
        if let Some(o) = self.tree.one(n) {
            if !o.is_empty() {
                return self.first_has_comments(Some(o[0]));
            }
        }
        false
    }

    /// `ProofConstruct.ProofStepConstruct`.
    fn proof_step(&self, n: NodeId, ind: i32) -> Doc {
        let c = self.collect_children(n);
        if c.is_empty() {
            return Doc::empty();
        }
        let mut r = c[0].clone();
        for d in &c[1..c.len() - 1] {
            r = r.append_space(d);
        }
        if c.len() > 1 {
            let proof = c[c.len() - 1].clone();
            let zero = self.tree.zero(n);
            let last = zero.and_then(|z| z.last().copied());
            let nested = last.map_or(false, |l| {
                let k = self.kind(l);
                k == N_InnerProof || k == N_Proof
            });
            let multi_line = zero.map_or(false, |z| {
                z.iter()
                    .take(z.len().saturating_sub(1))
                    .any(|&x| self.contains_junction_list(x, false))
            });
            if nested || self.first_has_comments(last) || multi_line {
                r = r.append(&Doc::line().append(&proof).indent(ind));
            } else {
                r = Doc::group(&r.append(&Doc::line_or_space().append(&proof).indent(ind)));
            }
        }
        r
    }

    /// `DefStepConstruct`.
    fn def_step(&self, n: NodeId) -> CR {
        let z = match self.tree.zero(n) {
            Some(z) if !z.is_empty() => z,
            _ => return Ok(Doc::empty()),
        };
        let has_kw = self.image(z[0]) == "DEFINE";
        let first = if has_kw { 1 } else { 0 };
        if first >= z.len() {
            return Ok(self.child(z[0]));
        }
        let mut defs = self.child(z[first]);
        for &c in &z[first + 1..] {
            defs = defs.append_line(&self.child(c));
        }
        if has_kw {
            let kw = self.child(z[0]);
            return Ok(kw.append_space(&defs.indent(jlen(self.image(z[0])) + 1)));
        }
        Ok(defs)
    }

    /// `AssumeProveConstruct`.
    fn assume_prove(&self, n: NodeId) -> CR {
        let z = self.z(n)?;
        let prove = z
            .iter()
            .position(|&c| self.image(c) == "PROVE")
            .map_or(-1, |p| p as i64);
        let mut assume = self.child(at(z, 0)?);
        let mut i = 1i64;
        while i < prove {
            assume = assume.append_space(&self.child(z[i as usize]));
            i += 1;
        }
        let mut pd = self.child(at(z, prove)?);
        let mut i = prove + 1;
        while i < z.len() as i64 {
            pd = pd.append_space(&self.child(z[i as usize]));
            i += 1;
        }
        Ok(Doc::group(
            &assume.append(&Doc::line_or_space().append(&pd)),
        ))
    }

    /// `PickStepConstruct`.
    fn pick_step(&self, n: NodeId, ind: i32) -> CR {
        let z = self.z(n)?;
        let mut header = self.child(at(z, 0)?);
        let mut i = 1i64;
        while i < z.len() as i64 - 1 {
            header = header.append_space(&self.child(z[i as usize]));
            i += 1;
        }
        let body_node = at(z, z.len() as i64 - 1)?;
        let body = self.child(body_node);
        let k = self.kind(body_node);
        if k == N_ConjList || k == N_DisjList {
            return Ok(header.append(&Doc::line().append(&body).indent(ind)));
        }
        Ok(Doc::group(
            &header.append(&Doc::line_or_space().append(&body).indent(ind)),
        ))
    }
}

/// `BaseConstructFormatter.lastLineLength`: the length of the last line of
/// the document rendered with the default width.
fn last_line_length(d: &Doc) -> i32 {
    let r = d.render_default();
    match r.rfind('\n') {
        None => jlen(&r),
        Some(i) => jlen(&r[i + 1..]),
    }
}

/// `StringConstruct.escapeString`.
fn escape_string(s: &str) -> String {
    if jlen(s) < 2 || !s.starts_with('"') || !s.ends_with('"') {
        return s.to_string();
    }
    let content = &s[1..s.len() - 1];
    let mut r = String::from("\"");
    for c in content.chars() {
        match c {
            '\\' => r.push_str("\\\\"),
            '"' => r.push_str("\\\""),
            '\t' => r.push_str("\\t"),
            '\n' => r.push_str("\\n"),
            '\r' => r.push_str("\\r"),
            '\u{c}' => r.push_str("\\f"),
            c => r.push(c),
        }
    }
    r.push('"');
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_count() {
        assert_eq!(java_lines_count(""), 0);
        assert_eq!(java_lines_count("\\* c\n"), 1);
        assert_eq!(java_lines_count("\n    (*"), 2);
        assert_eq!(java_lines_count("a\r\nb"), 2);
        assert_eq!(java_lines_count("a\n\n"), 2);
    }
}

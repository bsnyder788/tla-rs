//! Port of SANY's XML exporter (`tla2sany.xml.XMLExporter`, `SymbolContext`,
//! `XMLExporterExitCode`, `XMLExportingException` and the `export` /
//! `exportDefinition` / `getLevelElement` / `getSymbolElement` methods of the
//! semantic nodes).
//!
//! The semantic graph of `generator.rs` is exported the way Java builds its
//! DOM; [`Elem::serialize`] then writes it exactly like the JDK's
//! `Transformer` (XML declaration, two-space indentation, character
//! escaping). The `<context>` entries are emitted in the iteration order of
//! the `java.util.HashMap` the Java exporter collects them in, keyed by the
//! node uids (`SemanticNode.myUID`), which the generator assigns in the order
//! Java creates its nodes.

use crate::generator::Analyzer;
use crate::level::*;
use crate::ModuleSet;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};

/// The XML schema of the output (`tla2sany/xml/sany.xsd`).
pub const SANY_XSD: &str = include_str!("../xml/sany.xsd");

// ------------------------------------------------------------------ exit codes

/// `XMLExporterExitCode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitCode {
    Ok,
    ArgsParsingFailure,
    SpecParsingFailure,
    XmlCannotFindEmbeddedSchemaFile,
    XmlConfigurationFailure,
    XmlTransformationFailure,
    XmlSchemaValidationFailure,
    XmlUnrepresentableCharacter,
}

impl ExitCode {
    pub const ALL: [ExitCode; 8] = [
        ExitCode::Ok,
        ExitCode::ArgsParsingFailure,
        ExitCode::SpecParsingFailure,
        ExitCode::XmlCannotFindEmbeddedSchemaFile,
        ExitCode::XmlConfigurationFailure,
        ExitCode::XmlTransformationFailure,
        ExitCode::XmlSchemaValidationFailure,
        ExitCode::XmlUnrepresentableCharacter,
    ];

    pub fn code(self) -> i32 {
        match self {
            ExitCode::Ok => 0,
            ExitCode::ArgsParsingFailure => 1,
            ExitCode::SpecParsingFailure => 2,
            ExitCode::XmlCannotFindEmbeddedSchemaFile => 3,
            ExitCode::XmlConfigurationFailure => 4,
            ExitCode::XmlTransformationFailure => 5,
            ExitCode::XmlSchemaValidationFailure => 6,
            ExitCode::XmlUnrepresentableCharacter => 7,
        }
    }

    /// Whether the code indicates a bug in the exporter.
    pub fn is_bug(self) -> bool {
        matches!(
            self,
            ExitCode::XmlCannotFindEmbeddedSchemaFile
                | ExitCode::XmlConfigurationFailure
                | ExitCode::XmlTransformationFailure
                | ExitCode::XmlSchemaValidationFailure
        )
    }

    /// `fromCode`; `None` for an unknown code (Java:
    /// `IllegalArgumentException`).
    pub fn from_code(code: i32) -> Option<ExitCode> {
        ExitCode::ALL.iter().copied().find(|c| c.code() == code)
    }
}

/// `XMLExportingException`.
#[derive(Clone, Debug)]
pub struct XmlExportingException {
    pub code: ExitCode,
    pub message: String,
    /// Text Java prints for the nested exception (its stack trace).
    pub nested: Option<String>,
}

impl XmlExportingException {
    fn new(code: ExitCode, message: impl Into<String>) -> Self {
        XmlExportingException {
            code,
            message: message.into(),
            nested: None,
        }
    }
}

impl std::fmt::Display for XmlExportingException {
    /// `Throwable.toString` (plus the nested stack trace, as Java).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "tla2sany.xml.XMLExportingException: {}", self.message)?;
        if let Some(n) = &self.nested {
            write!(f, "\n{}", n)?;
        }
        Ok(())
    }
}

// ------------------------------------------------------------------------ DOM

/// A DOM node.
#[derive(Clone, Debug, PartialEq)]
pub enum XNode {
    Elem(Elem),
    Text(String),
    CData(String),
}

/// A DOM element (no attributes: the exporter never sets any).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Elem {
    pub name: String,
    pub children: Vec<XNode>,
}

impl Elem {
    pub fn new(name: &str) -> Elem {
        Elem {
            name: name.to_string(),
            children: vec![],
        }
    }

    /// `appendText`: `<name>txt</name>`.
    fn text(name: &str, txt: impl Into<String>) -> Elem {
        Elem {
            name: name.to_string(),
            children: vec![XNode::Text(txt.into())],
        }
    }

    /// `appendElement`: `<name>e</name>`.
    fn wrap(name: &str, e: Elem) -> Elem {
        Elem {
            name: name.to_string(),
            children: vec![XNode::Elem(e)],
        }
    }

    fn push(&mut self, e: Elem) {
        self.children.push(XNode::Elem(e));
    }

    fn push_front(&mut self, e: Elem) {
        self.children.insert(0, XNode::Elem(e));
    }

    /// The element children.
    pub fn elements(&self) -> impl Iterator<Item = &Elem> {
        self.children.iter().filter_map(|c| match c {
            XNode::Elem(e) => Some(e),
            _ => None,
        })
    }

    /// The first element child named `name`.
    pub fn child(&self, name: &str) -> Option<&Elem> {
        self.elements().find(|e| e.name == name)
    }

    /// `getElementsByTagName`: the descendants named `name`, in document
    /// order.
    pub fn descendants(&self, name: &str) -> Vec<&Elem> {
        fn walk<'a>(e: &'a Elem, name: &str, out: &mut Vec<&'a Elem>) {
            for c in e.elements() {
                if c.name == name {
                    out.push(c);
                }
                walk(c, name, out);
            }
        }
        let mut out = vec![];
        walk(self, name, &mut out);
        out
    }

    /// `getTextContent`.
    pub fn text_content(&self) -> String {
        let mut s = String::new();
        fn walk(e: &Elem, s: &mut String) {
            for c in &e.children {
                match c {
                    XNode::Elem(x) => walk(x, s),
                    XNode::Text(t) | XNode::CData(t) => s.push_str(t),
                }
            }
        }
        walk(self, &mut s);
        s
    }

    /// The document as the JDK's `Transformer` writes it (UTF-8, with the
    /// XML declaration; `indent`: `OutputKeys.INDENT` with an indent amount
    /// of 2).
    pub fn serialize(&self, indent: bool) -> String {
        let mut out = String::with_capacity(1 << 16);
        out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?>");
        if indent {
            out.push('\n');
        }
        self.write(&mut out, 0, indent);
        if indent {
            out.push('\n');
        }
        out
    }

    fn write(&self, out: &mut String, depth: usize, indent: bool) {
        out.push('<');
        out.push_str(&self.name);
        let has_content = self.children.iter().any(|c| match c {
            XNode::Text(t) | XNode::CData(t) => !t.is_empty(),
            _ => true,
        });
        if !has_content {
            out.push_str("/>");
            return;
        }
        out.push('>');
        let has_elems = self.children.iter().any(|c| matches!(c, XNode::Elem(_)));
        for c in &self.children {
            match c {
                XNode::Elem(e) => {
                    if indent {
                        out.push('\n');
                        for _ in 0..(depth + 1) * 2 {
                            out.push(' ');
                        }
                    }
                    e.write(out, depth + 1, indent);
                }
                XNode::Text(t) => escape_text(t, out),
                XNode::CData(t) if t.is_empty() => {}
                XNode::CData(t) => {
                    out.push_str("<![CDATA[");
                    out.push_str(&t.replace("]]>", "]]]]><![CDATA[>"));
                    out.push_str("]]>");
                }
            }
        }
        if indent && has_elems {
            out.push('\n');
            for _ in 0..depth * 2 {
                out.push(' ');
            }
        }
        out.push_str("</");
        out.push_str(&self.name);
        out.push('>');
    }
}

/// Character data as the JDK's serializer (`ToStream`) writes it.
fn escape_text(t: &str, out: &mut String) {
    for ch in t.chars() {
        match ch {
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '\r' => out.push_str("&#13;"),
            '\u{7f}'..='\u{9f}' => out.push_str(&format!("&#{};", ch as u32)),
            c if (c as u32) > 0xFFFF => out.push_str(&format!("&#{};", c as u32)),
            c => out.push(c),
        }
    }
}

/// A minimal XML parser (for well-formed documents without attributes,
/// processing instructions other than the declaration, DOCTYPEs or
/// comments: the exporter's output). Used by the tests.
pub fn parse_xml(s: &str) -> Result<Elem, String> {
    let b = s.as_bytes();
    let mut i = 0;
    if s.starts_with("<?xml") {
        i = s.find("?>").ok_or("unterminated XML declaration")? + 2;
    }
    fn skip_ws(b: &[u8], i: &mut usize) {
        while *i < b.len() && (b[*i] as char).is_ascii_whitespace() {
            *i += 1;
        }
    }
    fn unescape(t: &str) -> Result<String, String> {
        let mut out = String::new();
        let mut rest = t;
        while let Some(p) = rest.find('&') {
            out.push_str(&rest[..p]);
            let q = rest[p..].find(';').ok_or("unterminated reference")? + p;
            let r = &rest[p + 1..q];
            match r {
                "lt" => out.push('<'),
                "gt" => out.push('>'),
                "amp" => out.push('&'),
                "quot" => out.push('"'),
                "apos" => out.push('\''),
                _ if r.starts_with("#x") => out.push(
                    char::from_u32(u32::from_str_radix(&r[2..], 16).map_err(|e| e.to_string())?)
                        .ok_or("bad character reference")?,
                ),
                _ if r.starts_with('#') => out.push(
                    char::from_u32(r[1..].parse::<u32>().map_err(|e| e.to_string())?)
                        .ok_or("bad character reference")?,
                ),
                _ => return Err(format!("unknown entity &{};", r)),
            }
            rest = &rest[q + 1..];
        }
        out.push_str(rest);
        Ok(out)
    }
    fn element(s: &str, b: &[u8], i: &mut usize) -> Result<Elem, String> {
        if b.get(*i) != Some(&b'<') {
            return Err(format!("expected '<' at {}", i));
        }
        *i += 1;
        let start = *i;
        while *i < b.len()
            && !matches!(b[*i], b'>' | b'/')
            && !(b[*i] as char).is_ascii_whitespace()
        {
            *i += 1;
        }
        let mut e = Elem::new(&s[start..*i]);
        skip_ws(b, i);
        if s[*i..].starts_with("/>") {
            *i += 2;
            return Ok(e);
        }
        if b.get(*i) != Some(&b'>') {
            return Err(format!("attributes are not supported (at {})", i));
        }
        *i += 1;
        loop {
            if *i >= b.len() {
                return Err(format!("unterminated element {}", e.name));
            }
            if s[*i..].starts_with("</") {
                *i += 2;
                let st = *i;
                while *i < b.len() && b[*i] != b'>' {
                    *i += 1;
                }
                if s[st..*i].trim() != e.name {
                    return Err(format!("mismatched end tag {} for {}", &s[st..*i], e.name));
                }
                *i += 1;
                // Drop whitespace-only text between elements (indentation).
                let has_elems = e.children.iter().any(|c| matches!(c, XNode::Elem(_)));
                if has_elems {
                    e.children
                        .retain(|c| !matches!(c, XNode::Text(t) if t.trim().is_empty()));
                }
                return Ok(e);
            }
            if s[*i..].starts_with("<![CDATA[") {
                *i += 9;
                let end = s[*i..].find("]]>").ok_or("unterminated CDATA")? + *i;
                let data = s[*i..end].to_string();
                *i = end + 3;
                match e.children.last_mut() {
                    Some(XNode::CData(d)) => d.push_str(&data),
                    _ => e.children.push(XNode::CData(data)),
                }
                continue;
            }
            if b[*i] == b'<' {
                let c = element(s, b, i)?;
                e.children.push(XNode::Elem(c));
                continue;
            }
            let st = *i;
            while *i < b.len() && b[*i] != b'<' {
                *i += 1;
            }
            e.children.push(XNode::Text(unescape(&s[st..*i])?));
        }
    }
    skip_ws(b, &mut i);
    let root = element(s, b, &mut i)?;
    skip_ws(b, &mut i);
    if i != b.len() {
        return Err(format!("content after the root element at {}", i));
    }
    Ok(root)
}

// ---------------------------------------------------------- java.util.HashMap

/// The iteration order of a `java.util.HashMap<Integer, ?>` into which the
/// given keys were put, in this order (each key once).
fn java_hashmap_order(keys: &[u32]) -> Vec<u32> {
    fn hash(k: u32) -> u32 {
        k ^ (k >> 16)
    }
    let mut n: usize = 16;
    let mut tab: Vec<Vec<u32>> = vec![vec![]; n];
    let mut size = 0usize;
    let resize = |tab: &mut Vec<Vec<u32>>, n: &mut usize| {
        // Each bin splits into a low and a high bin, keeping its order.
        let nn = *n * 2;
        let mut nt: Vec<Vec<u32>> = vec![vec![]; nn];
        for bin in tab.iter() {
            for &k in bin {
                nt[(hash(k) as usize) & (nn - 1)].push(k);
            }
        }
        *tab = nt;
        *n = nn;
    };
    for &k in keys {
        let i = (hash(k) as usize) & (n - 1);
        tab[i].push(k);
        if tab[i].len() > 8 && n < 64 {
            // treeifyBin on a small table resizes instead.
            resize(&mut tab, &mut n);
        }
        // (A bin of more than 8 entries in a table of 64 or more would be
        // turned into a tree, whose iteration order differs; with the
        // exporter's dense uids that does not happen.)
        size += 1;
        if size > n * 3 / 4 {
            resize(&mut tab, &mut n);
        }
    }
    tab.into_iter().flatten().collect()
}

// ------------------------------------------------------------------- exporter

/// A symbol that can be referenced (`SymbolNode`), or a theorem/assumption.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Sym {
    Node(Id),
    Mod(ModId),
    /// The `i`-th phony `FormalParamNode` of a built-in operator.
    BuiltinParam(Id, usize),
}

/// Parsed `Location` of a node.
struct Loc {
    bl: u32,
    bc: u32,
    el: u32,
    ec: u32,
    file: String,
}

fn parse_loc(s: &str) -> Option<Loc> {
    if s == BUILTIN_LOC {
        return Some(Loc {
            bl: 0,
            bc: 0,
            el: 0,
            ec: 0,
            file: BUILTIN_LOC.to_string(),
        });
    }
    let rest = s.strip_prefix("line ")?;
    let (bl, rest) = rest.split_once(", col ")?;
    let (bc, rest) = rest.split_once(" to line ")?;
    let (el, rest) = rest.split_once(", col ")?;
    let (ec, file) = rest.split_once(" of module ")?;
    Some(Loc {
        bl: bl.parse().ok()?,
        bc: bc.parse().ok()?,
        el: el.parse().ok()?,
        ec: ec.parse().ok()?,
        file: file.to_string(),
    })
}

/// `SemanticNode.getLocationElement`.
fn location_element(loc: &str) -> Option<Elem> {
    let l = parse_loc(loc)?;
    let mut e = Elem::new("location");
    let mut col = Elem::new("column");
    col.push(Elem::text("begin", l.bc.to_string()));
    col.push(Elem::text("end", l.ec.to_string()));
    let mut line = Elem::new("line");
    line.push(Elem::text("begin", l.bl.to_string()));
    line.push(Elem::text("end", l.el.to_string()));
    e.push(col);
    e.push(line);
    e.push(Elem::text("filename", l.file));
    Some(e)
}

/// Options of [`export_spec`].
#[derive(Clone, Copy, Debug, Default)]
pub struct ExportOptions {
    /// `-r`: only the root module's own declarations and definitions.
    pub restricted: bool,
    /// `-u`: unbox the pre-comments.
    pub uncomment: bool,
    /// `-t` turns this off.
    pub pretty: bool,
    /// `-o`: skip the schema validation.
    pub offline: bool,
}

struct Exporter<'a> {
    g: &'a Graph,
    ms: &'a ModuleSet,
    keys: HashSet<u32>,
    entries: HashMap<u32, Elem>,
    order: Vec<u32>,
    /// `SymbolContext.OTHER_BUG` (its flag array is shared by all copies).
    other_bug: bool,
    restricted: bool,
    /// Comments before each token, by file module.
    comments: HashMap<String, HashMap<(u32, u32), Vec<String>>>,
}

impl<'a> Exporter<'a> {
    fn uid(&self, s: Sym) -> u32 {
        match s {
            Sym::Node(id) => self.g.nodes[id].uid,
            Sym::Mod(m) => self.g.mods[m].uid,
            Sym::BuiltinParam(op, i) => self.g.nodes[op].uid + 1 + i as u32,
        }
    }

    /// `SymbolNode.export` (and the overrides of `TheoremNode`,
    /// `AssumeNode`, `ThmOrAssumpDefNode`): put the definition into the
    /// context and return a reference to it.
    fn sym_ref(&mut self, s: Sym) -> Elem {
        let k = self.uid(s);
        if self.keys.insert(k) {
            let e = self.definition(s);
            self.entries.insert(k, e);
            self.order.push(k);
        }
        let mut e = Elem::new(self.node_ref(s));
        e.push(Elem::text("UID", k.to_string()));
        e
    }

    fn node_ref(&self, s: Sym) -> &'static str {
        match s {
            Sym::Mod(_) => "ModuleNodeRef",
            Sym::BuiltinParam(..) => "FormalParamNodeRef",
            Sym::Node(id) => match self.g.kind(id) {
                NK::Decl(_) => "OpDeclNodeRef",
                NK::FormalParam => "FormalParamNodeRef",
                NK::OpDef(d) => match d.kind {
                    DefKind::UserDefined | DefKind::NumberedProofStep => "UserDefinedOpKindRef",
                    DefKind::BuiltIn => "BuiltInKindRef",
                    DefKind::ModuleInstance => "ModuleInstanceKindRef",
                },
                NK::ThmDef(d) => {
                    if d.is_theorem {
                        "TheoremDefRef"
                    } else {
                        "AssumeDefRef"
                    }
                }
                NK::Theorem { .. } => "TheoremNodeRef",
                NK::Assume { .. } => "AssumeNodeRef",
                NK::ModuleRef(_) => "ModuleNodeRef",
                _ => "UnknownRef",
            },
        }
    }

    /// `getLevel()` if it does not throw.
    fn level(&self, id: Id) -> Option<u8> {
        let n = &self.g.nodes[id];
        match &n.kind {
            NK::Instance { .. } => Some(0),
            NK::Assume { expr, .. } => self.level(*expr),
            NK::Label(l) => {
                if n.checked == 0 {
                    None
                } else {
                    self.level(l.body)
                }
            }
            NK::ModuleRef(_) | NK::Null => None,
            _ => {
                if n.checked == 0 {
                    None
                } else {
                    Some(n.ld.level)
                }
            }
        }
    }

    /// Prepend the level (if known) and the location (if any) to `e`.
    fn decorate(&self, id: Id, mut e: Elem) -> Elem {
        if let Some(l) = self.level(id) {
            e.push_front(Elem::text("level", l.to_string()));
        }
        if let Some(loc) = location_element(&self.g.nodes[id].loc) {
            e.push_front(loc);
        }
        e
    }

    /// `exportDefinition` of a symbol (or theorem/assumption).
    fn definition(&mut self, s: Sym) -> Elem {
        match s {
            Sym::Mod(m) => {
                let e = self.module_element(m);
                match location_element(&self.g.mods[m].loc) {
                    Some(loc) => {
                        let mut e = e;
                        e.push_front(loc);
                        e
                    }
                    None => e,
                }
            }
            Sym::BuiltinParam(_, i) => {
                let mut e = Elem::new("FormalParamNode");
                e.push(Elem::text("uniquename", format!("Formal_{}", i)));
                e.push(Elem::text("arity", "0"));
                e
            }
            Sym::Node(id) => {
                let e = match self.g.kind(id) {
                    NK::Theorem { .. } => self.theorem_element(id),
                    NK::Assume { .. } => self.assume_element(id),
                    NK::ModuleRef(m) => return self.definition(Sym::Mod(*m)),
                    _ => self.symbol_element(id),
                };
                self.decorate(id, e)
            }
        }
    }

    /// `getSymbolElement`.
    fn symbol_element(&mut self, id: Id) -> Elem {
        let g = self.g;
        let n = &g.nodes[id];
        match &n.kind {
            NK::Decl(k) => {
                let mut e = Elem::new("OpDeclNode");
                e.push(Elem::text("uniquename", n.name.to_string()));
                e.push(Elem::text("arity", n.arity.to_string()));
                let kind = match k {
                    DeclKind::Constant => 2,
                    DeclKind::Variable => 3,
                    DeclKind::NewConstant => 24,
                    DeclKind::NewVariable => 25,
                    DeclKind::NewState => 26,
                    DeclKind::NewAction => 27,
                    DeclKind::NewTemporal => 28,
                };
                e.push(Elem::text("kind", kind.to_string()));
                e
            }
            NK::FormalParam => {
                let mut e = Elem::new("FormalParamNode");
                e.push(Elem::text("uniquename", n.name.to_string()));
                e.push(Elem::text("arity", n.arity.to_string()));
                e
            }
            NK::ThmDef(d) => {
                let mut e = Elem::new(if d.is_theorem {
                    "TheoremDefNode"
                } else {
                    "AssumeDef"
                });
                e.push(Elem::text("uniquename", n.name.to_string()));
                if let Some(b) = d.body {
                    let b = self.export(b);
                    e.push(b);
                }
                e
            }
            NK::OpDef(d) => match d.kind {
                DefKind::BuiltIn => {
                    let mut e = Elem::new("BuiltInKind");
                    e.push(Elem::text("uniquename", n.name.to_string()));
                    e.push(Elem::text("arity", n.arity.to_string()));
                    if n.arity >= 0 {
                        let mut ps = Elem::new("params");
                        for i in 0..n.arity as usize {
                            let mut lp = Elem::new("leibnizparam");
                            let r = self.sym_ref(Sym::BuiltinParam(id, i));
                            lp.push(r);
                            if d.is_leibniz_arg.get(i).copied().unwrap_or(false) {
                                lp.push(Elem::new("leibniz"));
                            }
                            ps.push(lp);
                        }
                        e.push(ps);
                    }
                    e
                }
                DefKind::ModuleInstance => {
                    let mut e = Elem::new("ModuleInstanceKind");
                    e.push(Elem::text("uniquename", n.name.to_string()));
                    if d.local {
                        e.push(Elem::new("local"));
                    }
                    e
                }
                DefKind::UserDefined | DefKind::NumberedProofStep => {
                    let d = d.clone();
                    let mut e = Elem::new("UserDefinedOpKind");
                    e.push(Elem::text("uniquename", n.name.to_string()));
                    e.push(Elem::text("arity", n.arity.to_string()));
                    let src = d.source.unwrap_or(id);
                    let r = self.sym_ref(Sym::Node(src));
                    e.push(Elem::wrap("originalOperator", r));
                    let m = d.module.unwrap_or(0);
                    let r = self.sym_ref(Sym::Mod(m));
                    e.push(Elem::wrap("originallyDefinedInModule", r));
                    if let Some(b) = d.body {
                        let b = self.export(b);
                        e.push(Elem::wrap("body", b));
                    }
                    let mut ps = Elem::new("params");
                    for (i, &p) in d.params.iter().enumerate() {
                        let mut lp = Elem::new("leibnizparam");
                        let r = self.sym_ref(Sym::Node(p));
                        lp.push(r);
                        if d.is_leibniz_arg.get(i).copied().unwrap_or(false) {
                            lp.push(Elem::new("leibniz"));
                        }
                        ps.push(lp);
                    }
                    e.push(ps);
                    let pc = self.pre_comments(id);
                    if !pc.is_empty() {
                        let joined: Vec<String> = pc
                            .iter()
                            .map(|c| c.trim_end().to_string())
                            .filter(|c| !c.is_empty())
                            .collect();
                        let mut c = Elem::new("pre-comments");
                        c.children.push(XNode::CData(joined.join("\n")));
                        e.push(c);
                    }
                    if d.in_recursive {
                        e.push(Elem::new("recursive"));
                    }
                    if d.recursive_section >= 0 {
                        e.push(Elem::text(
                            "recursiveSection",
                            d.recursive_section.to_string(),
                        ));
                    }
                    if d.local {
                        e.push(Elem::new("local"));
                    }
                    e
                }
            },
            _ => Elem::new("Unknown"),
        }
    }

    /// The comments attached to the first token of a node's syntax tree.
    fn pre_comments(&mut self, id: Id) -> Vec<String> {
        let Some(l) = parse_loc(&self.g.nodes[id].loc) else {
            return vec![];
        };
        if l.file == BUILTIN_LOC {
            return vec![];
        }
        if !self.comments.contains_key(&l.file) {
            let m = self.file_comments(&l.file);
            self.comments.insert(l.file.clone(), m);
        }
        self.comments[&l.file]
            .get(&(l.bl, l.bc))
            .cloned()
            .unwrap_or_default()
    }

    fn file_comments(&self, module: &str) -> HashMap<(u32, u32), Vec<String>> {
        let mut out = HashMap::new();
        let Some(m) = self.ms.get_parsed(module) else {
            return out;
        };
        let file = m.file.to_string();
        let src = std::fs::read_to_string(&file)
            .ok()
            .map(|text| {
                let stem = Path::new(&file)
                    .file_stem()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default();
                if stem != module {
                    if let Some(x) = crate::extract_monolith_module(&text, module) {
                        return x;
                    }
                }
                text
            })
            .or_else(|| {
                crate::STANDARD_MODULES
                    .iter()
                    .find(|(n, _)| format!("{}.tla", n) == file)
                    .map(|(_, s)| s.to_string())
            });
        if let Some(src) = src {
            if let Ok((toks, cs)) = crate::lexer::tokenize_with_comments(&src) {
                for (t, c) in toks.iter().zip(cs) {
                    if !c.is_empty() {
                        out.insert((t.line, t.col), c);
                    }
                }
            }
        }
        out
    }

    /// `ModuleNode.getSymbolElement`.
    fn module_element(&mut self, m: ModId) -> Elem {
        let g = self.g;
        let md = &g.mods[m];
        let mut e = Elem::new("ModuleNode");
        e.push(Elem::text("uniquename", md.name.clone()));
        let mut ext = Elem::new("extends");
        let mut names: Vec<String> = md.extends.iter().map(|x| g.mods[*x].name.clone()).collect();
        names.sort_by(|a, b| java_compare(a, b));
        names.dedup();
        for n in names {
            ext.push(Elem::text("uniquename", n));
        }
        e.push(ext);
        let filter = |this: &Self, id: Id| -> bool {
            if !this.restricted {
                return true;
            }
            match g.kind(id) {
                NK::Decl(_) => this.decl_module(id) == Some(m),
                NK::OpDef(d) => d.module == Some(m),
                NK::ThmDef(d) => d.module == Some(m),
                _ => true,
            }
        };
        for &c in &md.java_consts {
            if filter(self, c) {
                let r = self.sym_ref(Sym::Node(c));
                e.push(r);
            }
        }
        for &v in &md.java_vars {
            if filter(self, v) {
                let r = self.sym_ref(Sym::Node(v));
                e.push(r);
            }
        }
        for &d in &md.op_defs {
            if filter(self, d) {
                let r = self.sym_ref(Sym::Node(d));
                e.push(r);
            }
        }
        for t in self.top_level(m) {
            let x = self.export(t);
            e.push(x);
        }
        for &inner in &md.inner {
            let r = self.sym_ref(Sym::Mod(inner));
            e.push(r);
        }
        e
    }

    /// The module a declaration belongs to.
    fn decl_module(&self, id: Id) -> Option<ModId> {
        self.g
            .mods
            .iter()
            .position(|md| md.constant_decls.contains(&id) || md.variable_decls.contains(&id))
    }

    /// `ModuleNode.getTopLevel()`: the top-level nodes of the extended
    /// modules (`copyTopLevel`), then the module's own.
    fn top_level(&self, m: ModId) -> Vec<Id> {
        let md = &self.g.mods[m];
        let mut out = vec![];
        for &e in &md.extends {
            out.extend(self.top_level(e));
        }
        out.extend(md.top_level.iter().copied());
        out
    }

    /// `SemanticNode.export` of a node (references for symbols, theorems
    /// and assumptions).
    fn export(&mut self, id: Id) -> Elem {
        match self.g.kind(id) {
            NK::Decl(_)
            | NK::FormalParam
            | NK::OpDef(_)
            | NK::ThmDef(_)
            | NK::Theorem { .. }
            | NK::Assume { .. } => self.sym_ref(Sym::Node(id)),
            NK::ModuleRef(m) => self.sym_ref(Sym::Mod(*m)),
            _ => {
                let e = self.level_element(id);
                self.decorate(id, e)
            }
        }
    }

    fn theorem_element(&mut self, id: Id) -> Elem {
        let NK::Theorem { def, body, proof } = self.g.kind(id).clone() else {
            unreachable!()
        };
        let mut e = Elem::new("TheoremNode");
        if let Some(d) = def {
            let r = self.sym_ref(Sym::Node(d));
            e.push(Elem::wrap("definition", r));
        }
        let b = self.export(body);
        e.push(Elem::wrap("body", b));
        if let Some(p) = proof {
            let p = self.export(p);
            e.push(p);
        }
        if self.g.x.suffices.contains(&id) {
            e.push(Elem::new("suffices"));
        }
        e
    }

    fn assume_element(&mut self, id: Id) -> Elem {
        let NK::Assume { expr, def } = self.g.kind(id).clone() else {
            unreachable!()
        };
        let mut e = Elem::new("AssumeNode");
        if let Some(d) = def {
            let r = self.sym_ref(Sym::Node(d));
            e.push(Elem::wrap("definition", r));
        }
        let b = self.export(expr);
        e.push(Elem::wrap("body", b));
        e
    }

    /// `getLevelElement` of the expression, proof and instance nodes.
    fn level_element(&mut self, id: Id) -> Elem {
        let g = self.g;
        let n = &g.nodes[id];
        match &n.kind {
            NK::OpAppl(a) => {
                let a = a.clone();
                let mut e = Elem::new("OpApplNode");
                // The $Case OTHER arm: a $Pair whose first operand is null.
                if &*g.name(a.op) == "$Case" && a.operands.len() > 1 {
                    if let Some(Some(last)) = a.operands.last() {
                        if let NK::OpAppl(o) = g.kind(*last) {
                            if &*g.name(o.op) == "$Pair" && o.operands.first() == Some(&None) {
                                self.other_bug = true;
                            }
                        }
                    }
                }
                let op = self.export(a.op);
                e.push(Elem::wrap("operator", op));
                let mut ope = Elem::new("operands");
                for (i, o) in a.operands.iter().enumerate() {
                    match o {
                        Some(x) => {
                            let x = self.export(*x);
                            ope.push(x);
                        }
                        None if i == 0 && self.other_bug => {
                            ope.push(Elem::wrap(
                                "StringNode",
                                Elem::text("StringValue", "$Other"),
                            ));
                        }
                        None => {}
                    }
                }
                e.push(ope);
                if !a.unbounded.is_empty() || !a.bounded.is_empty() {
                    let mut bv = Elem::new("boundSymbols");
                    for &u in &a.unbounded {
                        let mut b = Elem::new("unbound");
                        let r = self.sym_ref(Sym::Node(u));
                        b.push(r);
                        bv.push(b);
                    }
                    for (i, grp) in a.bounded.iter().enumerate() {
                        let mut b = Elem::new("bound");
                        for &p in grp {
                            let r = self.sym_ref(Sym::Node(p));
                            b.push(r);
                        }
                        if a.tuples.get(i).copied().unwrap_or(false) {
                            b.push(Elem::new("tuple"));
                        }
                        if let Some(&r) = a.ranges.get(i) {
                            let r = self.export(r);
                            b.push(r);
                        }
                        bv.push(b);
                    }
                    e.push(bv);
                }
                e
            }
            NK::Numeral => {
                let v = match g.x.lits.get(&id) {
                    Some(Lit::Num(s)) => s.clone(),
                    _ => String::new(),
                };
                Elem::wrap("NumeralNode", Elem::text("IntValue", v))
            }
            NK::Str => {
                let v = match g.x.lits.get(&id) {
                    Some(Lit::Str(s)) => s.clone(),
                    _ => String::new(),
                };
                Elem::wrap("StringNode", Elem::text("StringValue", v))
            }
            NK::Decimal => {
                let (a, b) = match g.x.lits.get(&id) {
                    Some(Lit::Dec(a, b)) => (a.clone(), b.clone()),
                    _ => (String::new(), String::new()),
                };
                let mut e = Elem::new("DecimalNode");
                let (m, x) = decimal_mantissa_exponent(&a, &b);
                e.push(Elem::text("mantissa", m));
                e.push(Elem::text("exponent", x));
                e.push(Elem::text("integralPart", a));
                e.push(Elem::text("fractionalPart", b));
                e
            }
            NK::OpArg { op } => {
                let op = *op;
                let mut e = Elem::new("OpArgNode");
                let r = self.export(op);
                e.push(Elem::wrap("argument", r));
                e
            }
            NK::LetIn { defs, body, .. } => {
                let (defs, body) = (defs.clone(), *body);
                let mut e = Elem::new("LetInNode");
                let b = self.export(body);
                e.push(Elem::wrap("body", b));
                let mut ds = Elem::new("opDefs");
                for d in defs {
                    let r = self.export(d);
                    ds.push(r);
                }
                e.push(ds);
                e
            }
            NK::Label(l) => {
                let l = l.clone();
                let mut e = Elem::new("LabelNode");
                e.push(Elem::text("uniquename", n.name.to_string()));
                e.push(Elem::text("arity", n.arity.to_string()));
                let b = self.export(l.body);
                e.push(Elem::wrap("body", b));
                let mut ps = Elem::new("params");
                for p in l.params {
                    let r = self.export(p);
                    ps.push(r);
                }
                e.push(ps);
                e
            }
            NK::SubstIn {
                substs,
                body,
                module,
                ap,
            } => {
                let (substs, body, module, ap) = (substs.clone(), *body, *module, *ap);
                let mut sb = Elem::new("substs");
                for (d, x) in substs.iter() {
                    let mut s = Elem::new("Subst");
                    let r = self.export(*d);
                    s.push(r);
                    let x = self.export(*x);
                    s.push(x);
                    sb.push(s);
                }
                let mut bdy = Elem::new("body");
                let b = self.export(body);
                bdy.push(b);
                let from = g.x.subst_from.get(&id).copied().unwrap_or(module);
                let fr = self.sym_ref(Sym::Mod(from));
                let to = self.sym_ref(Sym::Mod(module));
                let mut e = Elem::new(if ap { "APSubstInNode" } else { "SubstInNode" });
                e.push(sb);
                e.push(bdy);
                e.push(Elem::wrap("instFrom", fr));
                e.push(Elem::wrap("instTo", to));
                e
            }
            NK::At { except, comp } => {
                let (except, comp) = (*except, *comp);
                let mut e = Elem::new("AtNode");
                let obj = g
                    .opappl(except)
                    .and_then(|a| a.operands.first().copied().flatten());
                let cmp = g
                    .opappl(comp)
                    .and_then(|a| a.operands.first().copied().flatten());
                if let Some(o) = obj {
                    let x = self.export(o);
                    e.push(x);
                }
                if let Some(c) = cmp {
                    let x = self.export(c);
                    e.push(x);
                }
                e
            }
            NK::AssumeProve(ap) => {
                let ap = ap.clone();
                let mut e = Elem::new("AssumeProveNode");
                let mut ante = Elem::new("assumes");
                for a in &ap.assumes {
                    let x = self.export(*a);
                    ante.push(x);
                }
                let mut succ = Elem::new("prove");
                let p = self.export(ap.prove);
                succ.push(p);
                e.push(ante);
                e.push(succ);
                if ap.suffices {
                    e.push(Elem::new("suffices"));
                }
                if ap.boxed {
                    e.push(Elem::new("boxed"));
                }
                e
            }
            NK::NewSymb { decl, set } => {
                let (decl, set) = (*decl, *set);
                let mut e = Elem::new("NewSymbNode");
                let r = self.export(decl);
                e.push(r);
                if let Some(s) = set {
                    let x = self.export(s);
                    e.push(x);
                }
                e
            }
            NK::Instance {
                module,
                substs,
                params,
            } => {
                let (module, substs, params) = (*module, substs.clone(), params.clone());
                let mut sb = Elem::new("substs");
                for (d, x) in substs.iter() {
                    let mut s = Elem::new("Subst");
                    let r = self.export(*d);
                    s.push(r);
                    let x = self.export(*x);
                    s.push(x);
                    sb.push(s);
                }
                let mut ps = Elem::new("params");
                for p in params {
                    let r = self.export(p);
                    ps.push(r);
                }
                let mut e = Elem::new("InstanceNode");
                if !n.name.is_empty() {
                    e.push(Elem::text("uniquename", n.name.to_string()));
                }
                e.push(Elem::text("module", g.mods[module].name.clone()));
                e.push(sb);
                e.push(ps);
                if g.x.inst_local.contains(&id) {
                    e.push(Elem::new("local"));
                }
                e
            }
            NK::UseOrHide { facts } => {
                let facts = facts.clone();
                let info = g.x.uoh.get(&id).cloned().unwrap_or_default();
                let mut e = Elem::new("UseOrHideNode");
                let mut fe = Elem::new("facts");
                for f in facts {
                    let x = self.export(f);
                    fe.push(x);
                }
                let mut de = Elem::new("defs");
                for d in info.defs {
                    let x = self.export(d);
                    de.push(x);
                }
                e.push(fe);
                e.push(de);
                if info.only {
                    e.push(Elem::new("only"));
                }
                if info.hide {
                    e.push(Elem::new("hide"));
                }
                e
            }
            NK::LeafProof { facts } => {
                let facts = facts.clone();
                let info = g.x.uoh.get(&id).cloned().unwrap_or_default();
                if info.omitted {
                    return Elem::new("omitted");
                }
                if facts.is_empty() && info.defs.is_empty() {
                    return Elem::new("obvious");
                }
                let mut e = Elem::new("by");
                let mut fe = Elem::new("facts");
                for f in facts {
                    let x = self.export(f);
                    fe.push(x);
                }
                let mut de = Elem::new("defs");
                for d in info.defs {
                    let x = self.export(d);
                    de.push(x);
                }
                e.push(fe);
                e.push(de);
                if info.only {
                    e.push(Elem::new("only"));
                }
                e
            }
            NK::NonLeafProof { steps, .. } => {
                let steps = steps.clone();
                let mut e = Elem::new("steps");
                let lvl = g.x.proof_level.get(&id).copied().unwrap_or(0);
                e.push(Elem::text("proofLevel", lvl.to_string()));
                for s in steps {
                    let x = self.export(s);
                    e.push(x);
                }
                e
            }
            NK::DefStep { defs } => {
                let defs = defs.clone();
                let mut e = Elem::new("DefStepNode");
                for d in defs {
                    let x = self.export(d);
                    e.push(x);
                }
                e
            }
            _ => Elem::new("Unknown"),
        }
    }
}

/// `DecimalNode`: `Long.parseLong(a + b)` and `-b.length()`, or for values
/// out of range the unscaled value and the scale of a `BigDecimal`.
fn decimal_mantissa_exponent(a: &str, b: &str) -> (String, String) {
    let digits = format!("{}{}", a, b);
    if let Ok(m) = digits.parse::<i64>() {
        let x = if b.is_empty() {
            "0".to_string()
        } else {
            format!("-{}", b.len())
        };
        return (m.to_string(), x);
    }
    let t = digits.trim_start_matches('0');
    let m = if t.is_empty() { "0" } else { t };
    (m.to_string(), b.len().to_string())
}

/// `String.compareTo` (UTF-16 code units).
fn java_compare(a: &str, b: &str) -> std::cmp::Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// Export the semantic graph of the specification `ms` (which SANY
/// accepted) as Java's `XMLExporter.specToXMLStream` builds it.
pub fn export_document(ms: &ModuleSet, restricted: bool, uncomment: bool) -> Elem {
    let mut a = Analyzer::new(ms);
    a.generate_all();
    let mut x = Exporter {
        g: &a.g,
        ms,
        keys: HashSet::new(),
        entries: HashMap::new(),
        order: vec![],
        other_bug: false,
        restricted,
        comments: HashMap::new(),
    };
    let mut root = Elem::new("modules");
    // ExternalModuleTable.getModuleNodes: the file modules in the order
    // their semantic graphs were generated; the root module last.
    let file_mods: Vec<ModId> = crate::semantic_order(ms)
        .iter()
        .filter_map(|n| x.g.mods.iter().position(|m| &m.name == n))
        .collect();
    if restricted {
        if let Some(&r) = file_mods.last() {
            let e = x.sym_ref(Sym::Mod(r));
            root.push(e);
        }
    } else {
        for m in &file_mods {
            let e = x.sym_ref(Sym::Mod(*m));
            root.push(e);
        }
    }
    // SymbolContext.getContextElement.
    let mut ctx = Elem::new("context");
    for k in java_hashmap_order(&x.order) {
        let mut entry = Elem::new("entry");
        entry.push(Elem::text("UID", k.to_string()));
        entry.push(x.entries.remove(&k).unwrap_or_default());
        ctx.push(entry);
    }
    root.push_front(ctx);
    let root_name = file_mods
        .last()
        .map(|m| x.g.mods[*m].name.clone())
        .unwrap_or_default();
    root.push_front(Elem::text("RootModule", root_name));
    if uncomment {
        fn walk(e: &mut Elem) {
            for c in e.children.iter_mut() {
                if let XNode::Elem(x) = c {
                    if x.name == "pre-comments" {
                        for cc in x.children.iter_mut() {
                            if let XNode::CData(d) = cc {
                                *d = unbox_backslash_star_comment(&unbox_comment(d));
                            }
                        }
                    }
                    walk(x);
                }
            }
        }
        walk(&mut root);
    }
    root
}

// ------------------------------------------------------------- uncommenting

/// Java's `String.split("\\r?\\n")` (trailing empty strings removed).
fn java_split_lines(s: &str) -> Vec<String> {
    let mut v: Vec<String> = s
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
        .collect();
    // A `\r` before a `\n` belongs to the separator; a trailing lone `\r`
    // does not, but `split('\n')` cannot see it, so undo for the last part.
    if !s.ends_with('\n') {
        if let Some(last) = s.rsplit('\n').next() {
            let n = v.len();
            v[n - 1] = last.to_string();
        }
    }
    while v.len() > 1 && v.last().is_some_and(|l| l.is_empty()) {
        v.pop();
    }
    if v.len() == 1 && v[0].is_empty() {
        return v;
    }
    v
}

/// `String.trim()`.
fn java_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c <= ' ')
}

/// `SyntaxTreeNode.unboxComment`.
pub fn unbox_comment(s: &str) -> String {
    if s.is_empty() {
        return s.to_string();
    }
    let (Some(start), Some(end)) = (s.find("(**"), s.rfind("**)")) else {
        return s.to_string();
    };
    if end <= start {
        return s.to_string();
    }
    let lines = java_split_lines(s);
    let mut begin_line: Option<usize> = None;
    let mut end_line: Option<usize> = None;
    for (i, l) in lines.iter().enumerate() {
        if begin_line.is_none() && l.contains("(**") {
            begin_line = Some(i);
        }
        if l.contains("**)") {
            end_line = Some(i);
        }
    }
    let (Some(bl), Some(el)) = (begin_line, end_line) else {
        return s.to_string();
    };
    if bl >= el {
        return s.to_string();
    }
    let mut out = String::new();
    for i in bl + 1..el {
        let cur: Vec<char> = lines[i].chars().collect();
        let line: &str = &lines[i];
        let b = line.find("(*").map(|p| line[..p].chars().count());
        let e = line.find("*)").map(|p| line[..p].chars().count());
        match (b, e) {
            (Some(b), Some(e)) if e > b => {
                let cs = b + 3;
                if cs <= e {
                    let content: String = cur[cs..e].iter().collect();
                    out.push_str(content.trim_end_matches(char::is_whitespace));
                }
            }
            _ => out.push_str(line),
        }
        if i < el - 1 {
            out.push('\n');
        }
    }
    out
}

/// `SyntaxTreeNode.unboxBackslashStarComment`.
pub fn unbox_backslash_star_comment(s: &str) -> String {
    if s.is_empty() {
        return s.to_string();
    }
    let lines = java_split_lines(s);
    let n = lines
        .iter()
        .filter(|l| java_trim(l).starts_with("\\*"))
        .count();
    if n < lines.len() / 2 {
        return s.to_string();
    }
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        if java_trim(line).starts_with("\\*") {
            if let Some(p) = line.find("\\*") {
                let mut cs = p + 2;
                if line.as_bytes().get(cs) == Some(&b' ') {
                    cs += 1;
                }
                if cs < line.len() {
                    out.push_str(&line[cs..]);
                }
            }
        } else {
            out.push_str(line);
        }
        if i < lines.len() - 1 {
            out.push('\n');
        }
    }
    out
}

// ------------------------------------------------- unrepresentable characters

/// The first code point XML 1.0 cannot represent, if any.
fn unrepresentable(data: &str) -> Option<u32> {
    data.chars().map(|c| c as u32).find(|&c| {
        !(c == 0x09
            || c == 0x0A
            || c == 0x0D
            || (0x20..=0xD7FF).contains(&c)
            || (0xE000..=0xFFFD).contains(&c)
            || (0x10000..=0x10FFFF).contains(&c))
    })
}

/// `findUnrepresentableCharacterData`: the code point and the name of the
/// element holding it, in document order.
fn find_unrepresentable(e: &Elem) -> Option<(u32, String)> {
    for c in &e.children {
        match c {
            XNode::Text(t) | XNode::CData(t) => {
                if let Some(cp) = unrepresentable(t) {
                    return Some((cp, e.name.clone()));
                }
            }
            XNode::Elem(x) => {
                if let Some(r) = find_unrepresentable(x) {
                    return Some(r);
                }
            }
        }
    }
    None
}

/// `XMLExporter.specToXMLString`: the XML text of the exported spec.
pub fn spec_to_xml_string(
    ms: &ModuleSet,
    opts: ExportOptions,
) -> Result<String, XmlExportingException> {
    let root = export_document(ms, opts.restricted, opts.uncomment);
    if let Some((cp, elem)) = find_unrepresentable(&root) {
        return Err(XmlExportingException::new(
            ExitCode::XmlUnrepresentableCharacter,
            format!(
                "The spec contains the character U+{:04X} in the {} element. XML 1.0 cannot \
                 represent that character in character data, not even as a numeric character \
                 reference, so the spec cannot be exported until the character is removed from it.",
                cp, elem
            ),
        ));
    }
    if !opts.offline {
        if let Err(msg) = crate::xsd::validate(&root) {
            return Err(XmlExportingException {
                code: ExitCode::XmlSchemaValidationFailure,
                message: "Failed to validate XML".into(),
                nested: Some(format!("org.xml.sax.SAXParseException: {}", msg)),
            });
        }
    }
    Ok(root.serialize(opts.pretty))
}

// ------------------------------------------------------------------------ CLI

/// The usage text (`XMLExporter.printUsage`, generated by Java's
/// `UsageGenerator` with SANY's version string).
pub fn usage() -> String {
    const B: &str = "\x1b[1m";
    const R: &str = "\x1b[0m";
    let mut s = String::new();
    s.push('\n');
    s.push_str(&format!("{B}NAME{R}\n\n"));
    s.push_str(&format!(
        "\ttla2sany.xml.XMLExporter - Emit SANY's parse tree as XML - {}\n\n\n",
        crate::SANY_VERSION
    ));
    s.push_str(&format!("{B}SYNOPSIS{R}\n\n"));
    s.push_str(&format!(
        "\t{B}tla2sany.xml.XMLExporter{R} [{B}-Iortu{R}] [{B}-help{R}] FILE\n\n"
    ));
    s.push_str(&format!("{B}DESCRIPTION{R}\n\n"));
    s.push_str("\tGiven a TLA+ file, parse that file with SANY then translate the module's semantic parse tree to XML, including all the modules depended on. The XML is printed to stdout and its output format is given by an XML Schema file (.xsd) found at https://proofs.tlapl.us/doc/web/sany.xsd.\n\n");
    s.push_str(&format!("{B}OPTIONS{R}\n\n"));
    for (opt, desc) in [
        ("-I", "Include; use given directory path to resolve module dependencies."),
        ("-help", "Print this usage information."),
        ("-o", "Offline mode; skip XML schema validation step."),
        ("-r", "Restrict mode; include only declarations and definitions of the specified module, excluding extended or instantiated modules."),
        ("-t", "Terse; format XML output without tabs or newlines."),
        ("-u", "Uncomment; process boxed comments and single-line comments (\\*) in pre-comments to extract their content."),
    ] {
        s.push_str(&format!("\t{B}{opt}{R}\n\t\t{desc}\n"));
    }
    s.push('\n');
    s.push_str(&format!("{B}TIPS{R}\n\n"));
    for tip in [
        "Only one root TLA+ file can be parsed per run.",
        "Multiple directory search paths can be given by providing multiple -I arguments.",
        "XML schema validation does not require network access.",
    ] {
        s.push_str(&format!("\t{tip}\n\n"));
    }
    s
}

/// `XMLExporter.parseSpec`: parse the spec with SANY; on failure SANY's
/// error output is written to `err`.
pub fn parse_spec(
    spec: &str,
    include_dirs: &[PathBuf],
    err: &mut dyn Write,
) -> Result<ModuleSet, XmlExportingException> {
    let failed =
        || XmlExportingException::new(ExitCode::SpecParsingFailure, "Failed to parse module.");
    // FileUtil.createNamedInputStream: the root module is looked up like
    // any other module: in the current directory, the -I directories, then
    // among the standard modules.
    let base = spec.strip_suffix(".tla").unwrap_or(spec);
    let file_name = format!("{}.tla", base);
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut search: Vec<PathBuf> = vec![cwd.clone()];
    search.extend(include_dirs.iter().cloned());
    let found = search
        .iter()
        .map(|d| d.join(&file_name))
        .find(|p| p.is_file());
    let module_name = Path::new(base)
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let fatal = |e: &crate::FrontError, err: &mut dyn Write| {
        if let Some(out) = crate::sany_parse_failure_output(base, e) {
            // SpecObj.getFileName() is the name as given.
            let out = out.replacen(
                &format!("Fatal errors while parsing TLA+ spec in file {}\n", base),
                &format!("Fatal errors while parsing TLA+ spec in file {}\n", spec),
                1,
            );
            let _ = writeln!(err, "{}", out);
        } else {
            let _ = writeln!(err, "{}", e);
        }
    };
    let parsed = match &found {
        Some(p) => crate::parse_file(p).and_then(|m| {
            crate::check_file_name(&m, p)?;
            Ok(m)
        }),
        None => match crate::STANDARD_MODULES
            .iter()
            .find(|(n, _)| *n == module_name)
        {
            Some((_, src)) => crate::parse_source(src, &file_name),
            None => {
                let mut dirs: Vec<String> = vec![cwd.display().to_string()];
                dirs.push(
                    include_dirs
                        .iter()
                        .map(|d| d.display().to_string())
                        .collect::<Vec<_>>()
                        .join(", "),
                );
                let _ = writeln!(
                    err,
                    "File does not exist: {} while looking in these directories: {}, classpath:/tla2sany/StandardModules, classpath:/",
                    cwd.join(".").join(&file_name).display(),
                    dirs.join(", ")
                );
                let msg = format!("Cannot find source file for module {}", spec);
                let _ = writeln!(
                    err,
                    "\nFatal errors while parsing TLA+ spec in file {}\n\nUnknown location\n\n{}\n*** Errors: 1\n\nUnknown location\n\n{}\n\n\n",
                    spec, msg, msg
                );
                return Err(failed());
            }
        },
    };
    let root_path = found.clone().unwrap_or_else(|| PathBuf::from(&file_name));
    let ms = match parsed
        .and_then(|m| crate::load_root_with_search_path(m, &root_path, &file_name, search.clone()))
    {
        Ok(ms) => ms,
        Err(e) => {
            fatal(&e, err);
            return Err(failed());
        }
    };
    let rep = crate::semantic::sany_report(&ms);
    if !rep.error_output.is_empty() {
        let _ = write!(err, "{}", rep.error_output);
    }
    if rep.failed {
        return Err(failed());
    }
    Ok(ms)
}

/// `XMLExporter.moduleToXML`: parse the arguments, then export the spec to
/// `out`.
pub fn module_to_xml(
    args: &[String],
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Result<(), XmlExportingException> {
    let args_err = |m: &str| XmlExportingException::new(ExitCode::ArgsParsingFailure, m);
    if args.is_empty() {
        return Err(args_err("at least one .tla file must be given"));
    }
    let mut paths: Vec<PathBuf> = vec![];
    let mut opts = ExportOptions {
        pretty: true,
        ..Default::default()
    };
    let mut lastarg: i64 = -1;
    let mut i = 0usize;
    while i + 1 < args.len() {
        match args[i].as_str() {
            "-o" => {
                opts.offline = true;
                lastarg = i as i64;
            }
            "-t" => {
                opts.pretty = false;
                lastarg = i as i64;
            }
            "-r" => {
                opts.restricted = true;
                lastarg = i as i64;
            }
            "-u" => {
                opts.uncomment = true;
                lastarg = i as i64;
            }
            "-I" => {
                i += 1;
                if i + 2 > args.len() {
                    return Err(args_err(
                        "the -I flag must be followed by a directory and at least one .tla file",
                    ));
                }
                paths.push(PathBuf::from(&args[i]));
                lastarg = i as i64;
            }
            _ => {}
        }
        i += 1;
    }
    lastarg += 1;
    if args.len() as i64 - lastarg != 1 {
        return Err(args_err("Only one TLA file to check allowed!"));
    }
    if args[args.len() - 1] == "-help" {
        let _ = write!(out, "{}", usage());
        return Ok(());
    }
    let spec = &args[lastarg as usize];
    let ms = parse_spec(spec, &paths, err)?;
    let xml = export_on_big_stack(&ms, opts)?;
    let _ = out.write_all(xml.as_bytes());
    let _ = out.flush();
    Ok(())
}

/// Run `f` on a thread with a large stack (deeply nested expressions).
fn export_on_big_stack(
    ms: &ModuleSet,
    opts: ExportOptions,
) -> Result<String, XmlExportingException> {
    struct P(*const ModuleSet);
    // SAFETY: the calling thread blocks until the worker finishes, so the
    // module set (which contains `Rc`s) is never accessed concurrently.
    unsafe impl Send for P {}
    let p = P(ms as *const ModuleSet);
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(512 << 20)
            .spawn_scoped(s, move || {
                let p = p;
                let ms = unsafe { &*p.0 };
                spec_to_xml_string(ms, opts)
            })
            .expect("spawn exporter thread")
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// `XMLExporter.run`: returns the exit code; errors go to `err`.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    match module_to_xml(args, out, err) {
        Ok(()) => ExitCode::Ok.code(),
        Err(e) => {
            if e.code == ExitCode::ArgsParsingFailure {
                let _ = writeln!(err, "ERROR: {}", e.message);
                let _ = write!(err, "{}", usage());
            } else if e.code.is_bug() {
                let _ = writeln!(err, "{}", e);
                let _ = writeln!(
                    err,
                    "This is likely a bug in the XML Exporter; please report to https://github.com/tlaplus/tlaplus/issues"
                );
            } else {
                let _ = writeln!(err, "ERROR: {}", e.message);
                if let Some(n) = &e.nested {
                    let _ = writeln!(err, "{}", n);
                }
            }
            e.code.code()
        }
    }
}

/// `XMLExporter.main`.
pub fn main_with_args(args: &[String]) -> i32 {
    let stdout = std::io::stdout();
    let stderr = std::io::stderr();
    let mut out = stdout.lock();
    let mut err = stderr.lock();
    let code = run(args, &mut out, &mut err);
    let _ = out.flush();
    code
}

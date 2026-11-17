//! Validation of the exported XML against `sany.xsd` (what Java's
//! `XMLExporter` does with `javax.xml.validation` unless `-o` is given).
//!
//! Supports the part of XML Schema that `sany.xsd` uses: global elements
//! and groups, `sequence` / `choice` with `minOccurs` / `maxOccurs`, element
//! references and local declarations, complex types with element-only (or
//! empty) content, and the simple types `xs:string`, `xs:integer` and
//! enumerations of them.

use crate::xml::{Elem, XNode};
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

/// A node of the schema document (a tiny XML reader that keeps attributes).
#[derive(Debug)]
struct XsNode {
    name: String,
    attrs: Vec<(String, String)>,
    children: Vec<XsNode>,
}

impl XsNode {
    fn attr(&self, n: &str) -> Option<&str> {
        self.attrs
            .iter()
            .find(|(k, _)| k == n)
            .map(|(_, v)| v.as_str())
    }
    /// The local name (without the `xs:` prefix).
    fn local(&self) -> &str {
        self.name.rsplit(':').next().unwrap_or(&self.name)
    }
}

fn parse_schema_doc(s: &str) -> Result<XsNode, String> {
    let b = s.as_bytes();
    let mut i = 0;
    fn skip_misc(s: &str, i: &mut usize) {
        loop {
            while *i < s.len() && s.as_bytes()[*i].is_ascii_whitespace() {
                *i += 1;
            }
            if s[*i..].starts_with("<?") {
                *i += s[*i..].find("?>").map(|p| p + 2).unwrap_or(s.len() - *i);
            } else if s[*i..].starts_with("<!--") {
                *i += s[*i..].find("-->").map(|p| p + 3).unwrap_or(s.len() - *i);
            } else {
                return;
            }
        }
    }
    fn element(s: &str, b: &[u8], i: &mut usize) -> Result<XsNode, String> {
        *i += 1; // '<'
        let st = *i;
        while *i < b.len() && !b[*i].is_ascii_whitespace() && b[*i] != b'>' && b[*i] != b'/' {
            *i += 1;
        }
        let name = s[st..*i].to_string();
        let mut attrs = vec![];
        loop {
            while *i < b.len() && b[*i].is_ascii_whitespace() {
                *i += 1;
            }
            if *i >= b.len() {
                return Err("unterminated tag".into());
            }
            if b[*i] == b'/' {
                *i += 2;
                return Ok(XsNode {
                    name,
                    attrs,
                    children: vec![],
                });
            }
            if b[*i] == b'>' {
                *i += 1;
                break;
            }
            let ks = *i;
            while *i < b.len() && b[*i] != b'=' {
                *i += 1;
            }
            let key = s[ks..*i].trim().to_string();
            *i += 1;
            while *i < b.len() && b[*i].is_ascii_whitespace() {
                *i += 1;
            }
            let q = *b.get(*i).ok_or("unterminated attribute")?;
            *i += 1;
            let vs = *i;
            while *i < b.len() && b[*i] != q {
                *i += 1;
            }
            let val = s[vs..*i]
                .replace("&lt;", "<")
                .replace("&gt;", ">")
                .replace("&quot;", "\"")
                .replace("&apos;", "'")
                .replace("&amp;", "&");
            *i += 1;
            attrs.push((key, val));
        }
        let mut children = vec![];
        loop {
            // Text (documentation) is irrelevant for validation.
            while *i < b.len() && b[*i] != b'<' {
                *i += 1;
            }
            if *i >= b.len() {
                return Err(format!("unterminated element {}", name));
            }
            if s[*i..].starts_with("<!--") {
                *i += s[*i..]
                    .find("-->")
                    .map(|p| p + 3)
                    .ok_or("unterminated comment")?;
                continue;
            }
            if s[*i..].starts_with("</") {
                *i += s[*i..].find('>').ok_or("unterminated end tag")? + 1;
                return Ok(XsNode {
                    name,
                    attrs,
                    children,
                });
            }
            children.push(element(s, b, i)?);
        }
    }
    skip_misc(s, &mut i);
    element(s, b, &mut i)
}

// ----------------------------------------------------------------- the model

#[derive(Clone, Debug)]
enum Simple {
    String,
    Integer,
    /// Enumeration (of integers if `true`).
    Enum(bool, HashSet<String>),
}

#[derive(Clone, Debug)]
enum Content {
    /// `xs:anyType` (an element declared without a type).
    Any,
    Simple(Simple),
    /// Element-only content (`None`: empty).
    Complex(Option<Particle>),
}

#[derive(Clone, Debug)]
enum Term {
    /// Index of an element declaration.
    Elem(usize),
    Seq(Vec<Particle>),
    Choice(Vec<Particle>),
    Group(String),
}

#[derive(Clone, Debug)]
struct Particle {
    term: Term,
    min: usize,
    /// `None`: unbounded.
    max: Option<usize>,
}

#[derive(Clone, Debug)]
struct Decl {
    name: String,
    content: Content,
}

struct Schema {
    decls: Vec<Decl>,
    globals: HashMap<String, usize>,
    groups: HashMap<String, Particle>,
}

struct Builder {
    decls: Vec<Decl>,
    globals: HashMap<String, usize>,
    groups: HashMap<String, Particle>,
    /// Element references, resolved once all global elements are known.
    refs: Vec<(usize, String)>,
}

impl Builder {
    fn occurs(n: &XsNode) -> (usize, Option<usize>) {
        let min = n
            .attr("minOccurs")
            .and_then(|v| v.parse().ok())
            .unwrap_or(1);
        let max = match n.attr("maxOccurs") {
            Some("unbounded") => None,
            Some(v) => v.parse().ok(),
            None => Some(1),
        };
        (min, max)
    }

    fn simple(n: &XsNode) -> Simple {
        // <xs:simpleType><xs:restriction base=..><xs:enumeration value=../>
        for r in n.children.iter().filter(|c| c.local() == "restriction") {
            let int = r.attr("base") == Some("xs:integer");
            let vals: HashSet<String> = r
                .children
                .iter()
                .filter(|c| c.local() == "enumeration")
                .filter_map(|c| c.attr("value").map(|v| v.to_string()))
                .collect();
            if vals.is_empty() {
                return if int { Simple::Integer } else { Simple::String };
            }
            return Simple::Enum(int, vals);
        }
        Simple::String
    }

    /// The declaration of an element (global or local).
    fn decl(&mut self, n: &XsNode) -> usize {
        let name = n.attr("name").unwrap_or("").to_string();
        let id = self.decls.len();
        self.decls.push(Decl {
            name,
            content: Content::Any,
        });
        let content = if let Some(t) = n.attr("type") {
            Content::Simple(if t == "xs:integer" {
                Simple::Integer
            } else {
                Simple::String
            })
        } else if let Some(st) = n.children.iter().find(|c| c.local() == "simpleType") {
            Content::Simple(Self::simple(st))
        } else if let Some(ct) = n.children.iter().find(|c| c.local() == "complexType") {
            let p = ct
                .children
                .iter()
                .find(|c| matches!(c.local(), "sequence" | "choice" | "group"))
                .map(|c| self.particle(c));
            Content::Complex(p)
        } else {
            Content::Any
        };
        self.decls[id].content = content;
        id
    }

    fn particle(&mut self, n: &XsNode) -> Particle {
        let (min, max) = Self::occurs(n);
        let term = match n.local() {
            "element" => {
                if let Some(r) = n.attr("ref") {
                    let id = self.decls.len();
                    self.decls.push(Decl {
                        name: r.to_string(),
                        content: Content::Any,
                    });
                    self.refs.push((id, r.to_string()));
                    Term::Elem(id)
                } else {
                    Term::Elem(self.decl(n))
                }
            }
            "sequence" | "choice" => {
                let parts: Vec<Particle> = n
                    .children
                    .iter()
                    .filter(|c| matches!(c.local(), "element" | "sequence" | "choice" | "group"))
                    .map(|c| self.particle(c))
                    .collect();
                if n.local() == "sequence" {
                    Term::Seq(parts)
                } else {
                    Term::Choice(parts)
                }
            }
            "group" => Term::Group(n.attr("ref").unwrap_or("").to_string()),
            _ => Term::Seq(vec![]),
        };
        Particle { term, min, max }
    }
}

fn build(root: &XsNode) -> Schema {
    let mut b = Builder {
        decls: vec![],
        globals: HashMap::new(),
        groups: HashMap::new(),
        refs: vec![],
    };
    for c in &root.children {
        match c.local() {
            "element" => {
                let id = b.decl(c);
                b.globals
                    .insert(c.attr("name").unwrap_or("").to_string(), id);
            }
            "group" => {
                if let Some(p) = c
                    .children
                    .iter()
                    .find(|x| matches!(x.local(), "sequence" | "choice"))
                {
                    let p = b.particle(p);
                    b.groups.insert(c.attr("name").unwrap_or("").to_string(), p);
                }
            }
            _ => {}
        }
    }
    // A reference has the content of the global declaration.
    for (id, r) in std::mem::take(&mut b.refs) {
        if let Some(&g) = b.globals.get(&r) {
            b.decls[id].content = b.decls[g].content.clone();
        }
    }
    Schema {
        decls: b.decls,
        globals: b.globals,
        groups: b.groups,
    }
}

fn schema() -> &'static Schema {
    static S: OnceLock<Schema> = OnceLock::new();
    S.get_or_init(|| {
        let doc = parse_schema_doc(crate::xml::SANY_XSD).expect("sany.xsd is well-formed");
        build(&doc)
    })
}

// ---------------------------------------------------------------- validation

impl Schema {
    /// The positions after matching `p` against `names` from each position
    /// in `starts`; `found` receives the declaration each matched name used.
    fn run(
        &self,
        p: &Particle,
        names: &[&str],
        starts: &HashSet<usize>,
        found: &mut HashMap<usize, usize>,
    ) -> HashSet<usize> {
        let mut result: HashSet<usize> = HashSet::new();
        if p.min == 0 {
            result.extend(starts.iter().copied());
        }
        let mut frontier = starts.clone();
        let mut count = 0usize;
        while !frontier.is_empty() && !p.max.is_some_and(|m| count >= m) {
            let next = self.term(&p.term, names, &frontier, found);
            count += 1;
            if count >= p.min {
                let fresh: HashSet<usize> = next.difference(&result).copied().collect();
                result.extend(next.iter().copied());
                // Only positions not reached before can lead further.
                frontier = fresh;
            } else {
                frontier = next;
            }
            if count > names.len() + p.min + 1 {
                break;
            }
        }
        result
    }

    fn term(
        &self,
        t: &Term,
        names: &[&str],
        starts: &HashSet<usize>,
        found: &mut HashMap<usize, usize>,
    ) -> HashSet<usize> {
        match t {
            Term::Elem(d) => {
                let mut out = HashSet::new();
                for &s in starts {
                    if s < names.len() && names[s] == self.decls[*d].name {
                        found.entry(s).or_insert(*d);
                        out.insert(s + 1);
                    }
                }
                out
            }
            Term::Seq(parts) => {
                let mut cur = starts.clone();
                for p in parts {
                    cur = self.run(p, names, &cur, found);
                    if cur.is_empty() {
                        break;
                    }
                }
                cur
            }
            Term::Choice(parts) => {
                let mut out = HashSet::new();
                for p in parts {
                    out.extend(self.run(p, names, starts, found));
                }
                out
            }
            Term::Group(g) => match self.groups.get(g) {
                Some(p) => self.run(p, names, starts, found),
                None => HashSet::new(),
            },
        }
    }

    fn check_simple(&self, s: &Simple, e: &Elem) -> Result<(), String> {
        if e.elements().next().is_some() {
            return Err(format!(
                "Element '{}' must have no element [children], and the value must be valid.",
                e.name
            ));
        }
        let v = e.text_content();
        let is_int = |v: &str| {
            let v = v.trim();
            let d = v.strip_prefix(['+', '-']).unwrap_or(v);
            !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit())
        };
        match s {
            Simple::String => Ok(()),
            Simple::Integer => {
                if is_int(&v) {
                    Ok(())
                } else {
                    Err(format!("'{}' is not a valid value for 'integer'.", v))
                }
            }
            Simple::Enum(int, vals) => {
                let key = if *int {
                    v.trim().to_string()
                } else {
                    v.clone()
                };
                if (*int && !is_int(&key)) || !vals.contains(&key) {
                    Err(format!(
                        "Value '{}' is not facet-valid with respect to the enumeration of element '{}'.",
                        v, e.name
                    ))
                } else {
                    Ok(())
                }
            }
        }
    }

    fn check(&self, d: usize, e: &Elem) -> Result<(), String> {
        match &self.decls[d].content {
            Content::Any => Ok(()),
            Content::Simple(s) => self.check_simple(s, e),
            Content::Complex(p) => {
                for c in &e.children {
                    if let XNode::Text(t) | XNode::CData(t) = c {
                        if !t.trim().is_empty() {
                            return Err(format!(
                                "Element '{}' cannot have character [children], because the type's content type is element-only.",
                                e.name
                            ));
                        }
                    }
                }
                let kids: Vec<&Elem> = e.elements().collect();
                let names: Vec<&str> = kids.iter().map(|k| k.name.as_str()).collect();
                let mut found = HashMap::new();
                let ok = match p {
                    None => names.is_empty(),
                    Some(p) => {
                        let start: HashSet<usize> = [0].into_iter().collect();
                        self.run(p, &names, &start, &mut found)
                            .contains(&names.len())
                    }
                };
                if !ok {
                    let at = names
                        .iter()
                        .enumerate()
                        .find(|(i, _)| !found.contains_key(i))
                        .map(|(_, n)| n.to_string());
                    return Err(match at {
                        Some(n) => format!(
                            "Invalid content was found starting with element '{}' (in element '{}').",
                            n, e.name
                        ),
                        None => format!("The content of element '{}' is not complete.", e.name),
                    });
                }
                for (i, k) in kids.iter().enumerate() {
                    if let Some(&cd) = found.get(&i) {
                        self.check(cd, k)?;
                    }
                }
                Ok(())
            }
        }
    }
}

/// Validate the document whose root element is `root` against the schema.
pub fn validate(root: &Elem) -> Result<(), String> {
    let s = schema();
    match s.globals.get(&root.name) {
        Some(&d) => s.check(d, root),
        None => Err(format!(
            "cvc-elt.1.a: Cannot find the declaration of element '{}'.",
            root.name
        )),
    }
}

/// Validate an XML text (as produced by the exporter) against the schema.
pub fn validate_str(xml: &str) -> Result<(), String> {
    let root = crate::xml::parse_xml(xml)?;
    validate(&root)
}

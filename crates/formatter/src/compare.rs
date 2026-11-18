//! `formatter.AstComparator`: structural comparison of two syntax trees
//! (heir arrays, pre-comments and node kinds).

use crate::st::{NodeId, Tree};

/// `AstComparator.Result`.
#[derive(Clone, Debug, PartialEq)]
pub struct AstResult {
    pub matched: bool,
    pub description: Option<String>,
    pub node_path: Vec<String>,
}

impl AstResult {
    pub fn ok() -> AstResult {
        AstResult {
            matched: true,
            description: None,
            node_path: vec![],
        }
    }
    /// `new Result(description)`: a failure without a node path.
    pub fn failure(description: impl Into<String>) -> AstResult {
        AstResult {
            matched: false,
            description: Some(description.into()),
            node_path: vec![],
        }
    }
    fn mismatch(description: String, path: &[String]) -> AstResult {
        AstResult {
            matched: false,
            description: Some(description),
            node_path: path.to_vec(),
        }
    }
    pub fn is_match(&self) -> bool {
        self.matched
    }
    /// `getDescription()`.
    pub fn description(&self) -> Option<&str> {
        self.description.as_deref()
    }
    /// `getNodePath()`.
    pub fn node_path(&self) -> &[String] {
        &self.node_path
    }
    /// `formatDiagnostic()`.
    pub fn format_diagnostic(&self) -> String {
        if self.matched {
            return "ASTs match.".into();
        }
        format!(
            "AST verification failed:\n  {}\n  Node path: {}\n",
            self.description.as_deref().unwrap_or("null"),
            self.node_path.join(" -> ")
        )
    }
}

/// `AstComparator.compare(original, formatted)` of two whole trees.
pub fn compare_trees(original: &Tree, formatted: &Tree) -> AstResult {
    compare(original, original.root, formatted, formatted.root)
}

/// `AstComparator.compare(original, formatted)`.
pub fn compare(t1: &Tree, n1: NodeId, t2: &Tree, n2: NodeId) -> AstResult {
    let mut path = vec![];
    rec(t1, n1, t2, n2, &mut path)
}

fn label(t: &Tree, n: NodeId) -> String {
    let h = t.hri(n);
    if !h.is_empty() {
        return format!("{} (kind={})", h, t.kind(n));
    }
    let img = t.image(n);
    if !img.is_empty() {
        return format!("{} (kind={})", img, t.kind(n));
    }
    format!("kind={}", t.kind(n))
}

fn rec(t1: &Tree, n1: NodeId, t2: &Tree, n2: NodeId, path: &mut Vec<String>) -> AstResult {
    path.push(label(t1, n1));
    for (a, b, which) in [
        (t1.zero(n1), t2.zero(n2), "zero"),
        (t1.one(n1), t2.one(n2), "one"),
    ] {
        if let Some(a) = a {
            let b = match b {
                None => {
                    return AstResult::mismatch(
                        format!(
                            "Node {}[] is null in formatted AST but not in original. Node: {}",
                            which,
                            t1.image(n1)
                        ),
                        path,
                    )
                }
                Some(b) => b,
            };
            if a.len() != b.len() {
                return AstResult::mismatch(
                    format!(
                        "Node {}[] length mismatch: expected {} but found {}. Node: {}",
                        which,
                        a.len(),
                        b.len(),
                        t1.image(n1)
                    ),
                    path,
                );
            }
            for i in 0..a.len() {
                let r = rec(t1, a[i], t2, b[i], path);
                if !r.matched {
                    return r;
                }
            }
        }
    }
    let r = compare_comments(t1, n1, t2, n2, path);
    if !r.matched {
        return r;
    }
    if t1.kind(n1) != t2.kind(n2) {
        return AstResult::mismatch(
            format!(
                "Node kind mismatch: expected {} ({}) but found {} ({})",
                t1.kind(n1),
                t1.image(n1),
                t2.kind(n2),
                t2.image(n2)
            ),
            path,
        );
    }
    path.pop();
    AstResult::ok()
}

fn compare_comments(t1: &Tree, n1: NodeId, t2: &Tree, n2: NodeId, path: &[String]) -> AstResult {
    let c1 = t1.comments(n1);
    let c2 = t2.comments(n2);
    let (h1, h2) = (!c1.is_empty(), !c2.is_empty());
    if h1 != h2 {
        return AstResult::mismatch(
            format!(
                "Comment presence mismatch on node: {}. Expected comments: {}, found: {}",
                t1.hri(n1),
                h1,
                h2
            ),
            path,
        );
    }
    if h1 {
        if c1.len() != c2.len() {
            return AstResult::mismatch(
                format!(
                    "Comment count mismatch on node: {}. Expected {} but found {}",
                    t1.hri(n1),
                    c1.len(),
                    c2.len()
                ),
                path,
            );
        }
        for i in 0..c1.len() {
            let a = c1[i].replace("\r\n", "\n");
            let b = c2[i].replace("\r\n", "\n");
            if a != b {
                return AstResult::mismatch(
                    format!(
                        "Comment content mismatch on node: {}. Expected: \"{}\" but found: \"{}\"",
                        t1.hri(n1),
                        a,
                        b
                    ),
                    path,
                );
            }
        }
    }
    AstResult::ok()
}

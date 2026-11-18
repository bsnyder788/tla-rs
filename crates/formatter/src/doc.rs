//! Port of the subset of `com.opencastsoftware.prettier4j` 0.3.2 (the
//! pretty-printing library the Java formatter uses): the `Doc` combinators,
//! their simplifications, `flatten`, `toString`/`equals`, and the renderer
//! (`Doc.render`, `layoutEntry`, `chooseLayout`, `layout`).
//!
//! No sources of prettier4j ship with the TLA+ tools, so this follows the
//! bytecode of `prettier4j-0.3.2.jar` (`javap -c`). Two properties of that
//! renderer decide the layout and differ from textbook Wadler/Leijen:
//!
//! * a group (`Alternatives`) fits if its *own* flattened content fits in the
//!   rest of the line; what follows the group is not considered;
//! * after a group is laid out the current column is **not** advanced by
//!   the group's width (`layoutEntry` returns the position it was given), so
//!   the next group's fit check starts from the column before the group.
//!
//! Widths are Java string lengths (UTF-16 code units). Margins, styles,
//! links, parameters and `wrapText` are not used by the formatter and are not
//! ported.

use std::collections::VecDeque;
use std::rc::Rc;

/// A document (`com.opencastsoftware.prettier4j.Doc`). Cloning is cheap.
#[derive(Clone)]
pub struct Doc(Rc<Node>);

pub enum Node {
    Empty,
    Text(Rc<str>),
    Append(Doc, Doc),
    Indent(i32, Doc),
    Align(Doc),
    Alternatives(Doc, Doc),
    /// `Doc.line()`: a line break that stays one when flattened.
    Line,
    /// `Doc.lineOrSpace()`.
    LineOrSpace,
    /// `Doc.lineOrEmpty()`.
    LineOrEmpty,
}

thread_local! {
    static EMPTY: Doc = Doc(Rc::new(Node::Empty));
    static LINE: Doc = Doc(Rc::new(Node::Line));
    static LINE_OR_SPACE: Doc = Doc(Rc::new(Node::LineOrSpace));
    static LINE_OR_EMPTY: Doc = Doc(Rc::new(Node::LineOrEmpty));
}

/// Java `String.length()`.
pub fn jlen(s: &str) -> i32 {
    s.chars().map(|c| c.len_utf16() as i32).sum()
}

impl Doc {
    /// `Doc.empty()` (a singleton).
    pub fn empty() -> Doc {
        EMPTY.with(|d| d.clone())
    }
    /// `Doc.line()`.
    pub fn line() -> Doc {
        LINE.with(|d| d.clone())
    }
    /// `Doc.lineOrSpace()`.
    pub fn line_or_space() -> Doc {
        LINE_OR_SPACE.with(|d| d.clone())
    }
    /// `Doc.lineOrEmpty()`.
    pub fn line_or_empty() -> Doc {
        LINE_OR_EMPTY.with(|d| d.clone())
    }
    /// `Doc.text(s)`: the empty string is `Doc.empty()`.
    pub fn text(s: &str) -> Doc {
        if s.is_empty() {
            return Doc::empty();
        }
        Doc(Rc::new(Node::Text(Rc::from(s))))
    }

    pub fn node(&self) -> &Node {
        &self.0
    }

    pub fn is_empty(&self) -> bool {
        matches!(*self.0, Node::Empty)
    }

    /// Java reference equality (`==`).
    pub fn same(&self, o: &Doc) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }

    /// `append`, with the overrides of `Text` and `Empty`.
    pub fn append(&self, o: &Doc) -> Doc {
        match &*self.0 {
            Node::Empty => o.clone(),
            Node::Text(a) => match &*o.0 {
                Node::Text(b) => {
                    let mut s = String::with_capacity(a.len() + b.len());
                    s.push_str(a);
                    s.push_str(b);
                    Doc::text(&s)
                }
                Node::Empty => self.clone(),
                _ => Doc(Rc::new(Node::Append(self.clone(), o.clone()))),
            },
            _ => {
                if o.is_empty() {
                    self.clone()
                } else {
                    Doc(Rc::new(Node::Append(self.clone(), o.clone())))
                }
            }
        }
    }
    pub fn append_space(&self, o: &Doc) -> Doc {
        self.append(&Doc::text(" ")).append(o)
    }
    pub fn append_line(&self, o: &Doc) -> Doc {
        self.append(&Doc::line()).append(o)
    }
    pub fn append_line_or_space(&self, o: &Doc) -> Doc {
        self.append(&Doc::line_or_space()).append(o)
    }
    pub fn append_line_or_empty(&self, o: &Doc) -> Doc {
        self.append(&Doc::line_or_empty()).append(o)
    }
    /// `indent(n)`: `Doc.indent(0, d)` is `d`.
    pub fn indent(&self, n: i32) -> Doc {
        if n == 0 {
            return self.clone();
        }
        Doc(Rc::new(Node::Indent(n, self.clone())))
    }
    pub fn align(&self) -> Doc {
        Doc(Rc::new(Node::Align(self.clone())))
    }
    /// `Doc.group(d)` = `alternatives(d.flatten(), d)`.
    pub fn group(d: &Doc) -> Doc {
        Doc(Rc::new(Node::Alternatives(d.flatten(), d.clone())))
    }
    /// `Doc.intersperse(sep, docs)`: `reduce((l, r) -> l.append(sep).append(r))`.
    pub fn intersperse(sep: &Doc, docs: &[Doc]) -> Doc {
        let mut it = docs.iter();
        let mut acc = match it.next() {
            Some(d) => d.clone(),
            None => return Doc::empty(),
        };
        for d in it {
            acc = acc.append(sep).append(d);
        }
        acc
    }

    /// `flatten()`.
    pub fn flatten(&self) -> Doc {
        match &*self.0 {
            Node::Empty | Node::Text(_) | Node::Line => self.clone(),
            Node::Append(l, r) => l.flatten().append(&r.flatten()),
            Node::Indent(n, d) => d.flatten().indent(*n),
            Node::Align(d) => Doc(Rc::new(Node::Align(d.flatten()))),
            Node::Alternatives(l, _) => l.flatten(),
            Node::LineOrSpace => Doc::text(" "),
            Node::LineOrEmpty => Doc::empty(),
        }
    }

    /// Java `toString()` of the document classes.
    pub fn java_to_string(&self) -> String {
        let mut s = String::new();
        self.to_string_into(&mut s);
        s
    }

    fn to_string_into(&self, s: &mut String) {
        match &*self.0 {
            Node::Empty => s.push_str("Empty []"),
            Node::Text(t) => {
                s.push_str("Text [text=");
                s.push_str(t);
                s.push(']');
            }
            Node::Append(l, r) => {
                s.push_str("Append [left=");
                l.to_string_into(s);
                s.push_str(", right=");
                r.to_string_into(s);
                s.push(']');
            }
            Node::Indent(n, d) => {
                s.push_str(&format!("Indent [indent={}, doc=", n));
                d.to_string_into(s);
                s.push(']');
            }
            Node::Align(d) => {
                s.push_str("Align[doc=");
                d.to_string_into(s);
                s.push(']');
            }
            Node::Alternatives(l, r) => {
                s.push_str("Alternatives [left=");
                l.to_string_into(s);
                s.push_str(", right=");
                r.to_string_into(s);
                s.push(']');
            }
            Node::Line => s.push_str("Line []"),
            Node::LineOrSpace => s.push_str("LineOrSpace []"),
            Node::LineOrEmpty => s.push_str("LineOrEmpty []"),
        }
    }

    /// `render(width)`.
    pub fn render(&self, width: i32) -> String {
        let mut out = String::new();
        let mut deque: VecDeque<(i32, Doc)> = VecDeque::new();
        let mut q: Vec<Out> = Vec::new();
        deque.push_back((0, self.clone()));
        let mut pos = 0;
        while let Some(e) = deque.pop_front() {
            pos = layout_entry(width, &mut deque, &mut q, e, pos);
            for o in q.drain(..) {
                match o {
                    Out::Text(t) => out.push_str(&t),
                    Out::Line => out.push('\n'),
                }
            }
        }
        out
    }

    /// `render()` with `RenderOptions.defaults()` (width 80).
    pub fn render_default(&self) -> String {
        self.render(80)
    }
}

/// Java `equals` of the document classes (`Empty` and the line singletons
/// compare by identity, which for singletons is the variant).
impl PartialEq for Doc {
    fn eq(&self, o: &Doc) -> bool {
        if Rc::ptr_eq(&self.0, &o.0) {
            return true;
        }
        match (&*self.0, &*o.0) {
            (Node::Empty, Node::Empty) => true,
            (Node::Text(a), Node::Text(b)) => a == b,
            (Node::Append(a, b), Node::Append(c, d)) => a == c && b == d,
            (Node::Indent(n, a), Node::Indent(m, b)) => n == m && a == b,
            (Node::Align(a), Node::Align(b)) => a == b,
            (Node::Alternatives(a, b), Node::Alternatives(c, d)) => a == c && b == d,
            (Node::Line, Node::Line) => true,
            (Node::LineOrSpace, Node::LineOrSpace) => true,
            (Node::LineOrEmpty, Node::LineOrEmpty) => true,
            _ => false,
        }
    }
}

impl std::fmt::Debug for Doc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.java_to_string())
    }
}

enum Out {
    Text(Rc<str>),
    Line,
}

/// `Doc.layoutEntry`: process one entry (indent, doc); returns the new
/// position. Margins are always empty here.
fn layout_entry(
    width: i32,
    deque: &mut VecDeque<(i32, Doc)>,
    out: &mut Vec<Out>,
    (indent, doc): (i32, Doc),
    mut pos: i32,
) -> i32 {
    match &*doc.0 {
        Node::Append(l, r) => {
            deque.push_front((indent, r.clone()));
            deque.push_front((indent, l.clone()));
        }
        Node::Indent(n, d) => deque.push_front((indent + n, d.clone())),
        Node::Align(d) => deque.push_front((pos, d.clone())),
        Node::Alternatives(l, r) => {
            // The position is not advanced past the group (prettier4j 0.3.2).
            out.extend(choose_layout(l, r, width, indent, pos));
        }
        Node::Text(t) => {
            pos += jlen(t);
            out.push(Out::Text(t.clone()));
        }
        Node::Line | Node::LineOrSpace | Node::LineOrEmpty => {
            pos = 0;
            if indent > 0 {
                deque.push_front((indent, Doc::text(&" ".repeat(indent as usize))));
            }
            out.push(Out::Line);
        }
        Node::Empty => {}
    }
    pos
}

/// `Doc.chooseLayout`: lay out the flattened `left` alone; as soon as the
/// position exceeds the width, lay out `right` instead.
fn choose_layout(left: &Doc, right: &Doc, width: i32, indent: i32, pos: i32) -> Vec<Out> {
    let mut deque: VecDeque<(i32, Doc)> = VecDeque::new();
    let mut out = Vec::new();
    deque.push_back((indent, left.clone()));
    let mut p = pos;
    while let Some(e) = deque.pop_front() {
        p = layout_entry(width, &mut deque, &mut out, e, p);
        if width - p < 0 {
            return layout(right, width, indent, pos);
        }
    }
    out
}

/// `Doc.layout`.
fn layout(doc: &Doc, width: i32, indent: i32, pos: i32) -> Vec<Out> {
    let mut deque: VecDeque<(i32, Doc)> = VecDeque::new();
    let mut out = Vec::new();
    deque.push_back((indent, doc.clone()));
    let mut p = pos;
    while let Some(e) = deque.pop_front() {
        p = layout_entry(width, &mut deque, &mut out, e, p);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn group_fits_or_breaks() {
        let d = Doc::group(&Doc::text("aaa").append_line_or_space(&Doc::text("bbb")));
        assert_eq!(d.render(80), "aaa bbb");
        assert_eq!(d.render(5), "aaa\nbbb");
    }

    #[test]
    fn group_does_not_advance_position() {
        // The second group's fit check starts at column 0, not 7.
        let g = |s: &str| Doc::group(&Doc::text(s).append_line_or_space(&Doc::text(s)));
        let d = g("aaa").append(&g("bbb"));
        assert_eq!(d.render(8), "aaa aaabbb bbb");
    }

    #[test]
    fn text_merging_and_to_string() {
        let d = Doc::text("a").append(&Doc::text("b"));
        assert_eq!(d.java_to_string(), "Text [text=ab]");
        assert_eq!(Doc::text("OTHER").java_to_string().len(), 17);
        assert!(Doc::text("").is_empty());
    }
}

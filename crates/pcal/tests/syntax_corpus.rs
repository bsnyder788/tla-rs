//! Port of `test/pcal/parser/PlusCalSyntaxCorpusTests.java` with its
//! `PlusCalParserOutputTranslator`: every corpus test (`tests/corpus/*.txt`,
//! copied from `test/pcal/parser/corpus`) is parsed with the PlusCal parser,
//! the AST is translated to the corpus' tree-sitter-style syntax tree and
//! compared with the expected tree (`SyntaxCorpusRunner.run` with
//! `runAllTests` / `expectNoFailures`, `AstNode.testEquality`).

use pcal::ast::{Kind, Node};
use pcal::charreader::PcalCharReader;
use pcal::params::{self, g};
use pcal::parse::Parser;
use std::path::{Path, PathBuf};

// ------------------------------------------------------------- the corpus

/// `SyntaxCorpusFileParser.CorpusTest`
struct CorpusTest {
    file: PathBuf,
    name: String,
    attrs: Vec<String>,
    input: String,
    expected: String,
}

fn is_rule(l: &str, c: char) -> bool {
    let t = l.trim_end_matches('\r');
    t.ends_with("|||") && t.len() - 3 >= 3 && t[..t.len() - 3].chars().all(|x| x == c)
}

/// `SyntaxCorpusFileParser.getAllTestsUnder`
fn corpus_tests(dir: &Path) -> Vec<CorpusTest> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "txt"))
        .collect();
    files.sort();
    let mut out = vec![];
    for path in files {
        let text = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = text.split('\n').collect();
        let mut i = 0;
        while i < lines.len() {
            if !is_rule(lines[i], '=') {
                i += 1;
                continue;
            }
            i += 1;
            let mut header = vec![];
            while i < lines.len() && !is_rule(lines[i], '=') {
                header.push(lines[i].trim_end_matches('\r'));
                i += 1;
            }
            i += 1;
            let mut input = vec![];
            while i < lines.len() && !is_rule(lines[i], '-') {
                input.push(lines[i].trim_end_matches('\r'));
                i += 1;
            }
            i += 1;
            let mut expected = vec![];
            while i < lines.len() && !is_rule(lines[i], '=') {
                expected.push(lines[i].trim_end_matches('\r'));
                i += 1;
            }
            out.push(CorpusTest {
                file: path.clone(),
                name: header
                    .iter()
                    .filter(|l| !l.starts_with(':'))
                    .cloned()
                    .collect::<Vec<_>>()
                    .join("\n")
                    .trim()
                    .to_string(),
                attrs: header
                    .iter()
                    .filter(|l| l.starts_with(':'))
                    .map(|l| l[1..].trim().to_lowercase())
                    .collect(),
                input: input.join("\n"),
                expected: expected.join("\n"),
            });
        }
    }
    out
}

// ---------------------------------------------------------------- AstNode

/// `util.AstNode`: a node kind, its children and the field names of
/// children.
#[derive(Debug)]
struct AstNode {
    kind: String,
    children: Vec<(Option<String>, AstNode)>,
}

impl AstNode {
    fn new(kind: &str) -> AstNode {
        AstNode {
            kind: kind.to_string(),
            children: vec![],
        }
    }
    fn add_child(&mut self, c: AstNode) {
        self.children.push((None, c));
    }
    fn add_field(&mut self, name: &str, c: AstNode) {
        self.children.push((Some(name.to_string()), c));
    }

    /// `AstNode.parse`: the s-expression form of the corpus.
    fn parse(s: &str) -> AstNode {
        let toks: Vec<String> = s
            .replace('(', " ( ")
            .replace(')', " ) ")
            .split_whitespace()
            .map(str::to_string)
            .collect();
        let mut i = 0;
        let n = Self::parse_node(&toks, &mut i);
        assert_eq!(toks.len(), i, "trailing input in {}", s);
        n
    }

    fn parse_node(toks: &[String], i: &mut usize) -> AstNode {
        assert_eq!("(", toks[*i]);
        *i += 1;
        let mut n = AstNode::new(&toks[*i]);
        *i += 1;
        while toks[*i] != ")" {
            if toks[*i].ends_with(':') {
                let field = toks[*i].trim_end_matches(':').to_string();
                *i += 1;
                let c = Self::parse_node(toks, i);
                n.add_field(&field, c);
            } else {
                let c = Self::parse_node(toks, i);
                n.add_child(c);
            }
        }
        *i += 1;
        n
    }

    /// `AstNode.testEquality`: kinds, numbers of children and the field
    /// names the expected tree (`self`) gives must agree.
    fn test_equality(&self, other: &AstNode) {
        assert_eq!(self.kind, other.kind);
        assert_eq!(self.children.len(), other.children.len(), "{}", self.kind);
        for ((f1, c1), (f2, c2)) in self.children.iter().zip(&other.children) {
            if f1.is_some() {
                assert_eq!(f1, f2, "{}", self.kind);
            }
            c1.test_equality(c2);
        }
    }
}

impl std::fmt::Display for AstNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "({}", self.kind)?;
        for (field, c) in &self.children {
            match field {
                Some(n) => write!(f, " {}: {}", n, c)?,
                None => write!(f, " {}", c)?,
            }
        }
        write!(f, ")")
    }
}

// ------------------------------------------ PlusCalParserOutputTranslator

/// `PcalStart.find`: the line of the PlusCal block and the column right
/// after `--fair` / `--algorithm`, and whether it is fair.
fn find_start(input: &[String]) -> (usize, usize, bool) {
    for (i, line) in input.iter().enumerate() {
        if let Some(k) = line.find(params::BEGIN_FAIR_ALG) {
            return (
                i,
                line[..k].chars().count() + params::BEGIN_FAIR_ALG.len(),
                true,
            );
        }
        if let Some(k) = line.find(params::BEGIN_ALG) {
            return (
                i,
                line[..k].chars().count() + params::BEGIN_ALG.len(),
                false,
            );
        }
    }
    panic!("Unable to locate start of PlusCal block");
}

/// `PlusCalParserOutputTranslator.parse`: the PlusCal AST of `input`
/// (`None`: `ParseAlgorithmException`).
fn parse(input: &str) -> Option<Node> {
    let lines: Vec<String> = regex_split_lines(input);
    let (line, column, is_fair) = find_start(&lines);
    // Some static PlusCal parser initialization (TLAtoPCalMapping).
    g(|g| {
        g.alg_line = line as i32;
        g.alg_column = column as i32;
    });
    let end_line = lines.len() as i32;
    let end_column = lines.last().map_or(0, |l| l.chars().count()) as i32;
    let reader = PcalCharReader::new(&lines, line as i32, column as i32, end_line, end_column);
    Parser::new(reader).get_algorithm(is_fair).ok()
}

/// `input.split("\r?\n")`
fn regex_split_lines(s: &str) -> Vec<String> {
    let mut v: Vec<String> = s
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
        .collect();
    // Java's String.split drops trailing empty strings.
    while v.len() > 1 && v.last().is_some_and(|l| l.is_empty()) {
        v.pop();
    }
    v
}

/// `translate(TLAToken)`: only `TRUE` is a known placeholder.
fn translate_token(t: &str) -> AstNode {
    match t {
        "TRUE" => AstNode::new("boolean"),
        _ => AstNode::new("identifier_ref"),
    }
}

/// `translate(TLAExpr)`: a single line with a single token.
fn translate_expr(e: &pcal::expr::Expr) -> AstNode {
    let e = e.borrow();
    assert_eq!(1, e.tokens.len()); // Lines of tokens
    assert_eq!(1, e.tokens[0].len()); // Tokens on a given line
    let s = e.tokens[0][0].borrow().string.clone();
    translate_token(&s)
}

/// `translate(AST)`
fn translate(node: &Node) -> Result<AstNode, String> {
    let n = node.borrow();
    match &n.kind {
        Kind::Uniprocess(u) => {
            let mut source_file = AstNode::new("source_file");
            let mut pcal_algorithm = AstNode::new("pcal_algorithm");
            let mut algorithm_start = AstNode::new("pcal_algorithm_start");
            if g(|g| g.fair_algorithm) {
                algorithm_start.add_child(AstNode::new("fair"));
            }
            pcal_algorithm.add_child(algorithm_start);
            assert!(!u.name.trim().is_empty());
            pcal_algorithm.add_field("name", AstNode::new("identifier"));
            assert_ne!(0, u.body.borrow().len());
            let mut algorithm_body = AstNode::new("pcal_algorithm_body");
            for child in u.body.borrow().iter() {
                algorithm_body.add_child(translate(child)?);
            }
            pcal_algorithm.add_child(algorithm_body);
            source_file.add_child(pcal_algorithm);
            Ok(source_file)
        }
        Kind::LabeledStmt(l) => {
            assert_eq!(1, l.stmts.borrow().len());
            let s = l.stmts.borrow()[0].clone();
            translate(&s)
        }
        Kind::Skip => Ok(AstNode::new("pcal_skip")),
        Kind::Assert(a) => {
            let mut assert_node = AstNode::new("pcal_assert");
            assert_node.add_child(translate_expr(&a.exp));
            Ok(assert_node)
        }
        _ => Err("Unhandled AST class".to_string()),
    }
}

/// The `IParserTestTarget` of the test: `None` if the input is rejected.
fn parse_and_translate(input: &str) -> Result<Option<AstNode>, String> {
    match parse(input) {
        None => Ok(None),
        Some(ast) => translate(&ast).map(Some),
    }
}

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus")
}

/// `SyntaxCorpusRunner.run(test, parser, runAllTests, expectNoFailures)`
/// for every corpus test.
/// Java: `pcal.parser.PlusCalSyntaxCorpusTests#testAll`
#[test]
fn test_all() {
    let tests = corpus_tests(&corpus_dir());
    assert!(!tests.is_empty());
    for t in &tests {
        if t.attrs.iter().any(|a| a == "skip") {
            continue;
        }
        let is_error_test = t.attrs.iter().any(|a| a == "error");
        let summary = format!(
            "{}/{}\nExpecting: {}\n{}",
            t.file.display(),
            t.name,
            if is_error_test { "Error" } else { "Success" },
            t.input
        );
        let actual = parse_and_translate(&t.input).unwrap_or_else(|e| panic!("{}: {}", summary, e));
        if is_error_test {
            assert!(actual.is_none(), "{}", summary);
        } else {
            let actual = actual.unwrap_or_else(|| panic!("{}", summary));
            let expected = AstNode::parse(&t.expected);
            println!("Expect: {}", expected);
            println!("Actual: {}", actual);
            expected.test_equality(&actual);
        }
    }
}

/// After parsing all corpus tests, every PlusCal node kind should have been
/// used. Ignored in Java until a full PlusCal syntax corpus exists.
/// Java: `pcal.parser.PlusCalSyntaxCorpusTests#testAllPlusCalNodesUsed`
#[test]
#[ignore = "@Ignore in Java: fails until a full PlusCal syntax test corpus exists"]
fn test_all_plus_cal_nodes_used() {
    unimplemented!("AstNode.Kind.getUnusedPlusCalNodeKinds() has no counterpart yet");
}

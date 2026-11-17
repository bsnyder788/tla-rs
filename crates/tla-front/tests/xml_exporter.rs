//! Tests of the SANY XML exporter (`tla_front::xml`, `tlc XMLExporter`):
//! hand ports of `test/tla2sany/xml/TestXMLExporterModule.java`,
//! `TestXMLExporterErrors.java`, `TestXMLExporterHelpText.java`,
//! `TestXMLExporterStringEscapes.java` and `TestDecimalXMLExport.java`, and a
//! data-driven test comparing the output for the specs listed in
//! `tests/xml/manifest.txt` with Java's (`tests/xml/expected`).

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use tla_front::xml::{self, Elem, ExitCode, XNode};

fn test_model() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tlc/tests/test-model")
}

fn base_path(rel: &str) -> String {
    test_model().join(rel).display().to_string()
}

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

/// `XMLExporter.run` with captured standard output and error.
fn run(a: &[&str]) -> (i32, String, String) {
    let mut out = vec![];
    let mut err = vec![];
    let code = xml::run(&args(a), &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

/// `XMLExporter.moduleToXML`.
fn module_to_xml(a: &[&str]) -> Result<(), xml::XmlExportingException> {
    xml::module_to_xml(&args(a), &mut Vec::<u8>::new(), &mut Vec::<u8>::new())
}

/// Parse the XML output and validate it against `sany.xsd`.
fn parse_and_validate(s: &str) -> Elem {
    let doc = xml::parse_xml(s).expect("well-formed XML");
    tla_front::xsd::validate(&doc).expect("valid against sany.xsd");
    doc
}

fn uniquename(e: &Elem) -> Option<String> {
    e.elements()
        .find(|c| c.name == "uniquename")
        .map(|c| c.text_content().trim().to_string())
}

/// The first `uniquename` descendant (Java's
/// `getElementsByTagName("uniquename").item(0)`).
fn first_uniquename(e: &Elem) -> Option<String> {
    e.descendants("uniquename")
        .first()
        .map(|c| c.text_content().trim().to_string())
}

/// The elements with a `pre-comments` child and that child's text.
fn pre_comments(doc: &Elem) -> Vec<(&Elem, String)> {
    let mut out = vec![];
    fn walk<'a>(e: &'a Elem, out: &mut Vec<(&'a Elem, String)>) {
        for c in e.elements() {
            if c.name == "pre-comments" {
                out.push((e, c.text_content()));
            }
            walk(c, out);
        }
    }
    walk(doc, &mut out);
    out
}

// ------------------------------------------------------ TestXMLExporterModule

#[test]
fn test_export_die_hard_module() {
    let (code, out, err) = run(&[&base_path("DieHard.tla")]);
    assert_eq!(code, 0, "XMLExporter should exit with code 0");
    assert!(
        err.trim().is_empty(),
        "No errors should be written to stderr"
    );
    assert!(!out.trim().is_empty(), "XML output should not be empty");
    let root = parse_and_validate(&out);
    assert_eq!(root.name, "modules");
    let rm = root.descendants("RootModule");
    assert_eq!(rm.len(), 1, "Should have exactly one RootModule element");
    assert_eq!(rm[0].text_content().trim(), "DieHard");
    assert_eq!(root.descendants("context").len(), 1);
    let modules = root.descendants("ModuleNode");
    assert!(!modules.is_empty());
    assert!(
        modules
            .iter()
            .any(|m| first_uniquename(m).as_deref() == Some("DieHard")),
        "DieHard module should be found in XML"
    );
    for n in ["Min", "Init", "Next", "Spec", "Inv", "FixWater"] {
        assert!(out.contains(&format!(">{}<", n)), "operator {}", n);
    }
    for n in [
        "NONDET",
        "FILL_BIG",
        "EMPTY_BIG",
        "FILL_SMALL",
        "EMPTY_SMALL",
        "BIG_TO_SMALL",
        "SMALL_TO_BIG",
    ] {
        assert!(out.contains(&format!(">{}<", n)), "constant {}", n);
    }
    for n in ["bigBucket", "smallBucket", "action", "water_to_pour"] {
        assert!(out.contains(&format!(">{}<", n)), "variable {}", n);
    }
    let expected: HashSet<&str> = [
        "DieHard",
        "Naturals",
        "Integers",
        "Sequences",
        "FiniteSets",
        "TLC",
    ]
    .into_iter()
    .collect();
    for m in modules {
        let n = first_uniquename(m).unwrap();
        assert!(expected.contains(n.as_str()), "Unexpected module: {}", n);
    }
}

#[test]
fn test_export_case_other_module() {
    let (code, out, _) = run(&[&base_path("CaseOtherXml.tla")]);
    assert_eq!(code, 0);
    assert!(!out.trim().is_empty());
    let doc = parse_and_validate(&out);
    let found = doc.descendants("StringNode").iter().any(|s| {
        s.descendants("StringValue")
            .first()
            .is_some_and(|v| v.text_content().trim() == "$Other")
    });
    assert!(found, "XML should contain StringNode/StringValue '$Other'");
}

#[test]
fn test_export_with_offline_mode() {
    let (code, out, _) = run(&["-o", &base_path("DieHard.tla")]);
    assert_eq!(code, 0);
    assert!(!out.is_empty());
    parse_and_validate(&out);
}

#[test]
fn test_export_with_terse_mode() {
    let (code, out, _) = run(&["-t", &base_path("DieHard.tla")]);
    assert_eq!(code, 0);
    assert!(!out.is_empty());
    parse_and_validate(&out);
}

#[test]
fn test_export_with_restricted_mode() {
    let (code, out, _) = run(&["-r", &base_path("DieHard.tla")]);
    assert_eq!(code, 0);
    assert!(!out.is_empty());
    let doc = parse_and_validate(&out);
    assert_eq!(doc.descendants("RootModule").len(), 1);
}

const RELATION_COMMENTS: [(&str, &str); 8] = [
    ("IsReflexive", "Is the relation R reflexive over S?"),
    ("IsIrreflexive", "Is the relation R irreflexive over set S?"),
    ("IsSymmetric", "Is the relation R symmetric over set S?"),
    ("IsAsymmetric", "Is the relation R asymmetric over set S?"),
    ("IsTransitive", "Is the relation R transitive over set S?"),
    (
        "TransitiveClosure",
        "Compute the transitive closure of relation R over set S",
    ),
    (
        "ReflexiveTransitiveClosure",
        "Compute the reflexive transitive closure of relation R over set S",
    ),
    ("IsConnected", "Is the relation R connected over set S"),
];

fn check_relation_comments(flag: Option<&str>) {
    let path = base_path("Echo/Relation.tla");
    let mut a = vec![];
    if let Some(f) = flag {
        a.push(f);
    }
    a.push(&path);
    let (code, out, err) = run(&a);
    assert_eq!(code, 0);
    assert!(err.trim().is_empty());
    assert!(!out.trim().is_empty());
    let doc = parse_and_validate(&out);
    let pcs = pre_comments(&doc);
    assert!(
        !pcs.is_empty(),
        "Relation module should have operators with pre-comments"
    );
    let mut expected: HashMap<&str, &str> = RELATION_COMMENTS.into_iter().collect();
    for (parent, text) in pcs {
        assert!(!text.trim().is_empty(), "Pre-comment should not be empty");
        let Some(op) = first_uniquename(parent) else {
            continue;
        };
        if let Some(e) = expected.get(op.as_str()) {
            if text.contains(e) {
                expected.remove(op.as_str());
            }
        }
    }
    assert!(
        expected.is_empty(),
        "Missing expected operator comments: {:?}",
        expected.keys()
    );
}

#[test]
fn test_relation_pre_comments() {
    check_relation_comments(None);
}

#[test]
fn test_uncomment_flag_with_relations() {
    check_relation_comments(Some("-u"));
}

#[test]
fn test_tla_comment_styles_pre_comments() {
    let (code, out, err) = run(&[&base_path("TLACommentStyles.tla")]);
    assert_eq!(code, 0);
    assert!(err.trim().is_empty());
    let doc = parse_and_validate(&out);
    let pcs = pre_comments(&doc);
    assert_eq!(
        pcs.len(),
        4,
        "TLACommentStyles module should have operators with pre-comments"
    );
    let mut expected: HashMap<&str, String> = [
        (
            "CommentStyle1",
            "(*************************************************************************)\n\
             (* Calculate the sum of projections of the elements in a set.            *)\n\
             (*                                                                       *)\n\
             (* Example:                                                              *)\n\
             (*         MapThenSumSet(                                                *)\n\
             (*             LAMBDA e : e.n,                                           *)\n\
             (*             {[n |-> 0], [n |-> 1], [n |-> 2]}                         *)\n\
             (*         ) = 3                                                         *)\n\
             (*************************************************************************)",
        ),
        (
            "CommentStyle2",
            "(*************************************************************************)\n\
             (* COMMENT STYLE 2: Indented Boxed Comment                              *)\n\
             (* Used for nested or secondary explanations.                           *)\n\
             (* Note the indentation at the start.                                   *)\n\
             (*************************************************************************)",
        ),
        (
            "CommentStyle3",
            "(* COMMENT STYLE 3: Simple Multi-line Comment Without Box\n   This style doesn't use asterisks on every line.\n   It's more free-form and less structured.\n   Often used for algorithm descriptions or citations.\n *)",
        ),
        (
            "CommentStyle4",
            "\\* Declaring instances local causes definition overrides to be hidden. In the\n\
             \\* case of Toolbox, this causes the definition override of `_TETrace` to be\n\
             \\* invisible.  In turn, TLC will then try to evaluate the TLA+ definition of\n\
             \\*\n\
             \\* `_TETrace` as defined in Tooblox.tla:\n\
             \\*   Attempted to enumerate S \\ T when S:\n\
             \\*   Nat\n\
             \\*   is not enumerable.\n\
             \\*\n\
             \\* See: https://github.com/tlaplus/CommunityModules/issues/37",
        ),
    ]
    .into_iter()
    .map(|(k, v)| (k, v.to_string()))
    .collect();
    for (parent, text) in pcs {
        let Some(op) = first_uniquename(parent) else {
            continue;
        };
        if expected.get(op.as_str()).is_some_and(|e| *e == text.trim()) {
            expected.remove(op.as_str());
        }
    }
    assert!(
        expected.is_empty(),
        "Missing expected comment styles: {:?}",
        expected.keys()
    );
}

#[test]
fn test_uncomment_flag_with_tla_comment_styles() {
    let (code, out, err) = run(&["-u", &base_path("TLACommentStyles.tla")]);
    assert_eq!(code, 0);
    assert!(err.trim().is_empty());
    let doc = parse_and_validate(&out);
    let pcs = pre_comments(&doc);
    assert_eq!(pcs.len(), 4);
    let mut expected: HashMap<&str, &str> = [
        (
            "CommentStyle1",
            "Calculate the sum of projections of the elements in a set.\n\nExample:\n        MapThenSumSet(\n            LAMBDA e : e.n,\n            {[n |-> 0], [n |-> 1], [n |-> 2]}\n        ) = 3",
        ),
        (
            "CommentStyle2",
            "COMMENT STYLE 2: Indented Boxed Comment\nUsed for nested or secondary explanations.\nNote the indentation at the start.",
        ),
        (
            "CommentStyle4",
            "Declaring instances local causes definition overrides to be hidden. In the\ncase of Toolbox, this causes the definition override of `_TETrace` to be\ninvisible.  In turn, TLC will then try to evaluate the TLA+ definition of\n\n`_TETrace` as defined in Tooblox.tla:\n  Attempted to enumerate S \\ T when S:\n  Nat\n  is not enumerable.\n\nSee: https://github.com/tlaplus/CommunityModules/issues/37",
        ),
    ]
    .into_iter()
    .collect();
    for (parent, text) in pcs {
        let Some(op) = first_uniquename(parent) else {
            continue;
        };
        if let Some(e) = expected.get(op.as_str()) {
            assert!(text.contains(e), "Comment for {} should be uncommented", op);
            expected.remove(op.as_str());
        }
    }
    assert!(
        expected.is_empty(),
        "Missing expected uncommented content for: {:?}",
        expected.keys()
    );
}

/// `export`: run the exporter with `-I <test-model>` and validate.
fn export(module: &str) -> Elem {
    let base = test_model().display().to_string();
    let (code, out, err) = run(&["-I", &base, &base_path(&format!("{}.tla", module))]);
    assert_eq!(code, 0, "XMLExporter should exit with code 0: {}", err);
    assert!(
        err.trim().is_empty(),
        "No errors should be written to stderr"
    );
    parse_and_validate(&out)
}

/// Module name -> names of the modules nested in its body (in export order).
fn nested_modules(doc: &Elem) -> Vec<(String, Vec<String>)> {
    let mut uid_to_name = HashMap::new();
    let mut nested: Vec<(String, Vec<String>)> = vec![];
    for entry in doc.descendants("entry") {
        let Some(m) = entry.descendants("ModuleNode").first().copied() else {
            continue;
        };
        let name = first_uniquename(m).unwrap();
        let uid = entry.descendants("UID")[0]
            .text_content()
            .trim()
            .to_string();
        uid_to_name.insert(uid, name.clone());
        let children = m
            .descendants("ModuleNodeRef")
            .iter()
            .map(|r| r.descendants("UID")[0].text_content().trim().to_string())
            .collect();
        nested.push((name, children));
    }
    nested
        .into_iter()
        .map(|(n, uids)| {
            let names = uids
                .iter()
                .map(|u| {
                    uid_to_name
                        .get(u)
                        .cloned()
                        .unwrap_or_else(|| format!("<unresolvable UID {}>", u))
                })
                .collect();
            (n, names)
        })
        .collect()
}

fn nested_of<'a>(n: &'a [(String, Vec<String>)], m: &str) -> Option<&'a Vec<String>> {
    n.iter().find(|(k, _)| k == m).map(|(_, v)| v)
}

fn top_level_modules(doc: &Elem) -> Vec<String> {
    let mut uid_to_name = HashMap::new();
    for entry in doc.descendants("entry") {
        if let Some(m) = entry.descendants("ModuleNode").first() {
            uid_to_name.insert(
                entry.descendants("UID")[0]
                    .text_content()
                    .trim()
                    .to_string(),
                first_uniquename(m).unwrap(),
            );
        }
    }
    doc.elements()
        .filter(|e| e.name == "ModuleNodeRef")
        .map(|r| uid_to_name[r.descendants("UID")[0].text_content().trim()].clone())
        .collect()
}

fn assert_each_module_reachable_once(doc: &Elem) {
    let mut reachable = top_level_modules(doc);
    let nested = nested_modules(doc);
    for (_, v) in &nested {
        reachable.extend(v.iter().cloned());
    }
    let set: HashSet<&String> = reachable.iter().collect();
    assert_eq!(set.len(), reachable.len(), "No module is reachable twice");
    let all: HashSet<&String> = nested.iter().map(|(k, _)| k).collect();
    assert_eq!(all, set, "Every exported module is reachable");
}

#[test]
fn test_nested_module_is_child_of_enclosing_module() {
    let doc = export("NestedModuleXml");
    let nested = nested_modules(&doc);
    assert_eq!(
        nested_of(&nested, "NestedModuleXml").unwrap(),
        &args(&["Instantiated", "Standalone"])
    );
    assert_eq!(
        nested_of(&nested, "Standalone").unwrap(),
        &args(&["Innermost"])
    );
    assert_eq!(
        top_level_modules(&doc),
        args(&["Naturals", "NestedModuleXml"])
    );
    assert_each_module_reachable_once(&doc);
}

#[test]
fn test_nested_module_is_not_inherited_through_extends() {
    let doc = export("NestedModuleXmlExtender");
    let nested = nested_modules(&doc);
    assert_eq!(
        nested_of(&nested, "NestedModuleXmlBase").unwrap(),
        &args(&["Sub"])
    );
    assert_eq!(
        nested_of(&nested, "NestedModuleXmlExtender").unwrap(),
        &args(&["Borrower"])
    );
    assert!(nested_of(&nested, "Borrower").unwrap().is_empty());
    assert_each_module_reachable_once(&doc);
}

/// The references in the opDefs of the LET-IN that is the body of `op`.
fn let_in_op_defs<'a>(doc: &'a Elem, op: &str) -> Vec<&'a Elem> {
    let def = doc
        .descendants("UserDefinedOpKind")
        .into_iter()
        .find(|d| uniquename(d).as_deref() == Some(op))
        .unwrap_or_else(|| panic!("Operator {} should be exported", op));
    let lets = def.descendants("LetInNode");
    assert_eq!(
        lets.len(),
        1,
        "Operator {} should be defined by a single LET-IN",
        op
    );
    let ds: Vec<&Elem> = lets[0].elements().filter(|e| e.name == "opDefs").collect();
    assert_eq!(ds.len(), 1);
    ds[0].elements().collect()
}

fn let_in_op_def_kinds(doc: &Elem, op: &str) -> Vec<String> {
    let_in_op_defs(doc, op)
        .iter()
        .map(|e| e.name.clone())
        .collect()
}

fn referent<'a>(doc: &'a Elem, r: &Elem) -> &'a Elem {
    let uid = r.child("UID").unwrap().text_content().trim().to_string();
    for entry in doc.descendants("entry") {
        let kids: Vec<&Elem> = entry.elements().collect();
        if kids[0].text_content().trim() == uid {
            return kids[1];
        }
    }
    panic!(
        "{} should resolve to a context table entry, but UID {} is unknown",
        r.name, uid
    );
}

fn let_in_op_def<'a>(doc: &'a Elem, op: &str, kind: &str) -> &'a Elem {
    let refs: Vec<&Elem> = let_in_op_defs(doc, op)
        .into_iter()
        .filter(|e| e.name == kind)
        .collect();
    assert_eq!(
        refs.len(),
        1,
        "The LET-IN of {} should export exactly one {}",
        op,
        kind
    );
    refs[0]
}

fn let_in_op_def_names(doc: &Elem, op: &str) -> Vec<String> {
    let_in_op_defs(doc, op)
        .iter()
        .map(|r| uniquename(referent(doc, r)).unwrap())
        .collect()
}

#[test]
fn test_let_instance_of_empty_module_exports_module_instance_ref() {
    let doc = export("Github1417");
    assert_eq!(
        let_in_op_def_kinds(&doc, "op"),
        args(&["ModuleInstanceKindRef"])
    );
    let inst = referent(&doc, let_in_op_defs(&doc, "op")[0]);
    assert_eq!(inst.name, "ModuleInstanceKind");
    assert_eq!(uniquename(inst).as_deref(), Some("M"));
}

#[test]
fn test_let_instance_with_nothing_to_inline_exports_module_instance_ref() {
    let doc = export("Github1417Variants");
    assert_eq!(
        let_in_op_def_kinds(&doc, "opLocal"),
        args(&["ModuleInstanceKindRef"])
    );
    assert_eq!(
        uniquename(referent(&doc, let_in_op_defs(&doc, "opLocal")[0])).as_deref(),
        Some("Local")
    );
    assert_eq!(
        let_in_op_def_kinds(&doc, "opParam"),
        args(&["ModuleInstanceKindRef"])
    );
    assert_eq!(
        uniquename(referent(&doc, let_in_op_defs(&doc, "opParam")[0])).as_deref(),
        Some("Param")
    );
}

#[test]
fn test_let_instance_inlines_definitions_of_instancee() {
    let doc = export("Github1417Inlined");
    let n = |op, kind| uniquename(referent(&doc, let_in_op_def(&doc, op, kind))).unwrap();
    assert_eq!(n("opOps", "UserDefinedOpKindRef"), "Ops!foo");
    assert_eq!(n("opThm", "TheoremDefRef"), "Thms!Thm");
    assert_eq!(n("opThm", "AssumeDefRef"), "Thms!Asm");
}

#[test]
fn test_let_exports_each_module_definition_independently() {
    let doc = export("Github1417Variants");
    assert_eq!(
        let_in_op_def_names(&doc, "opMixed"),
        args(&["Both!foo", "Both", "Nothing"])
    );
}

#[test]
fn test_let_always_exports_module_instance_ref() {
    let doc = export("Github1417Inlined");
    assert_eq!(
        let_in_op_def_names(&doc, "opOps"),
        args(&["Ops!foo", "Ops"])
    );
    let inlined = let_in_op_def_names(&doc, "opThm");
    let first: HashSet<&String> = inlined[..inlined.len() - 1].iter().collect();
    let want = args(&["Thms!Thm", "Thms!Asm"]);
    assert_eq!(first, want.iter().collect::<HashSet<_>>());
    assert_eq!(inlined.last().unwrap(), "Thms");
}

#[test]
fn test_top_level_instance_of_empty_module_exports_instance_node() {
    let doc = export("Github1417TopLevel");
    let insts = doc.descendants("InstanceNode");
    assert_eq!(insts.len(), 1, "The module-level instance is exported");
    assert_eq!(uniquename(insts[0]).as_deref(), Some("M"));
    let m: Vec<&Elem> = insts[0].elements().filter(|e| e.name == "module").collect();
    assert_eq!(m.len(), 1);
    assert_eq!(m[0].text_content().trim(), "Github1417Empty");
}

#[test]
fn test_let_instance_exports_instantiated_theorem_and_assumption() {
    let doc = export("LetInstanceThmXml");
    let lets = doc.descendants("LetInNode");
    assert_eq!(lets.len(), 1, "The LET should be exported");
    assert_eq!(lets[0].descendants("TheoremDefRef").len(), 1);
    assert_eq!(lets[0].descendants("AssumeDefRef").len(), 1);
}

fn user_defined_op<'a>(doc: &'a Elem, op: &str) -> &'a Elem {
    doc.descendants("UserDefinedOpKind")
        .into_iter()
        .find(|d| uniquename(d).as_deref() == Some(op))
        .unwrap_or_else(|| panic!("Operator {} should be exported", op))
}

fn recursive_section(e: &Elem) -> Option<String> {
    e.descendants("recursiveSection")
        .first()
        .map(|s| s.text_content().trim().to_string())
}

#[test]
fn test_recursive_section_groups_joint_declaration() {
    let doc = export("RecursiveSectionXml");
    let f = recursive_section(user_defined_op(&doc, "f"));
    let g = recursive_section(user_defined_op(&doc, "g"));
    let h = recursive_section(user_defined_op(&doc, "h"));
    assert!(f.is_some());
    assert_eq!(
        f, g,
        "f and g were declared by the same RECURSIVE statement"
    );
    assert!(h.is_some());
    assert_ne!(f, h, "h was declared by a separate RECURSIVE statement");
    assert_eq!(
        recursive_section(user_defined_op(&doc, "nonRecursive")),
        None
    );
}

#[test]
fn test_use_hide_defs_exports_module_reference() {
    let doc = export("UseHideModuleDefsXml");
    let uoh = doc.descendants("UseOrHideNode");
    assert_eq!(uoh.len(), 1, "The HIDE statement should be exported");
    let defs: Vec<&Elem> = uoh[0].elements().filter(|e| e.name == "defs").collect();
    assert_eq!(defs.len(), 1);
    let ds: Vec<&Elem> = defs[0].elements().collect();
    assert_eq!(
        ds.len(),
        2,
        "MODULE UseHideModuleDefsXmlSub and x should both be exported as defs"
    );
    assert_eq!(ds.iter().filter(|d| d.name == "ModuleNodeRef").count(), 1);
}

// ------------------------------------------------------ TestXMLExporterErrors

#[test]
fn test_help_returns_ok() {
    assert!(module_to_xml(&["-help"]).is_ok());
    let (code, _, _) = run(&["-help"]);
    assert_eq!(ExitCode::from_code(code), Some(ExitCode::Ok));
}

#[test]
fn test_no_args() {
    assert_eq!(
        module_to_xml(&[]).unwrap_err().code,
        ExitCode::ArgsParsingFailure
    );
    let (code, _, _) = run(&[]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::ArgsParsingFailure)
    );
}

#[test]
fn test_include_dir_without_spec() {
    assert_eq!(
        module_to_xml(&["-I", "SomeDir"]).unwrap_err().code,
        ExitCode::ArgsParsingFailure
    );
    let (code, _, _) = run(&["-I", "SomeDir"]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::ArgsParsingFailure)
    );
}

#[test]
fn test_cannot_find_spec() {
    assert_eq!(
        module_to_xml(&["ThisModuleDoesNotExist.tla"])
            .unwrap_err()
            .code,
        ExitCode::SpecParsingFailure
    );
    let (code, _, _) = run(&["ThisModuleDoesNotExist.tla"]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::SpecParsingFailure)
    );
}

#[test]
fn test_spec_parse_failure() {
    // SemanticErrorCorpusTests.getTestFiles().get(0)
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/semantic/error_corpus");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with("Test.tla"))
        .collect();
    files.sort();
    let path = files[0].display().to_string();
    assert_eq!(
        module_to_xml(&[&path]).unwrap_err().code,
        ExitCode::SpecParsingFailure
    );
    let (code, _, _) = run(&[&path]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::SpecParsingFailure)
    );
}

/// A module with the given body in a fresh temporary file named like it.
struct TempModule {
    dir: PathBuf,
    path: String,
}

impl TempModule {
    fn new(body: &str) -> TempModule {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let name = format!("SanyTest{}{}", std::process::id(), stamp % 1_000_000_000);
        let dir = std::env::temp_dir().join(format!("tla-xml-{}", name));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(format!("{}.tla", name));
        std::fs::write(
            &path,
            format!("---- MODULE {} ----\n{}\n====\n", name, body),
        )
        .unwrap();
        TempModule {
            dir,
            path: path.display().to_string(),
        }
    }
}

impl Drop for TempModule {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn assert_unrepresentable_character(body: &str) {
    let m = TempModule::new(body);
    let e = module_to_xml(&[&m.path]).unwrap_err();
    assert_eq!(e.code, ExitCode::XmlUnrepresentableCharacter);
    assert!(!e.code.is_bug());
    assert!(e.message.contains("U+0000"), "{}", e.message);
    let (code, _, _) = run(&[&m.path]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::XmlUnrepresentableCharacter)
    );
}

#[test]
fn test_null_character_in_string_literal() {
    assert_unrepresentable_character("op == \"a\u{0}b\"");
}

#[test]
fn test_null_character_in_comment() {
    assert_unrepresentable_character("\\* comment a\u{0}b\nop == 1");
}

// ---------------------------------------------------- TestXMLExporterHelpText

#[test]
fn test_print_help_text() {
    let (code, out, err) = run(&["-help"]);
    assert_eq!(code, ExitCode::Ok.code());
    assert!(!out.is_empty());
    assert!(out.contains(&xml::usage()));
    assert!(err.is_empty(), "{}", err);
}

#[test]
fn test_print_help_text_on_no_args() {
    let (code, out, err) = run(&[]);
    assert_eq!(code, ExitCode::ArgsParsingFailure.code());
    assert!(out.is_empty(), "{}", out);
    assert!(!err.is_empty());
    assert!(err.contains(&xml::usage()));
}

// ----------------------------------------------- TestXMLExporterStringEscapes

fn export_sole_string_value(module: &str) -> String {
    let (code, out, err) = run(&[&base_path(&format!("sany/{}.tla", module))]);
    assert_eq!(ExitCode::from_code(code), Some(ExitCode::Ok), "{}", err);
    let doc = xml::parse_xml(&out).unwrap();
    let values = doc.descendants("StringValue");
    assert_eq!(values.len(), 1);
    values[0].text_content()
}

#[test]
fn test_supported_string_escapes() {
    assert_eq!(export_sole_string_value("StringEscapes"), "\\ \n \r \t \"");
}

#[test]
fn test_form_feed_string_escape_is_rejected() {
    let path = base_path("sany/StringFormFeedEscape.tla");
    let e = module_to_xml(&[&path]).unwrap_err();
    assert_eq!(e.code, ExitCode::XmlUnrepresentableCharacter);
    assert!(e.message.contains("U+000C"), "{}", e.message);
    let (code, _, _) = run(&[&path]);
    assert_eq!(
        ExitCode::from_code(code),
        Some(ExitCode::XmlUnrepresentableCharacter)
    );
}

// ------------------------------------------------------- TestDecimalXMLExport

#[test]
fn test_decimal_xml_export() {
    let ms = xml::parse_spec(&base_path("Decimal.tla"), &[], &mut Vec::<u8>::new()).unwrap();
    let out = xml::spec_to_xml_string(
        &ms,
        xml::ExportOptions {
            restricted: false,
            uncomment: false,
            pretty: false,
            offline: false,
        },
    )
    .unwrap();
    assert!(out.contains("<integralPart>000123</integralPart>"));
    assert!(out.contains("<fractionalPart>456000</fractionalPart>"));
}

// --------------------------------------------------------- Java's output

/// The specs of `tests/xml/manifest.txt` export exactly as Java exports them.
#[test]
fn exports_match_java() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/xml");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest = std::fs::read_to_string(dir.join("manifest.txt")).unwrap();
    let mut failures = vec![];
    for line in manifest.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        let spec = root.join(parts[1]).canonicalize().unwrap();
        let spec_dir = spec.parent().unwrap().display().to_string();
        let spec = spec.display().to_string();
        let mut a = vec!["-I", &spec_dir];
        a.extend(parts[2..].iter().copied());
        a.push(&spec);
        let (code, out, err) = run(&a);
        let expected = std::fs::read_to_string(dir.join("expected").join(parts[0])).unwrap();
        if code != 0 || out != expected {
            let first = out
                .lines()
                .zip(expected.lines())
                .position(|(a, b)| a != b)
                .map(|i| i + 1);
            failures.push(format!(
                "{}: exit {} (stderr: {}), first differing line {:?}",
                parts[0], code, err, first
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// ------------------------------------------------------------- unit tests

#[test]
fn exit_codes() {
    for (i, c) in ExitCode::ALL.iter().enumerate() {
        assert_eq!(c.code(), i as i32);
        assert_eq!(ExitCode::from_code(i as i32), Some(*c));
    }
    assert_eq!(ExitCode::from_code(8), None);
    let bugs: Vec<i32> = ExitCode::ALL
        .iter()
        .filter(|c| c.is_bug())
        .map(|c| c.code())
        .collect();
    assert_eq!(bugs, vec![3, 4, 5, 6]);
}

#[test]
fn schema_validation_rejects_invalid_documents() {
    let ok = "<modules><RootModule>M</RootModule><context/></modules>";
    assert!(
        tla_front::xsd::validate_str(ok).is_err(),
        "at least one module is required"
    );
    let ok = "<modules><RootModule>M</RootModule><context/><ModuleNodeRef><UID>1</UID></ModuleNodeRef></modules>";
    assert!(tla_front::xsd::validate_str(ok).is_ok());
    let bad_uid = "<modules><RootModule>M</RootModule><context/><ModuleNodeRef><UID>x</UID></ModuleNodeRef></modules>";
    assert!(tla_front::xsd::validate_str(bad_uid).is_err());
    let bad_child = "<modules><RootModule>M</RootModule><context/><Foo/></modules>";
    assert!(tla_front::xsd::validate_str(bad_child).is_err());
    let bad_root = "<foo/>";
    assert!(tla_front::xsd::validate_str(bad_root).is_err());
}

#[test]
fn unboxing_comments() {
    let boxed = "(****)\n(* a b   *)\n(*  c *)\n(****)";
    assert_eq!(xml::unbox_comment(boxed), "a b\n c");
    assert_eq!(xml::unbox_comment("(* not boxed *)"), "(* not boxed *)");
    let eol = "\\* one\n\\*\n\\*   two";
    assert_eq!(xml::unbox_backslash_star_comment(eol), "one\n\n  two");
    assert_eq!(
        xml::unbox_backslash_star_comment("plain\ntext"),
        "plain\ntext"
    );
}

#[test]
fn serializer_escapes_like_java() {
    let mut e = Elem::new("a");
    e.children
        .push(XNode::Text("<&>\"\r\u{7f}\u{1F600}é".into()));
    assert_eq!(
        e.serialize(false),
        "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?><a>&lt;&amp;&gt;\"&#13;&#127;&#128512;é</a>"
    );
    let mut c = Elem::new("c");
    c.children.push(XNode::CData("x]]>y".into()));
    let mut p = Elem::new("p");
    p.children.push(XNode::Elem(c));
    p.children.push(XNode::Elem(Elem::new("e")));
    assert_eq!(
        p.serialize(true),
        "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?>\n<p>\n  <c><![CDATA[x]]]]><![CDATA[>y]]></c>\n  <e/>\n</p>\n"
    );
}

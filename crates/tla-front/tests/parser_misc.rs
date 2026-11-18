//! Ports of the smaller SANY parser tests in `test/tla2sany/parser/`:
//! `ParseErrorTests`, `ProofTests`, `BelchDefTests`, `TokenizerTests` and
//! `IncrementalSyntaxParseTests`.

use tla_front::ast::*;
use tla_front::lexer::{tokenize, Tok};
use tla_front::parser::{
    belch_def_trace, parse_definition_fragment, parse_expression_fragment, parse_proof_fragment,
};

fn wrap(defs: &[&str]) -> String {
    format!("---- MODULE Test ----\n{}\n====", defs.join("\n"))
}

// ------------------------------------------------------------ ParseErrorTests

#[test]
fn parse_error_messages() {
    let cases = [(
        "x = 0",
        "Was expecting \"==== or more Module body\"\nEncountered \"x\" at line",
    )];
    for (body, expected) in cases {
        let src = format!("---- MODULE SanyTest ----\n{}\n====", body);
        let e = tla_front::parse_source(&src, "SanyTest.tla").expect_err("expected parse failure");
        assert!(e.msg.contains(expected), "{}", e.msg);
    }
}

// ----------------------------------------------------------------- ProofTests

enum P {
    Proof(i32, Vec<P>),
    Step(&'static str, Vec<P>),
}

fn check(expected: &P, actual: &Proof) {
    match expected {
        P::Proof(level, kids) => match &actual.kind {
            ProofKind::Steps { level: l, steps } => {
                assert_eq!(level, l);
                assert_eq!(kids.len(), steps.len());
                for (k, s) in kids.iter().zip(steps) {
                    check_step(k, s);
                }
            }
            k => panic!("expected structured proof, got {:?}", k),
        },
        P::Step(..) => unreachable!(),
    }
}

fn check_step(expected: &P, actual: &ProofStep) {
    let P::Step(name, kids) = expected else {
        unreachable!()
    };
    let n = &actual.name[actual.name.find('>').unwrap() + 1..];
    let n = match n.find('.') {
        Some(i) => &n[..i],
        None => n,
    };
    assert_eq!(*name, n);
    if let Some(p) = &actual.proof {
        assert_eq!(kids.len(), 1);
        check(&kids[0], p);
    } else {
        assert!(kids.is_empty());
    }
}

#[test]
fn proofs() {
    use P::*;
    let cases = vec![
        (
            "PROOF <1>a A <1>b QED",
            Proof(1, vec![Step("a", vec![]), Step("b", vec![])]),
        ),
        (
            "<1>a A <1>b QED",
            Proof(1, vec![Step("a", vec![]), Step("b", vec![])]),
        ),
        (
            "<1>a. A PROOF <+> A <*> QED <1>b.. QED",
            Proof(
                1,
                vec![
                    Step(
                        "a",
                        vec![Proof(2, vec![Step("", vec![]), Step("", vec![])])],
                    ),
                    Step("b", vec![]),
                ],
            ),
        ),
        (
            "<*> A <+> A <*> QED <+> QED <*> QED",
            Proof(
                0,
                vec![
                    Step(
                        "",
                        vec![Proof(
                            1,
                            vec![
                                Step("", vec![]),
                                Step("", vec![Proof(2, vec![Step("", vec![])])]),
                            ],
                        )],
                    ),
                    Step("", vec![]),
                ],
            ),
        ),
    ];
    for (src, expected) in cases {
        let p = parse_proof_fragment(src).unwrap_or_else(|e| panic!("{}: {:?}", src, e));
        check(&expected, &p);
    }
}

// -------------------------------------------------------------- BelchDefTests

#[test]
fn belch_def() {
    let cases: Vec<(&str, Vec<&str>)> = vec![
        ("Empty module", vec![]),
        ("Single definition", vec!["op == 0"]),
        ("Multiple definitions", vec!["op == 0", "op2 == 1"]),
        ("Named theorem", vec!["op == 0 THEOREM T == TRUE"]),
        (
            "Named theorem after submodule",
            vec!["op == 0 ---- MODULE Inner ---- ==== THEOREM T == TRUE"],
        ),
    ];
    for (name, inputs) in cases {
        let toks: Vec<Tok> = belch_def_trace(&wrap(&inputs))
            .unwrap()
            .into_iter()
            .map(|t| t.tok)
            .collect();
        // header: ---- MODULE, Test, ----
        let mut i = 3;
        for input in &inputs {
            assert_eq!(toks[i], Tok::DefBreak, "{}: {:?}", name, toks);
            i += 1;
            let period = input.split(' ').count();
            // the period counts words; `---- MODULE` is one token
            let extra = input.matches("---- MODULE").count();
            i += period - extra;
        }
        assert_eq!(toks[i], Tok::End, "{}: {:?}", name, toks);
        assert_eq!(toks[i + 1], Tok::Eof);
        assert_eq!(
            toks.iter().filter(|t| **t == Tok::DefBreak).count(),
            inputs.len(),
            "{}",
            name
        );
    }
}

// ------------------------------------------------------------- TokenizerTests

#[test]
fn tokenizer() {
    let kinds = |defs: &[&str]| {
        tokenize(&wrap(defs))
            .unwrap()
            .into_iter()
            .map(|t| t.tok)
            .collect::<Vec<_>>()
    };
    let spec = |mid: Vec<Tok>| {
        let mut v = vec![Tok::BeginModule, Tok::Ident("Test".into()), Tok::Sep];
        v.extend(mid);
        v.push(Tok::End);
        v.push(Tok::Eof);
        v
    };
    assert_eq!(kinds(&[]), spec(vec![]));
    assert_eq!(
        kinds(&["CONSTANT x"]),
        spec(vec![Tok::Kw("CONSTANT"), Tok::Ident("x".into())])
    );
    assert_eq!(
        kinds(&["CONSTANTS x, y"]),
        spec(vec![
            Tok::Kw("CONSTANT"),
            Tok::Ident("x".into()),
            Tok::Sym(",".into()),
            Tok::Ident("y".into())
        ])
    );
    assert_eq!(
        kinds(&["op == 0"]),
        spec(vec![
            Tok::Ident("op".into()),
            Tok::Sym("==".into()),
            Tok::Number("0".into())
        ])
    );
    // Pragma mode: everything before `---- MODULE` is skipped.
    let t: Vec<Tok> = tokenize("---> 2 id ---- MODULE M ---- ====")
        .unwrap()
        .into_iter()
        .map(|t| t.tok)
        .collect();
    assert_eq!(
        t,
        vec![
            Tok::BeginModule,
            Tok::Ident("M".into()),
            Tok::Sep,
            Tok::End,
            Tok::Eof
        ]
    );
    // Comments
    let t: Vec<Tok> = tokenize("---- MODULE M ---- (* a (* b *) *) \\* c\n ====")
        .unwrap()
        .into_iter()
        .map(|t| t.tok)
        .collect();
    assert_eq!(
        t,
        vec![
            Tok::BeginModule,
            Tok::Ident("M".into()),
            Tok::Sep,
            Tok::End,
            Tok::Eof
        ]
    );
    let e = tokenize("---- MODULE M ---- (* a \n\n ====").unwrap_err();
    assert!(
        e.msg
            .contains("EOF reached, possibly open comment starting around line 1"),
        "{}",
        e.msg
    );
}

#[test]
fn lexical_errors() {
    for bad in [
        "x == \"a\\qb\"",
        "x == a ? b",
        "x == \"abc\ndef\"",
        "x == ¤",
    ] {
        let src = wrap(&[bad]);
        let e = tla_front::parse_source(&src, "Test.tla").expect_err(bad);
        assert!(e.msg.contains("Lexical error"), "{}: {}", bad, e.msg);
    }
}

// ------------------------------------------------- IncrementalSyntaxParseTests

#[test]
fn incremental_basic_op_def() {
    let d = parse_definition_fragment("op == 0").unwrap();
    assert_eq!(d.name, "op");
    match &d.kind {
        DefKind::Op { params, body } => {
            assert!(params.is_empty());
            assert!(matches!(&body.kind, ExprKind::Num(n) if n == "0"));
        }
        k => panic!("{:?}", k),
    }
}

#[test]
fn incremental_basic_expression() {
    let e = parse_expression_fragment("0").unwrap();
    assert!(matches!(&e.kind, ExprKind::Num(n) if n == "0"));
}

#[test]
fn incremental_conjunction_list() {
    let e = parse_expression_fragment("  /\\ TRUE\n  /\\ FALSE\n  /\\ TRUE").unwrap();
    assert!(matches!(&e.kind, ExprKind::And(v) if v.len() == 3));
}

// ------------------------------------------- end of input (checked with the jar)

/// The position of `<EOF>` (that of the last character read, as JavaCC's
/// `SimpleCharStream` gives it) and the lexical errors at the end of the
/// input, as `java tla2sany.SANY` reports them.
#[test]
fn end_of_input_errors() {
    let cases = [
        (
            "op == x",
            "Encountered \"<EOF>\" at line 2, column 7 and token \"x\"",
        ),
        (
            "op == x\n",
            "Encountered \"<EOF>\" at line 2, column 8 and token \"x\"",
        ),
        (
            "op == x\r\n",
            "Encountered \"<EOF>\" at line 2, column 9 and token \"x\"",
        ),
        (
            "op == x\t",
            "Encountered \"<EOF>\" at line 2, column 8 and token \"x\"",
        ),
        (
            "op == x \\* c",
            "Lexical error at line 2, column 13.  Encountered: <EOF> after : \"\"",
        ),
        (
            "op == x (* c",
            "Lexical error at line 2, column 13.  Encountered: <EOF> after : \"\"",
        ),
        (
            "op == x (* c\n",
            "Lexical error at line 3, column 0.  Encountered: <EOF> after : \"\"",
        ),
        (
            "op == x (* c (* d *)",
            "Encountered \"<EOF>\" at line 2, column 20 and token \"x\"",
        ),
        (
            "op == x (* a\nb (* c *) d\ne",
            "Lexical {error: EOF reached, possibly open comment starting around line 3",
        ),
        (
            "op == \"abc",
            "Lexical error at line 2, column 11.  Encountered: <EOF> after : \"\\\"abc\"",
        ),
        (
            "op == \"abc\n====\n",
            "Lexical error at line 2, column 11.  Encountered: \"\\n\" (10), after : \"\\\"abc\"",
        ),
        (
            "op == \"a\\qb\"\n====\n",
            "Lexical error at line 2, column 10.  Encountered: \"q\" (113), after : \"\\\"a\\\\\"",
        ),
    ];
    for (body, expected) in cases {
        let src = format!("---- MODULE Test ----\n{}", body);
        let mut out = tla_front::sany::SimpleSanyOutput::new(
            Vec::<u8>::new(),
            tla_front::sany::LogLevel::Info,
        );
        assert!(tla_front::sany::parse_module_text(&mut out, &src, "Test.tla").is_none());
        let out = String::from_utf8(out.into_inner()).unwrap();
        assert!(out.contains(expected), "{:?}:\n{}", body, out);
    }
}

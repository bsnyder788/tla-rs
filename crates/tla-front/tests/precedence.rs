//! Port of `test/tla2sany/parser/OperatorPrecedenceTests.java`,
//! `OperatorAssociativityTests.java` and `CanonicalOperatorTests.java`.

use tla_front::ast::{Expr, ExprKind, Unit};
use tla_front::lexer::canonical_op;
use tla_front::parser::{sany_canonical, sany_operator};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FixKind {
    Prefix,
    Infix,
    Postfix,
}
use FixKind::*;

#[derive(Debug)]
struct Operator {
    fix: FixKind,
    symbols: &'static [&'static str],
    low: i32,
    high: i32,
    associative: bool,
}

impl PartialEq for Operator {
    fn eq(&self, o: &Operator) -> bool {
        std::ptr::eq(self, o)
    }
}

impl Operator {
    fn lower_prec_than(&self, o: &Operator) -> bool {
        self.low < o.low && self.high < o.high
    }
    fn conflicts_with(&self, o: &Operator) -> bool {
        if (self.fix == o.fix && (self.fix == Prefix || self.fix == Postfix))
            || (self.fix == Infix && o.fix == Prefix)
            || (self.fix == Postfix && o.fix == Infix)
        {
            false
        } else if self == o {
            !self.associative
        } else {
            (self.low <= o.low && o.low <= self.high)
                || (self.low <= o.low && o.high <= self.high)
                || (o.low <= self.low && self.high <= o.high)
                || (self.low <= o.high && o.high <= self.high)
        }
    }
}

macro_rules! o {
    ($f:ident, [$($s:expr),*], $l:expr, $h:expr, $a:expr) => {
        Operator { fix: $f, symbols: &[$($s),*], low: $l, high: $h, associative: $a }
    };
}

static OPERATORS: &[Operator] = &[
    o!(Prefix, ["\\lnot", "~", "\\neg"], 4, 4, false),
    o!(Prefix, ["ENABLED"], 4, 15, false),
    o!(Prefix, ["UNCHANGED"], 4, 15, false),
    o!(Prefix, ["[]"], 4, 15, false),
    o!(Prefix, ["<>"], 4, 15, false),
    o!(Prefix, ["SUBSET"], 8, 8, false),
    o!(Prefix, ["UNION"], 8, 8, false),
    o!(Prefix, ["DOMAIN"], 9, 9, false),
    o!(Prefix, ["-"], 12, 12, false),
    o!(Infix, ["=>"], 1, 1, false),
    o!(Infix, ["-+->"], 2, 2, false),
    o!(Infix, ["\\equiv", "<=>"], 2, 2, false),
    o!(Infix, ["~>"], 2, 2, false),
    o!(Infix, ["\\lor", "\\/"], 3, 3, true),
    o!(Infix, ["\\land", "/\\"], 3, 3, true),
    o!(Infix, ["/=", "#"], 5, 5, false),
    o!(Infix, ["-|"], 5, 5, false),
    o!(Infix, ["::="], 5, 5, false),
    o!(Infix, [":="], 5, 5, false),
    o!(Infix, ["<"], 5, 5, false),
    o!(Infix, ["="], 5, 5, false),
    o!(Infix, ["=|"], 5, 5, false),
    o!(Infix, [">"], 5, 5, false),
    o!(Infix, ["\\approx"], 5, 5, false),
    o!(Infix, ["\\asymp"], 5, 5, false),
    o!(Infix, ["\\cong"], 5, 5, false),
    o!(Infix, ["\\doteq"], 5, 5, false),
    o!(Infix, ["\\geq", ">="], 5, 5, false),
    o!(Infix, ["\\gg"], 5, 5, false),
    o!(Infix, ["\\in"], 5, 5, false),
    o!(Infix, ["\\notin"], 5, 5, false),
    o!(Infix, ["\\leq", "<=", "=<"], 5, 5, false),
    o!(Infix, ["\\ll"], 5, 5, false),
    o!(Infix, ["\\prec"], 5, 5, false),
    o!(Infix, ["\\preceq"], 5, 5, false),
    o!(Infix, ["\\propto"], 5, 5, false),
    o!(Infix, ["\\sim"], 5, 5, false),
    o!(Infix, ["\\simeq"], 5, 5, false),
    o!(Infix, ["\\sqsubset"], 5, 5, false),
    o!(Infix, ["\\sqsubseteq"], 5, 5, false),
    o!(Infix, ["\\sqsupset"], 5, 5, false),
    o!(Infix, ["\\sqsupseteq"], 5, 5, false),
    o!(Infix, ["\\subset"], 5, 5, false),
    o!(Infix, ["\\subseteq"], 5, 5, false),
    o!(Infix, ["\\succ"], 5, 5, false),
    o!(Infix, ["\\succeq"], 5, 5, false),
    o!(Infix, ["\\supset"], 5, 5, false),
    o!(Infix, ["\\supseteq"], 5, 5, false),
    o!(Infix, ["|-"], 5, 5, false),
    o!(Infix, ["|="], 5, 5, false),
    o!(Infix, ["\\cdot"], 5, 14, true),
    o!(Infix, ["@@"], 6, 6, true),
    o!(Infix, [":>"], 7, 7, false),
    o!(Infix, ["<:"], 7, 7, false),
    o!(Infix, ["\\"], 8, 8, false),
    o!(Infix, ["\\intersect", "\\cap"], 8, 8, true),
    o!(Infix, ["\\union", "\\cup"], 8, 8, true),
    o!(Infix, [".."], 9, 9, false),
    o!(Infix, ["..."], 9, 9, false),
    o!(Infix, ["!!"], 9, 13, false),
    o!(Infix, ["##"], 9, 13, true),
    o!(Infix, ["$"], 9, 13, true),
    o!(Infix, ["$$"], 9, 13, true),
    o!(Infix, ["??"], 9, 13, true),
    o!(Infix, ["\\sqcap"], 9, 13, true),
    o!(Infix, ["\\sqcup"], 9, 13, true),
    o!(Infix, ["\\uplus"], 9, 13, true),
    o!(Infix, ["\\wr"], 9, 14, false),
    o!(Infix, ["\\oplus", "(+)"], 10, 10, true),
    o!(Infix, ["+"], 10, 10, true),
    o!(Infix, ["++"], 10, 10, true),
    o!(Infix, ["%"], 10, 11, false),
    o!(Infix, ["%%"], 10, 11, true),
    o!(Infix, ["|"], 10, 11, true),
    o!(Infix, ["||"], 10, 11, true),
    o!(Infix, ["\\ominus", "(-)"], 11, 11, true),
    o!(Infix, ["-"], 11, 11, true),
    o!(Infix, ["--"], 11, 11, true),
    o!(Infix, ["&"], 13, 13, true),
    o!(Infix, ["&&"], 13, 13, true),
    o!(Infix, ["\\odot", "(.)"], 13, 13, true),
    o!(Infix, ["\\oslash", "(/)"], 13, 13, false),
    o!(Infix, ["\\otimes", "(\\X)"], 13, 13, true),
    o!(Infix, ["*"], 13, 13, true),
    o!(Infix, ["**"], 13, 13, true),
    o!(Infix, ["/"], 13, 13, false),
    o!(Infix, ["//"], 13, 13, false),
    o!(Infix, ["\\bigcirc"], 13, 13, true),
    o!(Infix, ["\\bullet"], 13, 13, true),
    o!(Infix, ["\\div"], 13, 13, false),
    o!(Infix, ["\\o", "\\circ"], 13, 13, true),
    o!(Infix, ["\\star"], 13, 13, true),
    o!(Infix, ["^"], 14, 14, false),
    o!(Infix, ["^^"], 14, 14, false),
    o!(Postfix, ["^+"], 15, 15, false),
    o!(Postfix, ["^*"], 15, 15, false),
    o!(Postfix, ["^#"], 15, 15, false),
    o!(Postfix, ["'"], 15, 15, false),
];

fn module(expr: &str) -> String {
    format!("---- MODULE Test ----\nASSUME {} \n====", expr)
}

fn derive(op1: &Operator, s1: &str, op2: &Operator, s2: &str) -> String {
    match (op1.fix, op2.fix) {
        (Prefix, Prefix) => format!("{} {} A", s1, s2),
        (Prefix, Infix) => format!("{} A {} B", s1, s2),
        (Prefix, Postfix) => format!("{} A {}", s1, s2),
        (Infix, Prefix) => format!("A {} {} B", s1, s2),
        (Infix, Infix) => format!("A {} B {} C", s1, s2),
        (Infix, Postfix) => format!("A {} B {}", s1, s2),
        (Postfix, Infix) => format!("A {} {} B", s1, s2),
        (Postfix, Postfix) => format!("A {} {}", s1, s2),
        (Postfix, Prefix) => unreachable!(),
    }
}

/// Canonical (SANY) name of a test symbol in its fix position.
fn canon(sym: &str, fix: FixKind) -> String {
    if fix == Prefix && sym == "-" {
        return "-.".into();
    }
    let c = canonical_op(sym).unwrap_or_else(|| panic!("unknown symbol {}", sym));
    sany_canonical(c).to_string()
}

/// (operator name, children) of the top operator node of `e`.
fn top(e: &Expr) -> (String, Vec<Expr>) {
    let (n, a): (&str, Vec<Expr>) = match &e.kind {
        ExprKind::And(v) | ExprKind::Or(v) => {
            let name = if matches!(e.kind, ExprKind::And(_)) {
                "/\\"
            } else {
                "\\/"
            };
            let mut v = v.clone();
            let r = v.pop().unwrap();
            let l = if v.len() == 1 {
                v.pop().unwrap()
            } else {
                let k = if name == "/\\" {
                    ExprKind::And(v)
                } else {
                    ExprKind::Or(v)
                };
                std::rc::Rc::new(tla_front::ast::ExprNode {
                    kind: k,
                    span: e.span,
                })
            };
            (name, vec![l, r])
        }
        ExprKind::Implies(a, b) => ("=>", vec![a.clone(), b.clone()]),
        ExprKind::Equiv(a, b) => ("<=>", vec![a.clone(), b.clone()]),
        ExprKind::LeadsTo(a, b) => ("~>", vec![a.clone(), b.clone()]),
        ExprKind::WhilePlus(a, b) => ("-+->", vec![a.clone(), b.clone()]),
        ExprKind::Cdot(a, b) => ("\\cdot", vec![a.clone(), b.clone()]),
        ExprKind::Not(a) => ("~", vec![a.clone()]),
        ExprKind::Always(a) => ("[]", vec![a.clone()]),
        ExprKind::Eventually(a) => ("<>", vec![a.clone()]),
        ExprKind::Enabled(a) => ("ENABLED", vec![a.clone()]),
        ExprKind::Unchanged(a) => ("UNCHANGED", vec![a.clone()]),
        ExprKind::Prime(a) => ("'", vec![a.clone()]),
        ExprKind::Op { name, args } => (name.as_str(), args.clone()),
        k => panic!("not an operator expression: {:?}", k),
    };
    (sany_canonical(n).to_string(), a)
}

fn is_ident(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::OpApp { path, args, .. } if path.is_empty() && args.is_empty())
}

fn assume_expr(src: &str) -> Result<Expr, String> {
    let m = tla_front::parse_source(src, "Test.tla").map_err(|e| e.msg)?;
    match &m.units[0] {
        Unit::Assume(_, e, _) => Ok(e.clone()),
        u => panic!("{:?}", u),
    }
}

#[test]
fn operator_precedence() {
    let mut count = 0;
    let mut failures = vec![];
    for op1 in OPERATORS {
        for op2 in OPERATORS {
            if op1.fix == Postfix && op2.fix == Prefix {
                continue;
            }
            // https://github.com/tlaplus/tlaplus/issues/893 (skipped upstream)
            if op1.fix == Infix
                && op2.fix == Prefix
                && op2.symbols[0] == "-"
                && op2.lower_prec_than(op1)
            {
                continue;
            }
            for s1 in op1.symbols {
                for s2 in op2.symbols {
                    count += 1;
                    let expr = derive(op1, s1, op2, s2);
                    let expect_ok = !op1.conflicts_with(op2);
                    match assume_expr(&module(&expr)) {
                        Err(e) => {
                            if expect_ok {
                                failures.push(format!(
                                    "{}: expected success, got {}",
                                    expr,
                                    e.replace('\n', " ")
                                ));
                            }
                        }
                        Ok(e) => {
                            if !expect_ok {
                                failures.push(format!("{}: expected failure", expr));
                                continue;
                            }
                            let (lower, kids) = top(&e);
                            let higher_e = match higher_child(&kids) {
                                Some(h) => h,
                                None => {
                                    failures.push(format!("{}: bad shape", expr));
                                    continue;
                                }
                            };
                            let (higher, _) = top(&higher_e);
                            let (c1, c2) = (canon(s1, op1.fix), canon(s2, op2.fix));
                            let (exp_lower, exp_higher) = if op1 == op2 {
                                if op1.associative {
                                    (c2, c1)
                                } else {
                                    (c1, c2)
                                }
                            } else if op1.lower_prec_than(op2) || op2.fix == Prefix {
                                (c1, c2)
                            } else {
                                (c2, c1)
                            };
                            if lower != exp_lower || higher != exp_higher {
                                failures.push(format!(
                                    "{}: got ({} over {}), expected ({} over {})",
                                    expr, lower, higher, exp_lower, exp_higher
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(count > 10000);
    assert!(
        failures.is_empty(),
        "{} of {} failed:\n{}",
        failures.len(),
        count,
        failures[..failures.len().min(50)].join("\n")
    );
}

/// `getHigherPrecOp`: the operand (for an infix node the non-identifier one).
fn higher_child(kids: &[Expr]) -> Option<Expr> {
    match kids.len() {
        1 => Some(kids[0].clone()),
        2 => Some(if is_ident(&kids[0]) {
            kids[1].clone()
        } else {
            kids[0].clone()
        }),
        _ => None,
    }
}

#[test]
fn operator_associativity() {
    let mut failures = vec![];
    for op in OPERATORS.iter().filter(|o| o.fix == Infix) {
        for s1 in op.symbols {
            for s2 in op.symbols {
                let expr = format!("A {} B {} C", s1, s2);
                let ok = assume_expr(&module(&expr)).is_ok();
                if ok != op.associative {
                    failures.push(expr);
                }
            }
        }
    }
    assert!(failures.is_empty(), "{:?}", failures);
}

#[test]
fn canonical_operators() {
    for op in OPERATORS {
        let expected = op.symbols[0];
        for s in op.symbols {
            let c = canon(s, op.fix);
            let exp = if op.fix == Prefix && expected == "-" {
                "-."
            } else {
                expected
            };
            assert_eq!(c, exp, "{}", s);
            assert!(
                sany_operator(canonical_op(s).unwrap()).is_some() || s == &"-",
                "{}",
                s
            );
        }
    }
}

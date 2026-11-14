//! Tests for the port of `tlc2.pprint.PrettyPrint` / `tlc2.value.Values.ppr`.

use tlc::pretty::{mypp, ppr, ppr_str, WIDTH};
use tlc::value::{intern, Value};

fn lines_fit(s: &str, w: usize) -> bool {
    s.lines().all(|l| l.encode_utf16().count() <= w)
}

// --- Port of BugzillaBug279Test (its only use of Values.ppr) ---------------

/// `Values.ppr(new SubsetValue(new IntervalValue(1, 8)).toSetEnum().normalize())`:
/// a 256-element set whose elements each fit on one line, so every element
/// gets its own line inside `{ ... }`.
#[test]
fn bugzilla279_subset_of_1_to_8() {
    let mut subsets: Vec<Vec<i32>> = Vec::new();
    for mask in 0u32..256 {
        subsets.push((1..=8).filter(|i| mask & (1 << (i - 1)) != 0).collect());
    }
    let v = Value::set_from(
        subsets
            .iter()
            .map(|s| Value::set_sorted(s.iter().map(|&i| Value::Int(i)).collect()))
            .collect(),
    )
    .unwrap();
    // TLC set order: by cardinality, then element-wise.
    subsets.sort_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
    let elems: Vec<String> = subsets
        .iter()
        .map(|s| {
            format!(
                "{{{}}}",
                s.iter()
                    .map(|i| i.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect();
    let expected = format!("{{ {} }}", elems.join(",\n  "));
    assert_eq!(ppr(&v), expected);
    assert!(expected.starts_with("{ {},\n  {1},\n  {2},\n"));
    assert!(expected.ends_with(",\n  {1, 2, 3, 4, 5, 6, 7, 8} }"));
}

/// The other states of the same trace print unchanged.
#[test]
fn bugzilla279_short_values() {
    assert_eq!(ppr_str("{}"), "{}");
    assert_eq!(ppr_str("{5}"), "{5}");
    assert_eq!(ppr_str("SUBSET (1..20)"), "SUBSET (1..20)");
}

// --- Values that fit, and parse failures (returned unchanged) --------------

#[test]
fn fits_unchanged() {
    for s in [
        "0",
        "-17",
        "TRUE",
        "\"hello world\"",
        "1..3",
        "<<>>",
        "[a |-> 1]",
        "(1 :> 2)",
    ] {
        assert_eq!(ppr_str(s), s);
    }
    let long = format!("<<{}>>", ["1"; 39].join(", "));
    assert_eq!(long.len(), 4 + 39 + 38 * 2);
    assert_ne!(ppr_str(&long), long);
    let fit = format!("{{\"{}\"}}", "x".repeat(76));
    assert_eq!(fit.len(), WIDTH);
    assert_eq!(ppr_str(&fit), fit);
    // One more character: the set breaks, the (too long) constant does not.
    let x = "x".repeat(77);
    assert_eq!(ppr_str(&format!("{{\"{x}\"}}")), format!("{{ \"{x}\" }}"));
}

#[test]
fn parse_failures_unchanged() {
    // Underscore is not a letter or digit, so model values like m_1 abort.
    let s = format!(
        "{{{}}}",
        (1..30)
            .map(|i| format!("m_{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    assert_eq!(ppr_str(&s), s);
    // Strings are scanned to the next quote with no escape handling.
    let s = format!("<<\"a\\\"b\", {}>>", ["123456"; 12].join(", "));
    assert_eq!(ppr_str(&s), s);
    // Trailing text after the value.
    assert_eq!(mypp("{1, 2, 3} junk", 3), "{1, 2, 3} junk");
    // Unterminated values and half-intervals.
    assert_eq!(mypp("{1, 2, 3", 3), "{1, 2, 3");
    // A sequence missing its final '>' runs one past the end: Java's
    // substring then throws (unchanged), but if the value must be broken
    // the substring is never taken.
    assert_eq!(mypp("<<1, 2>", 80), "<<1, 2>");
    assert_eq!(mypp("<<1, 2>", 3), "<< 1,\n   2 >>");
    assert_eq!(mypp("{1..3, -4, 5..}", 5), "{1..3, -4, 5..}");
    assert_eq!(mypp("", 5), "");
    // Missing :> / |->.
    assert_eq!(mypp("(1, 2)", 3), "(1, 2)");
    assert_eq!(mypp("[a = 1]", 3), "[a = 1]");
    // Operators and lambdas are not parseable.
    let s = format!("{{{}}}", ["LAMBDA x: x"; 10].join(", "));
    assert_eq!(ppr_str(&s), s);
}

// --- Line breaking (hand-checked against the Java algorithm) ---------------

#[test]
fn set_and_sequence() {
    assert_eq!(mypp("{1, 2, 3, 4, 5}", 10), "{ 1,\n  2,\n  3,\n  4,\n  5 }");
    assert_eq!(
        mypp("<<1, 2, 3, 4, 5>>", 10),
        "<< 1,\n   2,\n   3,\n   4,\n   5 >>"
    );
    // Constants and intervals are never broken.
    assert_eq!(
        mypp("{-12345, 1..1000, \"a b c\"}", 6),
        "{ -12345,\n  1..1000,\n  \"a b c\" }"
    );
}

#[test]
fn nested_set_in_sequence() {
    assert_eq!(
        mypp("<<{1, 2}, {3, 4, 5, 6, 7}>>", 14),
        "<< {1, 2},\n   { 3,\n     4,\n     5,\n     6,\n     7 } >>"
    );
}

#[test]
fn record() {
    assert_eq!(
        mypp("[a |-> 1, bb |-> <<1, 2>>]", 12),
        "[ a |-> 1,\n  bb |->\n      << 1,\n         2 >> ]"
    );
    assert_eq!(
        mypp("[a |-> {1, 2, 3, 4, 5, 6}, b |-> 2]", 16),
        "[ a |->\n      { 1,\n        2,\n        3,\n        4,\n        5,\n        6 },\n  b |-> 2 ]"
    );
}

#[test]
fn function() {
    assert_eq!(
        mypp("(1 :> \"a\" @@ 2 :> \"b\")", 12),
        "( 1 :>\n      \"a\" @@\n  2 :> \"b\" )"
    );
    // Argument too wide for one line: formatted over several lines itself.
    assert_eq!(
        mypp("(<<1, 2, 3>> :> 1 @@ <<4, 5, 6>> :> 2)", 12),
        "( << 1,\n     2,\n     3 >> :>\n      1 @@\n  << 4,\n     5,\n     6 >> :>\n      2 )"
    );
}

#[test]
fn deeply_nested() {
    assert_eq!(
        mypp("[a |-> [b |-> (1 :> \"xx\" @@ 2 :> \"yy\"), c |-> <<>>], d |-> {}]", 20),
        "[ a |->\n      [ b |->\n            ( 1 :>\n                  \"xx\" @@\n              2 :>\n                  \"yy\" ),\n        c |->\n            <<>> ],\n  d |-> {} ]"
    );
}

#[test]
fn subset() {
    // Java's SUBSET pad (" ") is shorter than its opener ("SUBSET ").
    assert_eq!(mypp("SUBSET {1, 2, 3}", 10), "SUBSET { 1,\n   2,\n   3 } ");
}

#[test]
fn whitespace_in_input_is_preserved_in_fitting_subvalues() {
    assert_eq!(
        mypp("{ <<1,2>> ,  {3,   4}, 555555 }", 12),
        "{ <<1,2>>,\n  {3,   4},\n  555555 }"
    );
}

// --- Through Value::to_string at width 80 -----------------------------------

#[test]
fn ppr_values_width_80() {
    let rec = |i: i32| {
        Value::record(vec![
            (intern("id"), Value::Int(i)),
            (intern("name"), Value::str(&format!("process-{i}"))),
            (
                intern("queue"),
                Value::tuple((0..i).map(Value::Int).collect()),
            ),
        ])
    };
    let v = Value::tuple((1..=4).map(|i| rec(i * 4)).collect());
    let s = v.to_string();
    let out = ppr(&v);
    assert!(s.len() > WIDTH);
    assert!(lines_fit(&out, WIDTH), "{out}");
    let squash = |x: &str| x.split_whitespace().collect::<String>();
    assert_eq!(squash(&out), squash(&s));
    let expected = "\
<< [id |-> 4, name |-> \"process-4\", queue |-> <<0, 1, 2, 3>>],
   [id |-> 8, name |-> \"process-8\", queue |-> <<0, 1, 2, 3, 4, 5, 6, 7>>],
   [ id |-> 12,
     name |-> \"process-12\",
     queue |-> <<0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11>> ],
   [ id |-> 16,
     name |-> \"process-16\",
     queue |-> <<0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15>> ] >>";
    assert_eq!(out, expected);
}

#[test]
fn ppr_fits_unchanged() {
    let v = Value::set_sorted((1..=5).map(Value::Int).collect());
    assert_eq!(ppr(&v), "{1, 2, 3, 4, 5}");
}

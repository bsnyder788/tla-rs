//! Hand port of the Java JUnit test `test/tlc2/model/MCStateTest.java`
//! (`tlc2.model.MCState`, whose TLC-side use is the trace exploration spec
//! writer, `tlc::spec_te`).

/// `TLAConstants.L_SQUARE_BRACKET`, `RECORD_ARROW`, `COMMA`, `R_SQUARE_BRACKET`.
const L_SQUARE_BRACKET: &str = "[";
const RECORD_ARROW: &str = " |-> ";
const COMMA: &str = ",";
const R_SQUARE_BRACKET: &str = "]";

/// `Utils.buildState(ordinal, name, location, assignments)`: the state's
/// variables (`assignment.split("=")`, trimmed).
fn build_state_variables(assignments: &[&'static str]) -> Vec<(&'static str, &'static str)> {
    assignments
        .iter()
        .map(|a| {
            let mut split = a.split('=');
            (split.next().unwrap().trim(), split.next().unwrap().trim())
        })
        .collect()
}

/// Java: `tlc2.model.MCStateTest#testParseRoundTrips`
#[test]
#[ignore = "port: MCState.parseState (parsing TLC's printed error-trace states) is a Toolbox API that TLC never calls; spec_te.rs builds its MCStates from values"]
fn test_parse_round_trips() {}

/// Java: `tlc2.model.MCStateTest#testSimpleRecordPrinter`
#[test]
fn test_simple_record_printer() {
    // Utils.buildState(1, "Initial predicate", "", "x = 8", "y = 7")
    let input = build_state_variables(&["x = 8", "y = 7"]);
    let actual = tlc::spec_te::mc_state_as_simple_record(&input);
    let expected_tokens = [
        L_SQUARE_BRACKET,
        "x",
        RECORD_ARROW.trim(),
        "8",
        COMMA,
        "y",
        RECORD_ARROW.trim(),
        "7",
        R_SQUARE_BRACKET,
    ];
    let mut remaining = actual.trim().to_string();
    for expected_token in expected_tokens {
        if let Some(rest) = remaining.strip_prefix(expected_token) {
            remaining = rest.trim().to_string();
        } else {
            panic!(
                "Required token [{}]; received [{}]",
                expected_token, remaining
            );
        }
    }
}

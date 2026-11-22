//! `x \in [D -> R]` is tested without building the set of functions (`eval::eval_in`);
//! the result, and TLC's error for a value that is not a function (which shows the set),
//! must be TLC's (expected output from tla2tools.jar).
mod common;
use common::*;

#[test]
fn membership_in_a_set_of_functions() {
    let t = Setup::new("FcnSetMember").run();
    t.assert_recorded(ec::TLC_FINISHED);
    t.assert_not_recorded(ec::GENERAL);
    t.assert_stats("3", "3", "0");
}

#[test]
fn a_non_function_is_reported_with_the_set() {
    let t = Setup::new("FcnSetMemberError").run();
    assert!(
        t.output.contains(
            "Attempted to check if \n0\nwhich is not a TLC function value, is in the set of functions:\n{ (<<\"p\", 1>> :> FALSE @@ <<\"p\", 2>> :> FALSE),"
        ),
        "{}",
        t.output
    );
    assert!(t.output.contains("TLC was unable to fingerprint."), "{}", t.output);
}

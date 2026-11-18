//! Hand port of `test/formatter/InputFolderTest.java` and
//! `SubmodulesTest.java` (both `LexiconTest`s over the resources
//! `tests/resources/{inputs,outputs}`, copied from
//! `test-resources/formatter`).
mod common;
use common::*;

/// Java: `formatter.InputFolderTest#testPlayground`
#[test]
fn test_playground() {
    test_spec_files("Playground");
}

/// Java: `formatter.InputFolderTest#testFormatHourClock`
#[test]
fn test_format_hour_clock() {
    test_spec_files("HourClock");
}

/// Java: `formatter.InputFolderTest#testRecordsWithNestedRecordsAndSequences`
#[test]
fn test_records_with_nested_records_and_sequences() {
    test_spec_files("RecordsWithNestedRecordsAndSequences");
}

/// Java: `formatter.InputFolderTest#testIFET`
#[test]
fn test_ifet() {
    test_spec_files("IfThenElseTest");
}

/// Java: `formatter.InputFolderTest#testStones`
#[test]
fn test_stones() {
    test_spec_files("Stones");
}

/// Java: `formatter.InputFolderTest#testTowerOfHanoi`
#[test]
fn test_tower_of_hanoi() {
    test_spec_files("TowerOfHanoi");
}

/// Java: `formatter.InputFolderTest#testSlush`
#[test]
fn test_slush() {
    test_spec_files("Slush");
}

/// Java: `formatter.InputFolderTest#testAllConstructs`
#[test]
fn test_all_constructs() {
    test_spec_files("AllConstructs");
}

/// Java: `formatter.InputFolderTest#testTransitiveClosure`
#[test]
fn test_transitive_closure() {
    test_spec_files("TransitiveClosure");
}

/// Java: `formatter.SubmodulesTest#testSubmodules`
#[test]
fn test_submodules() {
    test_spec_files("Submodules");
}

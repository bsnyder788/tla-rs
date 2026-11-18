//! Port of `test/tla2sany/semantic/SemanticErrorCorpusTests.java` (one test
//! per file of `tests/semantic/error_corpus`), `SemanticCorpusTests.java`
//! (resolution only; the RefersTo/IsLevel assertions are not checked),
//! `TestLevelChecking.java`,
//! `TestErrors.java`, and the SANY driver tests `Github723Test`,
//! `RecursiveDefDeclMismatchTest`, `IllegalOperatorTest`.
//!
//! Uses the opt-in `tla_front::semantic` analysis.

use std::path::{Path, PathBuf};
use tla_front::semantic::{analyze_file, code, severity, ErrorLevel, Errors};

fn dir(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

fn check_corpus(file: &str) {
    let name = file.trim_end_matches(".tla");
    let expected: u32 = name[1..5].parse().unwrap();
    let path = dir("tests/semantic/error_corpus").join(file);
    let log = analyze_file(&path, &[]);
    assert_eq!(
        log.is_failure(),
        severity(expected) == ErrorLevel::Error,
        "{}",
        log
    );
    assert!(
        log.messages().iter().any(|m| m.code == expected),
        "expected {} in:\n{}",
        expected,
        log
    );
}

/// `SemanticErrorCorpusTests.parse` for the warnings of the parsing phase
/// (the PlusCal translation checks 4803-4805, `SpecObj.validateParseUnit`):
/// `SANY.frontEndParse` with the PlusCal validation, whose messages are the
/// result when there are any.
fn check_corpus_parse_phase(file: &str) {
    use tla_front::sany::{self, LogLevel, RecordedSanyOutput, SanySettings, SpecObj};
    let name = file.trim_end_matches(".tla");
    let expected: u32 = name[1..5].parse().unwrap();
    let path = dir("tests/semantic/error_corpus").join(file);
    let mut spec = SpecObj::new(
        &path.display().to_string(),
        Some(vec![path.parent().unwrap().to_path_buf()]),
    );
    let mut out = RecordedSanyOutput::new(LogLevel::Info);
    let settings = SanySettings::new(
        false,
        true,
        true,
        true,
        Default::default(),
        Default::default(),
    );
    sany::parse(&mut spec, &mut out, &settings);
    let log = &spec.parse_errors;
    assert!(log.num_messages() > 0, "{}", out);
    assert_eq!(
        log.is_failure(),
        severity(expected) == ErrorLevel::Error,
        "{}",
        log
    );
    assert!(
        log.messages().iter().any(|m| m.code == expected),
        "expected {} in:\n{}",
        expected,
        log
    );
}

#[test]
fn corpus_e4200_instance_test() {
    check_corpus("E4200_Instance_Test.tla");
}

#[test]
fn corpus_e4200_local_test() {
    check_corpus("E4200_Local_Test.tla");
}

#[test]
fn corpus_e4200_test() {
    check_corpus("E4200_Test.tla");
}

#[test]
fn corpus_e4200_use_test() {
    check_corpus("E4200_Use_Test.tla");
}

#[test]
fn corpus_e4201_boundsymbol_test() {
    check_corpus("E4201_BoundSymbol_Test.tla");
}

#[test]
fn corpus_e4201_function_test() {
    check_corpus("E4201_Function_Test.tla");
}

#[test]
fn corpus_e4201_opparameter_test() {
    check_corpus("E4201_OpParameter_Test.tla");
}

#[test]
fn corpus_e4201_opparameter_twice_test() {
    check_corpus("E4201_OpParameter_Twice_Test.tla");
}

#[test]
fn corpus_e4201_op_test() {
    check_corpus("E4201_Op_Test.tla");
}

#[test]
fn corpus_e4201_variablename_test() {
    check_corpus("E4201_VariableName_Test.tla");
}

#[test]
fn corpus_e4202_test() {
    check_corpus("E4202_Test.tla");
}

#[test]
fn corpus_e4203_test() {
    check_corpus("E4203_Test.tla");
}

#[test]
fn corpus_e4204_0_required_1_provided_test() {
    check_corpus("E4204_0_Required_1_Provided_Test.tla");
}

#[test]
fn corpus_e4204_1_required_0_provided_test() {
    check_corpus("E4204_1_Required_0_Provided_Test.tla");
}

#[test]
fn corpus_e4204_1_required_2_provided_test() {
    check_corpus("E4204_1_Required_2_Provided_Test.tla");
}

#[test]
fn corpus_e4204_2_required_0_provided_test() {
    check_corpus("E4204_2_Required_0_Provided_Test.tla");
}

#[test]
fn corpus_e4204_2_required_1_provided_test() {
    check_corpus("E4204_2_Required_1_Provided_Test.tla");
}

#[test]
fn corpus_e4204_2_required_3_provided_test() {
    check_corpus("E4204_2_Required_3_Provided_Test.tla");
}

#[test]
fn corpus_e4204_constant_test() {
    check_corpus("E4204_Constant_Test.tla");
}

#[test]
fn corpus_e4204_instance_test() {
    check_corpus("E4204_Instance_Test.tla");
}

#[test]
fn corpus_e4205_test() {
    check_corpus("E4205_Test.tla");
}

#[test]
fn corpus_e4206_test() {
    check_corpus("E4206_Test.tla");
}

#[test]
fn corpus_e4220_test() {
    check_corpus("E4220_Test.tla");
}

#[test]
fn corpus_e4221_test() {
    check_corpus("E4221_Test.tla");
}

#[test]
fn corpus_e4222_instance_test() {
    check_corpus("E4222_Instance_Test.tla");
}

#[test]
fn corpus_e4222_test() {
    check_corpus("E4222_Test.tla");
}

#[test]
fn corpus_e4223_test() {
    check_corpus("E4223_Test.tla");
}

#[test]
fn corpus_e4224_test() {
    check_corpus("E4224_Test.tla");
}

#[test]
fn corpus_e4240_test() {
    check_corpus("E4240_Test.tla");
}

#[test]
fn corpus_e4241_test() {
    check_corpus("E4241_Test.tla");
}

#[test]
fn corpus_e4242_illegal_test() {
    check_corpus("E4242_Illegal_Test.tla");
}

#[test]
fn corpus_e4242_undefined_test() {
    check_corpus("E4242_Undefined_Test.tla");
}

#[test]
fn corpus_e4243_1_required_0_provided_test() {
    check_corpus("E4243_1_Required_0_Provided_Test.tla");
}

#[test]
fn corpus_e4243_1_required_2_provided_test() {
    check_corpus("E4243_1_Required_2_Provided_Test.tla");
}

#[test]
fn corpus_e4243_2_required_1_provided_test() {
    check_corpus("E4243_2_Required_1_Provided_Test.tla");
}

#[test]
fn corpus_e4244_always_test() {
    check_corpus("E4244_Always_Test.tla");
}

#[test]
fn corpus_e4244_eventually_test() {
    check_corpus("E4244_Eventually_Test.tla");
}

#[test]
fn corpus_e4244_op_test() {
    check_corpus("E4244_Op_Test.tla");
}

#[test]
fn corpus_e4244_prime_test() {
    check_corpus("E4244_Prime_Test.tla");
}

#[test]
fn corpus_e4245_constant_sub_test() {
    check_corpus("E4245_Constant_Sub_Test.tla");
}

#[test]
fn corpus_e4245_variable_sub_test() {
    check_corpus("E4245_Variable_Sub_Test.tla");
}

#[test]
fn corpus_e4246_test() {
    check_corpus("E4246_Test.tla");
}

#[test]
fn corpus_e4247_test() {
    check_corpus("E4247_Test.tla");
}

#[test]
fn corpus_e4260_1_expected_2_provided_test() {
    check_corpus("E4260_1_Expected_2_Provided_Test.tla");
}

#[test]
fn corpus_e4260_2_expected_3_provided_test() {
    check_corpus("E4260_2_Expected_3_Provided_Test.tla");
}

#[test]
fn corpus_e4261_test() {
    check_corpus("E4261_Test.tla");
}

#[test]
fn corpus_e4262_test() {
    check_corpus("E4262_Test.tla");
}

#[test]
fn corpus_e4270_test() {
    check_corpus("E4270_Test.tla");
}

#[test]
fn corpus_e4271_1_required_0_provided_test() {
    check_corpus("E4271_1_Required_0_Provided_Test.tla");
}

#[test]
fn corpus_e4271_1_required_2_provided_test() {
    check_corpus("E4271_1_Required_2_Provided_Test.tla");
}

#[test]
fn corpus_e4271_2_required_0_provided_test() {
    check_corpus("E4271_2_Required_0_Provided_Test.tla");
}

#[test]
fn corpus_e4271_2_required_1_provided_test() {
    check_corpus("E4271_2_Required_1_Provided_Test.tla");
}

#[test]
fn corpus_e4271_2_required_3_provided_test() {
    check_corpus("E4271_2_Required_3_Provided_Test.tla");
}

#[test]
fn corpus_e4272_test() {
    check_corpus("E4272_Test.tla");
}

#[test]
fn corpus_e4273_test() {
    check_corpus("E4273_Test.tla");
}

#[test]
fn corpus_e4274_1_required_2_provided_test() {
    check_corpus("E4274_1_Required_2_Provided_Test.tla");
}

#[test]
fn corpus_e4274_2_required_1_provided_test() {
    check_corpus("E4274_2_Required_1_Provided_Test.tla");
}

#[test]
fn corpus_e4274_2_required_3_provided_test() {
    check_corpus("E4274_2_Required_3_Provided_Test.tla");
}

#[test]
fn corpus_e4275_test() {
    check_corpus("E4275_Test.tla");
}

#[test]
fn corpus_e4290_test() {
    check_corpus("E4290_Test.tla");
}

#[test]
fn corpus_e4291_test() {
    check_corpus("E4291_Test.tla");
}

#[test]
fn corpus_e4292_0_expected_1_provided_test() {
    check_corpus("E4292_0_Expected_1_Provided_Test.tla");
}

#[test]
fn corpus_e4292_1_expected_0_provided_test() {
    check_corpus("E4292_1_Expected_0_Provided_Test.tla");
}

#[test]
fn corpus_e4292_1_expected_2_provided_test() {
    check_corpus("E4292_1_Expected_2_Provided_Test.tla");
}

#[test]
fn corpus_e4292_function_test() {
    check_corpus("E4292_Function_Test.tla");
}

#[test]
fn corpus_e4293_function_test() {
    check_corpus("E4293_Function_Test.tla");
}

#[test]
fn corpus_e4293_test() {
    check_corpus("E4293_Test.tla");
}

#[test]
fn corpus_e4294_constant_test() {
    check_corpus("E4294_Constant_Test.tla");
}

#[test]
fn corpus_e4294_module_test() {
    check_corpus("E4294_Module_Test.tla");
}

#[test]
fn corpus_e4294_proof_test() {
    check_corpus("E4294_Proof_Test.tla");
}

#[test]
fn corpus_e4294_theorem_test() {
    check_corpus("E4294_Theorem_Test.tla");
}

#[test]
fn corpus_e4294_use_or_hide_test() {
    check_corpus("E4294_Use_or_Hide_Test.tla");
}

#[test]
fn corpus_e4294_variable_test() {
    check_corpus("E4294_Variable_Test.tla");
}

#[test]
fn corpus_e4310_test() {
    check_corpus("E4310_Test.tla");
}

#[test]
fn corpus_e4311_test() {
    check_corpus("E4311_Test.tla");
}

#[test]
fn corpus_e4312_leadsto_l_test() {
    check_corpus("E4312_LeadsTo_L_Test.tla");
}

#[test]
fn corpus_e4312_leadsto_r_test() {
    check_corpus("E4312_LeadsTo_R_Test.tla");
}

#[test]
fn corpus_e4312_plusarrow_l_test() {
    check_corpus("E4312_PlusArrow_L_Test.tla");
}

#[test]
fn corpus_e4312_plusarrow_r_test() {
    check_corpus("E4312_PlusArrow_R_Test.tla");
}

#[test]
fn corpus_e4313_conjlist_test() {
    check_corpus("E4313_ConjList_Test.tla");
}

#[test]
fn corpus_e4313_disjlist_test() {
    check_corpus("E4313_DisjList_Test.tla");
}

#[test]
fn corpus_e4313_iff_test() {
    check_corpus("E4313_IFF_Test.tla");
}

#[test]
fn corpus_e4313_implies_test() {
    check_corpus("E4313_Implies_Test.tla");
}

#[test]
fn corpus_e4313_land_test() {
    check_corpus("E4313_LAnd_Test.tla");
}

#[test]
fn corpus_e4313_lor_test() {
    check_corpus("E4313_LOr_Test.tla");
}

#[test]
fn corpus_e4314_existential_test() {
    check_corpus("E4314_Existential_Test.tla");
}

#[test]
fn corpus_e4314_universal_test() {
    check_corpus("E4314_Universal_Test.tla");
}

#[test]
fn corpus_e4315_existential_test() {
    check_corpus("E4315_Existential_Test.tla");
}

#[test]
fn corpus_e4315_universal_test() {
    check_corpus("E4315_Universal_Test.tla");
}

#[test]
fn corpus_e4330_quantifier_test() {
    check_corpus("E4330_Quantifier_Test.tla");
}

#[test]
fn corpus_e4331_function_test() {
    check_corpus("E4331_Function_Test.tla");
}

#[test]
fn corpus_e4331_quantifier_test() {
    check_corpus("E4331_Quantifier_Test.tla");
}

#[test]
fn corpus_e4331_set_test() {
    check_corpus("E4331_Set_Test.tla");
}

#[test]
fn corpus_e4332_collision_test() {
    check_corpus("E4332_Collision_Test.tla");
}

#[test]
fn corpus_e4332_op_test() {
    check_corpus("E4332_Op_Test.tla");
}

#[test]
fn corpus_e4332_quantifier_test() {
    check_corpus("E4332_Quantifier_Test.tla");
}

#[test]
fn corpus_e4332_set_test() {
    check_corpus("E4332_Set_Test.tla");
}

#[test]
fn corpus_e4333_assume_test() {
    check_corpus("E4333_Assume_Test.tla");
}

#[test]
fn corpus_e4333_theorem_test() {
    check_corpus("E4333_Theorem_Test.tla");
}

#[test]
fn corpus_e4334_test() {
    check_corpus("E4334_Test.tla");
}

#[test]
fn corpus_e4335_test() {
    check_corpus("E4335_Test.tla");
}

#[test]
fn corpus_e4336_test() {
    check_corpus("E4336_Test.tla");
}

#[test]
fn corpus_e4337_test() {
    check_corpus("E4337_Test.tla");
}

#[test]
fn corpus_e4350_plus_test() {
    check_corpus("E4350_Plus_Test.tla");
}

#[test]
fn corpus_e4350_star_test() {
    check_corpus("E4350_Star_Test.tla");
}

#[test]
fn corpus_e4351_test() {
    check_corpus("E4351_Test.tla");
}

#[test]
fn corpus_e4352_have_test() {
    check_corpus("E4352_Have_Test.tla");
}

#[test]
fn corpus_e4352_take_test() {
    check_corpus("E4352_Take_Test.tla");
}

#[test]
fn corpus_e4352_witness_test() {
    check_corpus("E4352_Witness_Test.tla");
}

#[test]
fn corpus_e4353_test() {
    check_corpus("E4353_Test.tla");
}

#[test]
fn corpus_e4354_test() {
    check_corpus("E4354_Test.tla");
}

#[test]
fn corpus_e4355_test() {
    check_corpus("E4355_Test.tla");
}

#[test]
fn corpus_e4356_test() {
    check_corpus("E4356_Test.tla");
}

#[test]
fn corpus_e4357_test() {
    check_corpus("E4357_Test.tla");
}

#[test]
fn corpus_w4800_test() {
    check_corpus("W4800_Test.tla");
}

#[test]
fn corpus_w4801_instance_test() {
    check_corpus("W4801_Instance_Test.tla");
}

#[test]
fn corpus_w4801_test() {
    check_corpus("W4801_Test.tla");
}

#[test]
fn corpus_w4802_pre_test() {
    check_corpus("W4802_Pre_Test.tla");
}

#[test]
fn corpus_w4803_test() {
    check_corpus_parse_phase("W4803_Test.tla");
}

#[test]
fn corpus_w4804_test() {
    check_corpus_parse_phase("W4804_Test.tla");
}

#[test]
fn corpus_w4805_test() {
    check_corpus_parse_phase("W4805_Test.tla");
}

/// SemanticCorpusTests: every corpus module must analyze without errors or
/// warnings (NegativeOpTest is skipped upstream too).
#[test]
fn semantic_corpus_has_no_errors() {
    let d = dir("tests/semantic/corpus");
    let mut files: Vec<_> = std::fs::read_dir(&d)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .collect();
    files.sort();
    let mut bad = vec![];
    for f in files {
        let n = f.file_name().unwrap().to_string_lossy().to_string();
        if !n.ends_with(".tla") || n == "Semantics.tla" || n == "NegativeOpTest.tla" {
            continue;
        }
        let log = analyze_file(&f, &[]);
        if log.num_messages() > 0 {
            bad.push(format!("{}:\n{}", n, log));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
#[ignore = "Java API test: RefersTo / IsLevel assertions inspect the semantic graph through the Java API"]
fn semantic_corpus_assertions() {}

/// TestLevelChecking: `op == <expr>` in a module with a constant and a
/// variable; the level checker must accept or reject it.
#[test]
fn level_checking() {
    let cases: &[(&str, bool)] = &[
        ("\\neg c", true),
        ("c.foo", true),
        ("([]c).foo", false),
        ("[]c", true),
        ("□c", true),
        ("<>c", true),
        ("◇c", true),
        ("[]x", true),
        ("□x", true),
        ("<>x", true),
        ("◇x", true),
        ("[](x')", false),
        ("□(x')", false),
        ("<>(x')", false),
        ("◇(x')", false),
        ("[][c]_x", true),
        ("□[c]_x", true),
        ("[]<<c>>_x", false),
        ("□⟨c⟩_x", false),
        ("<><<c>>_x", true),
        ("◇⟨c⟩_x", true),
        ("<>[c]_x", false),
        ("◇[c]_x", false),
        ("c ~> c", true),
        ("x' ~> c", false),
        ("c ~> x'", false),
        ("c ↝ c", true),
        ("x' ↝ c", false),
        ("c ↝ x'", false),
        ("c -+-> c", true),
        ("x' -+-> c", false),
        ("c -+-> x'", false),
        ("c ⇸ c", true),
        ("x' ⇸ c", false),
        ("c ⇸ x'", false),
        ("c /\\ c", true),
        ("c ∧ c", true),
        ("x /\\ c", true),
        ("x ∧ c", true),
        ("[]c /\\ c", true),
        ("□c ∧ c", true),
        ("c /\\ x'", true),
        ("c ∧ x'", true),
        ("[]c /\\ x'", false),
        ("□c ∧ x'", false),
        ("∀ v ∈ c  : v", true),
        ("∃ v ∈ x  : v", true),
        ("∀ v ∈ x' : v", true),
        ("∃ v ∈ x  : □v", true),
        ("∀ v ∈ x' : □v", false),
        ("∃ v ∈ □x : v", false),
    ];
    let base = std::env::temp_dir().join(format!("tla_front_levelcheck_{}", std::process::id()));
    let mut bad = vec![];
    for (i, (e, expected)) in cases.iter().enumerate() {
        let d = base.join(i.to_string());
        std::fs::create_dir_all(&d).unwrap();
        let f = d.join("Test.tla");
        std::fs::write(
            &f,
            format!(
                "---- MODULE Test ----\nCONSTANT c\nVARIABLE x\nop == {}\n====",
                e
            ),
        )
        .unwrap();
        let log = analyze_file(&f, &[]);
        if log.is_success() != *expected {
            bad.push(format!("{} (expected {}):\n{}", e, expected, log));
        }
    }
    let _ = std::fs::remove_dir_all(&base);
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
#[ignore = "Java API test: TestSubexpressionSelectors inspects the resolved nodes through the Java API"]
fn subexpression_selectors() {}

#[test]
#[ignore = "Java API test: TestInstanceNode / NestedModuleInstanceTest inspect InstanceNode objects"]
fn instance_nodes() {}

fn sany(rel: &str) -> Errors {
    analyze_file(&dir("../tlc/tests/test-model").join(rel), &[])
}

fn has_msg(log: &Errors, s: &str) -> bool {
    log.messages().iter().any(|m| m.to_string().contains(s))
}

#[test]
fn github723() {
    let log = sany("sany/Github723.tla");
    assert!(
        has_msg(
            &log,
            "An operator must be substituted for symbol 'C', and it must have arity 1."
        ),
        "{}",
        log
    );
}

#[test]
fn recursive_def_decl_mismatch() {
    let log = sany("sany/RecursiveDefDeclMismatch.tla");
    assert!(
        has_msg(
            &log,
            "Definition of CountDown has different arity than its RECURSIVE declaration."
        ),
        "{}",
        log
    );
    assert!(
        has_msg(&log, "The operator CountDown requires 2 arguments."),
        "{}",
        log
    );
}

#[test]
fn illegal_operator() {
    let log = sany("IllegalOperatorTest.tla");
    assert_eq!(log.num_errors(), 1, "{}", log);
    assert!(log.to_string().contains("*** Errors: 1\n"));
    assert!(
        has_msg(
            &log,
            "line 3, col 10 to line 3, col 10 of module IllegalOperatorTest"
        ),
        "{}",
        log
    );
    assert!(
        has_msg(
            &log,
            "Argument number 1 to operator 'D' \nshould be a 1-parameter operator."
        ),
        "{}",
        log
    );
}

#[test]
fn etest5_unknown_instance_operator() {
    let log = sany("suite/etest5.tla");
    assert!(
        has_msg(&log, "line 13, col 15 to line 13, col 20 of module etest5"),
        "{}",
        log
    );
    assert!(has_msg(&log, "Unknown operator: `M!Init'."), "{}", log);
}

#[test]
fn github429_no_crash() {
    let _ = sany("Github429.tla");
}

// ---------------------------------------------------------------- TestErrors

#[test]
fn errors_warning_messages() {
    let mut log = Errors::new();
    log.add(
        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
        Some("L1"),
        "This is a test warning message",
    );
    log.add(
        code::INSTANCED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
        Some("L2"),
        "This is another test warning message",
    );
    log.add(
        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
        None,
        "This is yet another test warning message",
    );
    let expected = vec![
        "L1\n\nThis is a test warning message".to_string(),
        "L2\n\nThis is another test warning message".to_string(),
        "Unknown location\n\nThis is yet another test warning message".to_string(),
    ];
    assert_eq!(log.warnings(), expected);
    assert!(!log.is_failure());
    assert!(log.is_success());
    assert_eq!(log.num_messages(), 3);
    assert_eq!(log.num_errors(), 0);
    assert!(log.errors().is_empty());
    let s = log.to_string();
    for e in &expected {
        assert!(s.contains(e.as_str()));
    }
}

#[test]
fn errors_error_messages() {
    let mut log = Errors::new();
    log.add(
        code::INTERNAL_ERROR,
        Some("L1"),
        "This is a test error message",
    );
    log.add(
        code::INTERNAL_ERROR,
        Some("L2"),
        "This is another test error message",
    );
    log.add(
        code::INTERNAL_ERROR,
        None,
        "This is yet another test error message",
    );
    assert_eq!(log.errors().len(), 3);
    assert!(log.is_failure());
    assert_eq!(log.num_errors(), 3);
    assert!(log.warnings().is_empty());
    assert!(log.to_string().starts_with("*** Errors: 3\n\n"));
}

#[test]
fn errors_mixed_levels() {
    let mut log = Errors::new();
    log.add(
        code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
        Some("L1"),
        "w",
    );
    log.add(code::INTERNAL_ERROR, Some("L2"), "e");
    assert_eq!(log.warnings(), vec!["L1\n\nw".to_string()]);
    assert_eq!(log.errors(), vec!["L2\n\ne".to_string()]);
    assert!(log.is_failure());
    assert_eq!(log.num_messages(), 2);
    assert_eq!(log.num_errors(), 1);
}

#[test]
fn errors_duplicates_ignored() {
    let mut log = Errors::new();
    for _ in 0..3 {
        log.add(
            code::EXTENDED_MODULES_SYMBOL_UNIFICATION_AMBIGUITY,
            Some("L1"),
            "w",
        );
        log.add(code::INTERNAL_ERROR, Some("L2"), "e");
    }
    assert_eq!(log.num_messages(), 2);
    assert_eq!(log.num_errors(), 1);
}

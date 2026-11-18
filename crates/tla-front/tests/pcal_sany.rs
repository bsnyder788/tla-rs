//! Ports of the PlusCal tests that run SANY on a spec with a PlusCal
//! algorithm: `test/pcal/DivergenceTest.java` (SANY's PlusCal translation
//! checks, warnings 4803-4805 of `SpecObj.validateParseUnit`) and
//! `test/pcal/OptionalSemicolonTest.java` (translate with `pcal.trans`, then
//! parse the result with SANY). They live in tla-front's tests because
//! tla-front depends on the pcal crate.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

/// `System.currentTimeMillis()`, made unique within the test process.
fn current_time_millis() -> String {
    static N: AtomicU32 = AtomicU32::new(0);
    let ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis();
    format!("{}{}", ms, N.fetch_add(1, Ordering::SeqCst))
}

/// A temporary directory removed when dropped.
struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `PCalTest.writeFile(tmpdir/filename, content)`: writes `filename.tla`
/// and returns its absolute path.
fn write_file(filename: &str, content: &str) -> (String, TempDir) {
    let d = std::env::temp_dir().join(format!(
        "tla-front-pcal-{}-{}",
        std::process::id(),
        filename
    ));
    std::fs::create_dir_all(&d).unwrap();
    let p = d.join(format!("{}.tla", filename));
    std::fs::write(&p, content).unwrap();
    (p.display().to_string(), TempDir(d))
}

/// `SANY.SANYmain(new String[] { path })` with `ToolIO.out` and
/// `ToolIO.err` captured in one `TestPrintStream`.
fn sany_main(path: &str) -> String {
    let mut out: Vec<u8> = vec![];
    let mut err: Vec<u8> = vec![];
    let r = tla_front::sany::sany_main0(&[path.to_string()], &mut out, &mut err);
    out.extend(err);
    let out = String::from_utf8(out).unwrap();
    assert!(r.is_ok(), "{:?}\n{}", r, out);
    out
}

// --------------------------------------------------------------- DivergenceTest

/// The translation of the algorithm `skip;` (shared by several tests).
const TRANSLATION_BODY: &str = concat!(
    "VARIABLE pc\n",
    "\n",
    "vars == << pc >>\n",
    "\n",
    "Init == /\\ pc = \"Lbl_1\"\n",
    "\n",
    "Lbl_1 == /\\ pc = \"Lbl_1\"\n",
    "         /\\ TRUE\n",
    "         /\\ pc' = \"Done\"\n",
    "\n",
    "(* Allow infinite stuttering to prevent deadlock on termination. *)\n",
    "Terminating == pc = \"Done\" /\\ UNCHANGED vars\n",
    "\n",
);

fn spec(filename: &str, algorithm: &str, begin_translation: &str, rest: &str) -> String {
    format!(
        "---- MODULE {} ----\n\n(*\n{}end algorithm; *)\n{}{}",
        filename, algorithm, begin_translation, rest
    )
}

/// The translation with `Next == Lbl_1 \/ Terminating` (unchanged).
fn full_translation() -> String {
    format!(
        "{}Next == Lbl_1\n           \\/ Terminating\n\nSpec == Init /\\ [][Next]_vars\n\nTermination == <>(pc = \"Done\")\n\n\\* END TRANSLATION\n\n=========================",
        TRANSLATION_BODY
    )
}

/// The translation with `Next == Lbl_1` (the TLA+ translation diverged).
fn diverged_translation() -> String {
    format!(
        "{}Next == Lbl_1\n\nSpec == Init /\\ [][Next]_vars\n\nTermination == <>(pc = \"Done\")\n\n\\* END TRANSLATION\n\n=========================",
        TRANSLATION_BODY
    )
}

fn changed_pcal(filename: &str) -> String {
    format!(
        "The PlusCal algorithm in module {} has changed since its last translation.",
        filename
    )
}

/// Java: `pcal.DivergenceTest#divergenceTest00`
#[test]
fn divergence_test00() {
    let filename = format!("divergenceTest001{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  skip;\n",
            "\\* BEGIN TRANSLATION\n",
            &full_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(
        !out.contains(&format!("!! WARNING {}", filename)),
        "{}",
        out
    );
}

/// Java: `pcal.DivergenceTest#divergenceTest01`
#[test]
fn divergence_test01() {
    let filename = format!("divergenceTest01{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  skip;\n",
            "\\* BEGIN TRANSLATION (chksum(PCal) \\in STRING /\\ chksum(TLA+) \\in STRING)\n",
            &full_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(
        !out.contains(&format!("!! WARNING {}", filename)),
        "{}",
        out
    );
}

/// Divergence because "fair" was added after the translation.
/// Java: `pcal.DivergenceTest#divergenceTest01fair`
#[test]
fn divergence_test01fair() {
    let filename = format!("divergenceTest01{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--fair algorithm a\nbegin\n  skip;\n",
            "\\* BEGIN TRANSLATION (checksum(PlusCal) = \"4860ac97\" /\\ chksum(TLA+) \\in STRING)\n",
            "\\* END TRANSLATION\n\n=========================",
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(out.contains(&changed_pcal(&filename)), "{}", out);
}

/// Divergence because "fair" was removed after the translation.
/// Java: `pcal.DivergenceTest#divergenceTest01unfair`
#[test]
fn divergence_test01unfair() {
    let filename = format!("divergenceTest01{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  skip;\n",
            "\\* BEGIN TRANSLATION (checksum(PlusCal) = \"7c28162a\" /\\ chksum(TLA+) \\in STRING)\n",
            "\\* END TRANSLATION\n\n=========================",
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(out.contains(&changed_pcal(&filename)), "{}", out);
}

/// Divergence because the indentation was changed after the translation.
/// Java: `pcal.DivergenceTest#divergenceTestIndentation`
#[test]
fn divergence_test_indentation() {
    let filename = format!("divergenceTest01{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nvariable f;begin\n  f := /\\ TRUE\n    /\\ TRUE;\n",
            "\\* BEGIN TRANSLATION (checksum(PlusCal) = \"996afab0\" /\\ chksum(TLA+) \\in STRING)\n",
            "\\* END TRANSLATION\n\n=========================",
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(out.contains(&changed_pcal(&filename)), "{}", out);
}

/// The PlusCal algorithm diverged.
/// Java: `pcal.DivergenceTest#divergenceTest02`
#[test]
fn divergence_test02() {
    let filename = format!("divergenceTest02{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  print \"msg\";\n",
            "\\* BEGIN TRANSLATION (chksum(PCal) = \"4860ac97\" /\\ chksum(TLA+) = \"af3d9146\")\n",
            &full_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(out.contains(&changed_pcal(&filename)), "{}", out);
}

/// The TLA+ translation diverged.
/// Java: `pcal.DivergenceTest#divergenceTest03`
#[test]
fn divergence_test03() {
    let filename = format!("divergenceTest03{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  skip;\n",
            "\\* BEGIN TRANSLATION (checksum(PlusCal) = \"4860ac97\" /\\ ChkSum(tla+) = \"af3d9146\")\n",
            &diverged_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(
        out.contains(&format!(
            "The TLA+ translation in module {} has changed since its last translation.",
            filename
        )),
        "{}",
        out
    );
}

/// Both the PlusCal algorithm and the TLA+ translation diverged.
/// Java: `pcal.DivergenceTest#divergenceTest04`
#[test]
fn divergence_test04() {
    let filename = format!("divergenceTest04{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  print \"msg\";\n",
            "\\* BEGIN TRANSLATION   (checksum(PlusCal) = \"4860ac97\" /\\ ChkSum(tla+) = \"af3d9146\")  \n",
            &diverged_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(
        out.contains(&format!(
            "Both the PlusCal algorithm and its TLA+ translation in module {} have changed since the last translation.",
            filename
        )),
        "{}",
        out
    );
}

/// Both diverged, but the checksums are disabled (`\in STRING`).
/// Java: `pcal.DivergenceTest#divergenceTest05`
#[test]
fn divergence_test05() {
    let filename = format!("divergenceTest04{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &spec(
            &filename,
            "--algorithm a\nbegin\n  print \"msg\";\n",
            "\\* BEGIN TRANSLATION   (checksum(PlusCal) \\in  STRING /\\ ChkSum(tla+) \\in STRING)  \n",
            &diverged_translation(),
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(!out.contains("!! WARNING:"), "{}", out);
}

/// No translation at all.
/// Java: `pcal.DivergenceTest#divergenceTest06`
#[test]
fn divergence_test06() {
    let filename = format!("divergenceTest05{}", current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &format!(
            "---- MODULE {} ----\n\n(*\n--algorithm a\nbegin\n  skip;\nend algorithm; *)\n\n=========================",
            filename
        ),
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
    assert!(
        !out.contains(&format!("!! WARNING {}", filename)),
        "{}",
        out
    );
}

// ------------------------------------------------------ OptionalSemicolonTest

/// A PlusCal User's Manual P-Syntax: "[...] the final semicolon [or comma]
/// is optional in the p-syntax." Translates the spec, then parses the
/// result with SANY.
fn optional_semicolon(prefix: &str, variables: &str, process: &str) {
    let filename = format!("{}{}", prefix, current_time_millis());
    let (path, _d) = write_file(
        &filename,
        &format!(
            "---- MODULE {} ----\n(*\n--algorithm algo\n{}\n{}\nbegin\nL:\n    skip\nend process\n\nend algorithm *)\n====",
            filename, variables, process
        ),
    );
    let r = pcal::run_tool(&["-nocfg".to_string(), path.clone()]);
    assert_eq!(
        pcal::STATUS_EXIT_WITHOUT_ERROR,
        r.status,
        "{:?}",
        r.messages
    );
    let out = sany_main(&path);
    assert!(
        out.contains(&format!("Semantic processing of module {}", filename)),
        "{}",
        out
    );
}

/// Java: `pcal.OptionalSemicolonTest#noOptionalSemiColonVariableList1`
#[test]
fn no_optional_semi_colon_variable_list1() {
    // no optional semicolon; notice the "fair" statement
    optional_semicolon(
        "MissingSemiColonVariableListTest1",
        "variables foo = 0",
        "fair process bug = 0",
    );
}

/// Java: `pcal.OptionalSemicolonTest#noOptionalSemiColonVariableList2`
#[test]
fn no_optional_semi_colon_variable_list2() {
    // optional semicolon
    optional_semicolon(
        "MissingSemiColonVariableListTest2",
        "variables foo = 0 ;",
        "fair process bug = 0",
    );
}

/// Java: `pcal.OptionalSemicolonTest#noOptionalSemiColonVariableList3`
#[test]
fn no_optional_semi_colon_variable_list3() {
    // optional semicolon, no "fair"
    optional_semicolon(
        "MissingSemiColonVariableListTest3",
        "variables foo = 0 ;",
        "process bug = 0",
    );
}

/// Java: `pcal.OptionalSemicolonTest#noOptionalSemiColonVariableList4`
#[test]
fn no_optional_semi_colon_variable_list4() {
    // no optional semicolon, no "fair"
    optional_semicolon(
        "MissingSemiColonVariableListTest4",
        "variables foo = 0",
        "process bug = 0",
    );
}

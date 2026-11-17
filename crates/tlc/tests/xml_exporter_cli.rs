//! `tlc XMLExporter` / `tlc tla2sany.xml.XMLExporter`: the command-line entry
//! point of SANY's XML exporter (`java tla2sany.xml.XMLExporter`). The
//! exporter itself is tested in `crates/tla-front/tests/xml_exporter.rs`.

use std::path::Path;
use std::process::Command;

fn tlc(args: &[&str], cwd: &Path) -> (i32, Vec<u8>, Vec<u8>) {
    let o = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("run tlc");
    (o.status.code().unwrap_or(-1), o.stdout, o.stderr)
}

fn test_model() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/test-model")
}

#[test]
fn xml_exporter_help() {
    let (code, out, err) = tlc(&["XMLExporter", "-help"], &test_model());
    assert_eq!(code, 0);
    assert_eq!(String::from_utf8(out).unwrap(), tla_front::xml::usage());
    assert!(err.is_empty());
}

#[test]
fn xml_exporter_usage_error() {
    let (code, out, err) = tlc(&["tla2sany.xml.XMLExporter"], &test_model());
    assert_eq!(code, 1);
    assert!(out.is_empty());
    let err = String::from_utf8(err).unwrap();
    assert!(err.starts_with("ERROR: at least one .tla file must be given\n"));
    assert!(err.ends_with(&tla_front::xml::usage()));
}

#[test]
fn xml_exporter_exports_spec() {
    let (code, out, err) = tlc(&["XMLExporter", "-t", "DieHard.tla"], &test_model());
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&err));
    let mut lib_out = vec![];
    let lib_code = tla_front::xml::run(
        &[
            "-t".to_string(),
            test_model().join("DieHard.tla").display().to_string(),
        ],
        &mut lib_out,
        &mut vec![],
    );
    assert_eq!(lib_code, 0);
    assert_eq!(out, lib_out);
    assert!(String::from_utf8(out)
        .unwrap()
        .starts_with("<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?><modules><RootModule>DieHard</RootModule>"));
}

#[test]
fn xml_exporter_parse_failure() {
    let (code, out, err) = tlc(
        &["XMLExporter", "ThisModuleDoesNotExist.tla"],
        &test_model(),
    );
    assert_eq!(code, 2);
    assert!(out.is_empty());
    assert!(String::from_utf8(err)
        .unwrap()
        .ends_with("ERROR: Failed to parse module.\n"));
}

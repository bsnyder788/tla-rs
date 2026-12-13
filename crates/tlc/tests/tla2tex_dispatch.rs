//! `tlc tla2tex.TLA ...` / `tlc tla2tex.TeX ...` run the TLATeX port
//! (crates/tla2tex), like `java -cp tla2tools.jar tla2tex.TLA`.  The
//! byte-for-byte checks against Java live in crates/tla2tex/tests; this
//! only checks the dispatch from the `tlc` binary.

use std::process::Command;

#[test]
fn tlc_dispatches_tla2tex_tla() {
    let tmp = std::env::temp_dir().join(format!("tlc-tla2tex-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tla2tex/tests/fixtures/default_pcal_psyntax");
    std::fs::copy(fixture.join("input/Euclid.tla"), tmp.join("Euclid.tla")).unwrap();
    let fake = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../scripts/tla2tex_fake_latex.sh")
        .canonicalize()
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(["tla2tex.TLA", "-latexCommand"])
        .arg(&fake)
        .arg("Euclid.tla")
        .current_dir(&tmp)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("tla2tex.TLA Version 1.0 created  12 Apr 2013\n"));
    assert!(stdout.contains("TLATeX dvi output written on Euclid.dvi."));
    let got = std::fs::read(tmp.join("Euclid.tex")).unwrap();
    let want = std::fs::read(fixture.join("expected/Euclid.tex")).unwrap();
    assert!(got == want, "Euclid.tex differs from Java's");
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn tlc_dispatches_tla2tex_tex_help() {
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .args(["tla2tex.TeX", "-help"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let want = include_str!("../../tla2tex/resources/texhelp.txt");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let body: String = stdout.lines().skip(1).map(|l| format!("{}\n", l)).collect();
    let want: String = want.lines().map(|l| format!("{}\n", l)).collect();
    assert_eq!(body, want);
}

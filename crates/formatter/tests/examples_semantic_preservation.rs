//! Hand port of `test/formatter/TlaPlusExamplesSemanticPreservationTest.java`:
//! format every .tla file of a clone of the tlaplus/Examples repository
//! (`TLAPLUS_EXAMPLES_PATH`, optionally filtered by `TLAPLUS_EXAMPLES_FILTER`)
//! and check that the formatted output parses to the same syntax tree. Like
//! in Java (where Ant's build excludes the class) it is skipped when the path
//! is not configured; Java runs one parameterized test per file, here one
//! test checks all files and reports the failures together.
use formatter::compare::compare_trees;
use formatter::{FormatConfig, TlaPlusFormatter};
use std::path::{Path, PathBuf};

fn walk(dir: &Path, base: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, base, out);
        } else if p.extension().map_or(false, |x| x == "tla") {
            // Exclude dependency directories (e.g. deps/tlapm, deps/apalache)
            if !p
                .strip_prefix(base)
                .map_or(false, |r| r.starts_with("deps"))
            {
                out.push(p);
            }
        }
    }
}

/// `filenameMatchesModule`: the first `----\s*MODULE\s+(\w+)` names the file.
fn filename_matches_module(p: &Path) -> bool {
    let base = p
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let Ok(text) = std::fs::read_to_string(p) else {
        return true;
    };
    for line in text.lines() {
        if let Some(i) = line.find("----") {
            let rest = line[i + 4..].trim_start();
            if let Some(r) = rest.strip_prefix("MODULE") {
                if r.starts_with(char::is_whitespace) {
                    let name: String = r
                        .trim_start()
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    if !name.is_empty() {
                        return base == name;
                    }
                }
            }
        }
    }
    true
}

/// Java: `formatter.TlaPlusExamplesSemanticPreservationTest#testSemanticPreservation`
#[test]
fn test_semantic_preservation() {
    let Some(path) = std::env::var("TLAPLUS_EXAMPLES_PATH")
        .ok()
        .filter(|p| !p.is_empty())
    else {
        eprintln!("(skipped – examples path not configured)");
        return;
    };
    let base = PathBuf::from(&path);
    assert!(
        base.is_dir(),
        "tlaplus/Examples path does not exist or is not a directory: {}",
        path
    );
    let filter = std::env::var("TLAPLUS_EXAMPLES_FILTER").unwrap_or_default();
    let mut files = vec![];
    walk(&base, &base, &mut files);
    files.retain(|p| filter.is_empty() || p.display().to_string().contains(&filter));
    files.retain(|p| filename_matches_module(p));
    files.sort();
    assert!(!files.is_empty(), "No .tla files found in: {}", path);
    println!("Found {} .tla files to test", files.len());
    let (mut passed, mut skipped, mut failed) = (0, 0, vec![]);
    for f in &files {
        let original = match TlaPlusFormatter::from_file(f, &FormatConfig::default(), true) {
            Ok(o) => o,
            Err(_) => {
                skipped += 1;
                continue;
            }
        };
        // Re-parse the formatted output next to the spec's sibling modules.
        let dir = std::env::temp_dir().join(format!(
            "fmt-examples-{}-{}",
            std::process::id(),
            passed + skipped + failed.len()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        if let Some(parent) = f.parent() {
            for e in std::fs::read_dir(parent).into_iter().flatten().flatten() {
                if e.path().extension().map_or(false, |x| x == "tla") {
                    let _ = std::fs::copy(e.path(), dir.join(e.file_name()));
                }
            }
        }
        let copy = dir.join(f.file_name().unwrap());
        std::fs::write(&copy, original.output()).unwrap();
        let formatted = TlaPlusFormatter::from_file(&copy, &FormatConfig::default(), true);
        let _ = std::fs::remove_dir_all(&dir);
        match formatted {
            Err(e) if e.message().contains("Cannot find source file for module") => skipped += 1,
            Err(_) => failed.push(format!("{} (formatted output parse error)", f.display())),
            Ok(r) => {
                let res = compare_trees(&original.root, &r.root);
                if res.is_match() {
                    passed += 1;
                } else {
                    failed.push(format!(
                        "{} (AST mismatch: {})",
                        f.display(),
                        res.format_diagnostic()
                    ));
                }
            }
        }
    }
    println!(
        "Passed:  {}\nSkipped: {}\nFailed:  {}",
        passed,
        skipped,
        failed.len()
    );
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

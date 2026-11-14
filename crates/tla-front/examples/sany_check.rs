//! Run the opt-in semantic analysis on files (or every .tla under a directory)
//! and print SANY-style error reports.
use std::path::{Path, PathBuf};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().map(|x| x == "tla").unwrap_or(false) {
            out.push(p);
        }
    }
}

fn main() {
    let mut files = vec![];
    for a in std::env::args().skip(1) {
        let p = PathBuf::from(a);
        if p.is_dir() {
            walk(&p, &mut files);
        } else {
            files.push(p);
        }
    }
    files.sort();
    let (mut ok, mut bad) = (0, 0);
    for f in &files {
        let errs = tla_front::semantic::analyze_file(f, &[]);
        if errs.num_messages() == 0 {
            ok += 1;
        } else {
            bad += 1;
            let codes: Vec<String> = errs.messages().iter().map(|m| m.code.to_string()).collect();
            println!("== {} [{}]", f.display(), codes.join(","));
            for m in errs.messages().iter().take(10000) {
                println!("   {} | {}", m.location, m.message.replace('\n', " "));
            }
        }
    }
    println!("clean={} with_messages={}", ok, bad);
}

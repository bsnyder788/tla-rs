//! Parse every .tla file under a directory and report failures.
use std::path::Path;

fn walk(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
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
    let dir = std::env::args().nth(1).expect("dir");
    let mut files = vec![];
    walk(Path::new(&dir), &mut files);
    files.sort();
    let (mut ok, mut bad) = (0, 0);
    for f in &files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(_) => continue,
        };
        match tla_front::parse_source(&src, &f.display().to_string()) {
            Ok(_) => ok += 1,
            Err(e) => {
                bad += 1;
                println!("FAIL {}", e);
            }
        }
    }
    println!("ok={} fail={}", ok, bad);
}

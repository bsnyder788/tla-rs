//! Record the git commit the crate is built from (`tlc::VERSION`).
//!
//! Best effort: a build outside a git checkout (a source archive) uses
//! `TLA_RS_COMMIT` if set, else no commit.

use std::path::Path;
use std::process::Command;

fn git(dir: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git").arg("-C").arg(dir).args(args).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8(out.stdout).ok()?.trim().to_string();
    (!s.is_empty()).then_some(s)
}

fn main() {
    let dir = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    println!("cargo:rerun-if-env-changed=TLA_RS_COMMIT");
    let commit = std::env::var("TLA_RS_COMMIT")
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| git(&dir, &["rev-parse", "--short=7", "HEAD"]));
    // Rebuild when HEAD moves (a checkout, or a commit on the current branch).
    if let Some(git_dir) = git(&dir, &["rev-parse", "--absolute-git-dir"]) {
        let git_dir = Path::new(&git_dir);
        println!("cargo:rerun-if-changed={}", git_dir.join("HEAD").display());
        if let Some(r) = git(&dir, &["symbolic-ref", "-q", "HEAD"]) {
            let p = git_dir.join(&r);
            if p.exists() {
                println!("cargo:rerun-if-changed={}", p.display());
            }
            println!("cargo:rerun-if-changed={}", git_dir.join("packed-refs").display());
        }
    }
    let pkg = std::env::var("CARGO_PKG_VERSION").unwrap();
    let version = match &commit {
        Some(c) => format!("{pkg} ({c})"),
        None => pkg,
    };
    println!("cargo:rustc-env=TLA_RS_COMMIT={}", commit.unwrap_or_default());
    println!("cargo:rustc-env=TLA_RS_VERSION={version}");
}

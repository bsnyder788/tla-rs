//! The port gives every string Java's `UniqueString` token (they order
//! strings and record fields, and are the fingerprints of model values).
//!
//! Each `tests/intern/<name>.tokens` file is the sequence of strings Java TLC
//! interned (`token<TAB>string`) in one run, recorded with
//! `scripts/intern_tokens.py record` (an instrumented `util.InternTable`);
//! its header gives the run's directory (relative to the repository root)
//! and arguments. The test runs the port the same way with `TLA_INTERN_LOG`
//! and compares the sequences, modulo what is unspecified or volatile in
//! Java (see `normalize` and `volatile`, which mirror the script).
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match it.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some(o) => out.push(o),
            None => out.push('\\'),
        }
    }
    out
}

fn read_log(text: &str) -> Vec<(u32, String)> {
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| {
            let (tok, s) = l.split_once('\t').unwrap_or((l, ""));
            // `-Dintern.trace` appends the stack after another tab.
            let s = s.split('\t').next().unwrap_or("");
            (tok.parse().expect("token"), unescape(s))
        })
        .collect()
}

/// Strings whose value differs between runs (or between Java and the port)
/// and that are compared by token only.
fn volatile(s: &str) -> bool {
    // What `record` writes for any of the following.
    if s == "<volatile>" {
        return true;
    }
    let digits = |t: &str| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit());
    // Seeds and fingerprints (TLCGet("config")).
    let num = s.strip_prefix('-').unwrap_or(s);
    if num.len() >= 12 && digits(num) {
        return true;
    }
    // TLCGet("config").install: the jar or the executable.
    if s.ends_with("tla2tools.jar") {
        return true;
    }
    if s.starts_with('/') && s.rsplit('/').next().is_some_and(|f| f.starts_with("tlc")) {
        return true;
    }
    // Standard modules extracted from the jar (`/tmp/tlc-NNN/...`).
    if s.starts_with('/')
        && s.split('/')
            .any(|c| c.strip_prefix("tlc-").is_some_and(digits))
    {
        return true;
    }
    // POSSIBLE's generated module and operators (named after the time).
    if let Some(rest) = s.strip_prefix("_Possible") {
        let ok = rest.starts_with("Module_") || rest.starts_with("AC_") || rest.starts_with("PC_");
        if ok && rest.rsplit('_').next().is_some_and(digits) {
            return true;
        }
    }
    false
}

/// Sort the runs of strings whose order in Java is unspecified: the method
/// names `SpecProcessor.processModuleOverrides` interns (in
/// `Class.getDeclaredMethods()` order) and the names `I!d`
/// `processModuleDefinition` interns (in the iteration order of a
/// `Hashtable`).
fn normalize(log: Vec<(u32, String)>) -> Vec<(u32, String)> {
    let names: std::collections::HashSet<&str> = tla_front::intern_java::MODULE_OVERRIDES
        .iter()
        .flat_map(|(_, ns)| ns.iter().copied())
        .collect();
    let kind = |s: &str| {
        if names.contains(s) {
            1
        } else if s.contains('!') {
            2
        } else {
            0
        }
    };
    let mut out = Vec::with_capacity(log.len());
    let mut i = 0;
    while i < log.len() {
        let k = kind(&log[i].1);
        let mut j = i + 1;
        if k != 0 {
            while j < log.len() && kind(&log[j].1) == k {
                j += 1;
            }
        }
        let mut run: Vec<String> = log[i..j].iter().map(|x| x.1.clone()).collect();
        run.sort();
        for (n, s) in run.into_iter().enumerate() {
            out.push((log[i + n].0, s));
        }
        i = j;
    }
    out
}

fn check(name: &str) {
    let path = root()
        .join("crates/tlc/tests/intern")
        .join(format!("{name}.tokens"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let header = |key: &str| {
        text.lines()
            .find_map(|l| l.strip_prefix(&format!("# {key}: ")))
            .unwrap_or_else(|| panic!("{name}: no `# {key}:` line"))
            .to_string()
    };
    let cwd = root().join(header("cwd"));
    let args: Vec<String> = header("args")
        .split_whitespace()
        .map(String::from)
        .collect();
    let tmp = std::env::temp_dir().join(format!("tla-rs-intern-{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let log = tmp.join("rust.log");
    let out = Command::new(env!("CARGO_BIN_EXE_tlc"))
        .arg("-metadir")
        .arg(tmp.join("meta"))
        .args(&args)
        .current_dir(&cwd)
        .env("TLA_INTERN_LOG", &log)
        .env_remove("TLA_INTERN_ALL")
        .output()
        .expect("run tlc");
    let rust = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&tmp);
    let java = normalize(read_log(&text));
    let rust = normalize(read_log(&rust));
    let same = |a: &(u32, String), b: &(u32, String)| {
        a.0 == b.0 && (a.1 == b.1 || (volatile(&a.1) && volatile(&b.1)))
    };
    let first = (0..java.len().max(rust.len())).find(|&i| match (java.get(i), rust.get(i)) {
        (Some(a), Some(b)) => !same(a, b),
        _ => true,
    });
    if let Some(i) = first {
        let show = |v: &[(u32, String)], k: usize| {
            v.get(k)
                .map_or("<end>".to_string(), |(t, s)| format!("{t} {s:?}"))
        };
        let ctx: Vec<String> = (i.saturating_sub(3)..i + 4)
            .map(|k| {
                format!(
                    "{}{:<50} | {}",
                    if k == i { "!! " } else { "   " },
                    show(&java, k),
                    show(&rust, k)
                )
            })
            .collect();
        panic!(
            "{name}: the port's tokens differ from Java's at entry {i} (java | rust):\n{}\n\ntlc output:\n{}",
            ctx.join("\n"),
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

/// A spec without model values or strings: the strings of SANY's and TLC's
/// startup and the token images of the parse.
#[test]
fn simple() {
    check("simple");
}

/// The model values of a configuration come first (`ModelConfig.parse` runs
/// before SANY); their tokens are their fingerprints, which decide the
/// order in which SpanTree's states are explored.
#[test]
fn spantree() {
    check("spantree");
}

/// Standard modules (with Java overrides), `INSTANCE ... WITH`, string
/// literals, `TLCModelValue` and a configuration model value.
#[test]
fn modules() {
    check("modules");
}

/// An invariant violation with ALIAS, SYMMETRY and TLCGet: the strings of the
/// error trace (`CounterExample`, `RecordValue.PrintTLCState`).
#[test]
fn violation() {
    check("violation");
}

/// Simulation (`Simulator.createConfig`), with a string in the configuration.
#[test]
fn simulate() {
    check("simulate");
}

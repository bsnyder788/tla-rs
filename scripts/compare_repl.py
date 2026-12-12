#!/usr/bin/env python3
"""Compare the Rust TLA+ REPL (`tlc tlc2.REPL`) and PrettyPrint entry point
(`tlc tlc2.pprint.PrettyPrint`) with Java's (tla2tools.jar).

REPL sessions: every `<name>.in` in crates/tlc/tests/expected/repl is piped
into both REPLs (stdin is not a terminal: jline's dumb terminal) with a fresh
home directory (Java: -Duser.home, Rust: HOME) whose ~/.tlaplus/history.repl
is a copy of `<name>.history` if present. stdout must be identical except for
the "TLC2 Version" line; the resulting history files must be identical except
for the timestamps of new entries; the last stderr line (partial-line
warning) is compared too.

PrettyPrint: the argument lists of PP_CASES are run with both; stdout, exit
code and the first stderr line must match.

--update writes Java's results as the fixtures crates/tlc/tests/repl.rs
checks: `<name>.out` (stdout), `<name>.hist` (history without timestamps),
`<name>.err` (last stderr line) and prettyprint.expected.

Usage: compare_repl.py [--java JAVA] [--jar JAR] [--tlc BIN] [--update]
Exit status 0 iff all outputs match.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REF = next((p for p in (os.path.join(ROOT, "..", "tla-rs-ref"), os.path.join(ROOT, "..", "..", "tla-rs-ref"),
                        os.path.expanduser("~/code/tla-rs-ref"))
            if os.path.isdir(p)), os.path.join(ROOT, "..", "tla-rs-ref"))
DEF_JAR = os.path.abspath(os.path.join(REF, "jar", "tla2tools.jar"))
FIXTURES = os.path.join(ROOT, "crates", "tlc", "tests", "expected", "repl")
TARGET = os.environ.get("CARGO_TARGET_DIR", os.path.join(ROOT, "target"))
DEF_TLC = os.path.join(TARGET, "release", "tlc")

VERSION = re.compile(rb"^TLC2 Version .*$", re.M)

# Argument lists of `tlc2.pprint.PrettyPrint value width [padding]`.
PP_CASES = [
    ["{1, 2, 3}", "10"],
    ["{1, 2, 3}", "5"],
    ["[a |-> 1, b |-> <<1, 2, 3>>, c |-> {\"x\", \"y\"}]", "20"],
    ["[a |-> 1, b |-> <<1, 2, 3>>, c |-> {\"x\", \"y\"}]", "20", ".. "],
    ["(1 :> 2 @@ 3 :> 4)", "8"],
    ["{{1,2},{3,4}}", "3", ">>"],
    ["<<1, 2>>xyz", "5"],
    ["SUBSET {1, 2, 3}", "6"],
    ["{1, 2", "10"],
    ["", "10"],
    ["  ", "3"],
    ["[a |-> 1, b]", "3"],
    ["(1 :> 2, 3)", "3"],
    ["{\"ab", "3"],
    ["{1, ?}", "3"],
    ["<<1>", "80"],
    ["{1, 2}", "-1"],
    ["{1, 2}", "+4"],
    ["abc"],
    [],
    ["{1}", "x"],
]


def run(cmd, stdin=None, env=None):
    p = subprocess.run(cmd, input=stdin, capture_output=True, env=env, timeout=600)
    return p.returncode, p.stdout, p.stderr


def strip_ts(hist):
    return b"".join(l.split(b":", 1)[1] + b"\n" for l in hist.splitlines())


def last_line(b):
    lines = [l for l in b.splitlines() if l.strip()]
    return lines[-1] if lines else b""


def repl_session(cmd, name, java):
    home = tempfile.mkdtemp(prefix="replhome")
    try:
        os.makedirs(os.path.join(home, ".tlaplus"))
        h = os.path.join(FIXTURES, name + ".history")
        if os.path.exists(h):
            shutil.copy(h, os.path.join(home, ".tlaplus", "history.repl"))
        env = dict(os.environ)
        if java:
            # (Java leaves its tlarepl* temporary directory behind.)
            cmd = cmd[:1] + ["-Duser.home=" + home, "-Djava.io.tmpdir=" + home] + cmd[1:]
        else:
            env["HOME"] = home
        with open(os.path.join(FIXTURES, name + ".in"), "rb") as f:
            _, out, err = run(cmd, stdin=f.read(), env=env)
        hp = os.path.join(home, ".tlaplus", "history.repl")
        hist = open(hp, "rb").read() if os.path.exists(hp) else b""
        return VERSION.sub(b"TLC2 <version>", out), strip_ts(hist), last_line(err)
    finally:
        shutil.rmtree(home, ignore_errors=True)


def pp_result(cmd, args):
    rc, out, err = run(cmd + args)
    first = err.splitlines()[0] if err else b""
    return rc, out, first


def write_pp_expected(results):
    with open(os.path.join(FIXTURES, "prettyprint.expected"), "wb") as f:
        for args, (rc, out, first) in zip(PP_CASES, results):
            f.write(b"=== args: " + "\t".join(args).encode() + b"\n")
            f.write(b"code: %d\n" % rc)
            f.write(b"stderr: " + first + b"\n")
            f.write(b"stdout: %d\n" % len(out))
            f.write(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--java", default=os.environ.get("JAVA", "java"))
    ap.add_argument("--jar", default=os.environ.get("TLA2TOOLS_JAR", DEF_JAR))
    ap.add_argument("--tlc", default=os.environ.get("RUST_TLC", DEF_TLC))
    ap.add_argument("--update", action="store_true")
    a = ap.parse_args()
    jrepl = [a.java, "-cp", a.jar, "tlc2.REPL"]
    rrepl = [a.tlc, "tlc2.REPL"]
    bad = 0
    names = sorted(f[:-3] for f in os.listdir(FIXTURES) if f.endswith(".in"))
    for name in names:
        j = repl_session(jrepl, name, True)
        r = repl_session(rrepl, name, False)
        if a.update:
            for ext, data in zip((".out", ".hist", ".err"), j):
                with open(os.path.join(FIXTURES, name + ext), "wb") as f:
                    f.write(data if ext != ".err" else data + b"\n")
        for what, x, y in zip(("stdout", "history", "stderr"), j, r):
            if x != y:
                bad += 1
                print(f"REPL {name}: {what} differs")
                import difflib
                for l in difflib.unified_diff(x.decode(errors="replace").splitlines(),
                                              y.decode(errors="replace").splitlines(),
                                              "java", "rust", lineterm="", n=1):
                    print("   ", l)
    jpp = [a.java, "-cp", a.jar, "tlc2.pprint.PrettyPrint"]
    rpp = [a.tlc, "tlc2.pprint.PrettyPrint"]
    jres = [pp_result(jpp, args) for args in PP_CASES]
    if a.update:
        write_pp_expected(jres)
    for args, jr in zip(PP_CASES, jres):
        rr = pp_result(rpp, args)
        if jr != rr:
            bad += 1
            print(f"PrettyPrint {args!r}: java {jr!r}\n    rust {rr!r}")
    print(f"{len(names)} REPL sessions, {len(PP_CASES)} PrettyPrint cases: {bad} differences")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Compare the Rust TLA+ formatter (`tlc formatter.Main`) with Java's
`formatter.Main` (tla2tools.jar).

Both are run on every .tla file (default: all of crates/tlc/tests/test-model)
from the spec's directory with the same arguments; exit code, stdout (the
formatted spec) and stderr must be identical. In stderr, the timestamps of
java.util.logging records (`Nov 18, 2026 4:24:01 AM`) and the names of the
formatter's temporary directories (`sany-verify...`, `sanyimp...`) are
normalized first.

Usage: compare_format.py [--java JAVA] [--jar JAR] [--tlc BIN] [--args="-w 40 ..."]
                         [--jobs N] [--java-cache DIR] [--diffs DIR] [files or dirs ...]
       compare_format.py --tree [files or dirs ...]
  --java-cache DIR : store/reuse Java's results there (keyed by path and arguments)
  --diffs DIR      : write a unified diff per differing file there
  --tree           : instead compare SANY's syntax trees: scripts/DumpST.java (compiled
                     against the jar) vs the `dump_st` example of crates/formatter, for
                     every file Java's SANY accepts
Exit status 0 iff all outputs match.
"""
import argparse, concurrent.futures, difflib, hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REF = next((p for p in (os.path.join(ROOT, "..", "tla-rs-ref"), os.path.join(ROOT, "..", "..", "tla-rs-ref"))
            if os.path.isdir(p)), os.path.join(ROOT, "..", "tla-rs-ref"))
DEF_JAR = os.path.abspath(os.path.join(REF, "jar", "tla2tools.jar"))
DEF_MODELS = os.path.join(ROOT, "crates", "tlc", "tests", "test-model")
TARGET = os.environ.get("CARGO_TARGET_DIR", os.path.join(ROOT, "target"))
DEF_TLC = os.path.join(TARGET, "release", "tlc")

TIMESTAMP = re.compile(rb"^[A-Z][a-z]{2} \d{1,2}, \d{4} \d{1,2}:\d{2}:\d{2} [AP]M ", re.M)
TMPDIR = re.compile(rb"/[^\s:]*?(sany-verify|sanyimp)[0-9]+")


def normalize_err(b):
    b = TIMESTAMP.sub(b"<time> ", b)
    return TMPDIR.sub(rb"<tmp>/\1", b)


def run(cmd, cwd):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=600)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, b"", b"timeout"


def java_result(spec, a):
    d, b = os.path.dirname(spec), os.path.basename(spec)
    cmd = [a.java, "-cp", a.jar, "formatter.Main"] + a.extra + [b]
    if not a.java_cache:
        return run(cmd, d)
    key = hashlib.sha1((os.path.abspath(spec) + "\0" + " ".join(a.extra)).encode()).hexdigest()
    base = os.path.join(a.java_cache, key)
    if os.path.exists(base + ".rc"):
        with open(base + ".rc") as f:
            rc = int(f.read())
        with open(base + ".out", "rb") as f:
            out = f.read()
        with open(base + ".err", "rb") as f:
            err = f.read()
        return rc, out, err
    rc, out, err = run(cmd, d)
    with open(base + ".out", "wb") as f:
        f.write(out)
    with open(base + ".err", "wb") as f:
        f.write(err)
    with open(base + ".rc", "w") as f:
        f.write(str(rc))
    return rc, out, err


def one(spec, a):
    d, b = os.path.dirname(spec), os.path.basename(spec)
    j = java_result(spec, a)
    r = run([a.tlc, "formatter.Main"] + a.extra + [b], d)
    problems = []
    if j[0] != r[0]:
        problems.append("exit code java=%d rust=%d" % (j[0], r[0]))
    for what, x, y in (("stdout", j[1], r[1]), ("stderr", normalize_err(j[2]), normalize_err(r[2]))):
        if x != y:
            diff = list(difflib.unified_diff(x.decode(errors="replace").splitlines(),
                                             y.decode(errors="replace").splitlines(),
                                             "java", "rust", lineterm="", n=2))
            problems.append("%s differs:\n%s" % (what, "\n".join(diff[:60])))
            if a.diffs:
                name = os.path.relpath(spec, a.base).replace(os.sep, "_") + "." + what + ".diff"
                with open(os.path.join(a.diffs, name), "w") as f:
                    f.write("\n".join(diff) + "\n")
    return spec, j[0], problems


def split_dump(text):
    res, cur, buf = {}, None, []
    for line in text.splitlines(keepends=True):
        if line.startswith("=== "):
            if cur:
                res[cur] = "".join(buf)
            cur, buf = line[4:].strip(), []
        else:
            buf.append(line)
    if cur:
        res[cur] = "".join(buf)
    return res


def compare_trees(a, specs):
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["javac", "-nowarn", "-cp", a.jar, "-d", tmp, os.path.join(HERE, "DumpST.java")], check=True)
        java = subprocess.run([a.java, "-cp", tmp + os.pathsep + a.jar, "DumpST"] + specs,
                              capture_output=True, check=True).stdout.decode("utf-8", "replace")
    subprocess.run(["cargo", "build", "--release", "-q", "-p", "tla-formatter", "--example", "dump_st"],
                   cwd=ROOT, check=True)
    rust = subprocess.run([os.path.join(TARGET, "release", "examples", "dump_st")] + specs,
                          capture_output=True, check=True).stdout.decode("utf-8", "replace")
    j, r = split_dump(java), split_dump(rust)
    same = differ = 0
    for spec in specs:
        jt = j.get(spec, "")
        if jt.startswith("ERROR"):
            continue
        if r.get(spec) == jt:
            same += 1
        else:
            differ += 1
            diff = difflib.unified_diff(jt.splitlines(), r.get(spec, "").splitlines(), "java", "rust",
                                        lineterm="", n=2)
            print("DIFF %s\n  %s" % (spec, "\n  ".join(list(diff)[:40])))
    print("%d trees: %d identical, %d differing (files SANY rejects are skipped)" % (same + differ, same, differ))
    sys.exit(1 if differ else 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--java", default=os.environ.get("JAVA", "/opt/homebrew/opt/openjdk/bin/java"))
    ap.add_argument("--jar", default=DEF_JAR)
    ap.add_argument("--tlc", default=DEF_TLC)
    ap.add_argument("--args", default="")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--java-cache")
    ap.add_argument("--diffs")
    ap.add_argument("--tree", action="store_true")
    ap.add_argument("paths", nargs="*")
    a = ap.parse_args()
    a.extra = a.args.split()
    a.tlc = os.path.abspath(a.tlc)
    if a.java_cache:
        os.makedirs(a.java_cache, exist_ok=True)
    if a.diffs:
        os.makedirs(a.diffs, exist_ok=True)
    paths = a.paths or [DEF_MODELS]
    a.base = os.path.abspath(paths[0] if os.path.isdir(paths[0]) else os.path.dirname(paths[0]))
    specs = []
    for p in paths:
        if os.path.isdir(p):
            for root, _, files in os.walk(p):
                specs += [os.path.abspath(os.path.join(root, f)) for f in files if f.endswith(".tla")]
        else:
            specs.append(os.path.abspath(p))
    specs.sort()
    if a.tree:
        compare_trees(a, specs)
    same = differ = 0
    formatted = failed = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for spec, jrc, problems in ex.map(lambda s: one(s, a), specs):
            if jrc == 0:
                formatted += 1
            else:
                failed += 1
            if problems:
                differ += 1
                print("DIFF %s (java exit %d)" % (os.path.relpath(spec, a.base), jrc))
                for p in problems:
                    print("  " + p.replace("\n", "\n  "))
            else:
                same += 1
    print("%d files: %d identical, %d differing; Java formatted %d, failed on %d"
          % (len(specs), same, differ, formatted, failed))
    sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()

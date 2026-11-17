#!/usr/bin/env python3
"""Compare the Rust SANY XML exporter (`tlc XMLExporter`) with Java's
`tla2sany.xml.XMLExporter`.

Both exporters are run on every .tla file (default: all of
crates/tlc/tests/test-model) from the spec's directory with the same
arguments; exit code, stdout (the XML) and stderr must be byte-identical.

Usage: compare_xml.py [--java JAVA] [--jar JAR] [--tlc BIN] [--args="-t -r ..."]
                      [--jobs N] [--java-cache DIR] [--diffs DIR] [files or dirs ...]
       compare_xml.py --write-fixtures
  --java-cache DIR : store/reuse Java's results there (keyed by path and arguments)
  --diffs DIR      : write a unified diff per differing file there
  --write-fixtures : regenerate the expected files of the Rust fixture test
                     (crates/tla-front/tests/xml/manifest.txt) with Java
Exit status 0 iff all outputs match.
"""
import argparse, concurrent.futures, difflib, hashlib, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REF = next((p for p in (os.path.join(ROOT, "..", "tla-rs-ref"), os.path.join(ROOT, "..", "..", "tla-rs-ref"))
            if os.path.isdir(p)), os.path.join(ROOT, "..", "tla-rs-ref"))
DEF_JAR = os.path.abspath(os.path.join(REF, "jar", "tla2tools.jar"))
DEF_MODELS = os.path.join(ROOT, "crates", "tlc", "tests", "test-model")
TARGET = os.environ.get("CARGO_TARGET_DIR", os.path.join(ROOT, "target"))
DEF_TLC = os.path.join(TARGET, "release", "tlc")


def run(cmd, cwd):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=600)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, b"", b"timeout"


def java_result(spec, a):
    d, b = os.path.dirname(spec), os.path.basename(spec)
    cmd = [a.java, "-cp", a.jar, "tla2sany.xml.XMLExporter"] + a.extra + [b]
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
    r = run([a.tlc, "XMLExporter"] + a.extra + [b], d)
    problems = []
    if j[0] != r[0]:
        problems.append("exit code java=%d rust=%d" % (j[0], r[0]))
    for what, x, y in (("stdout", j[1], r[1]), ("stderr", j[2], r[2])):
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


FIXTURES = os.path.join(ROOT, "crates", "tla-front", "tests", "xml")


def write_fixtures(a):
    """Java's output for each entry of the fixture manifest (exported exactly as
    the Rust test does: `-I <spec dir> [options] <absolute spec path>`, from a
    directory without .tla files)."""
    import tempfile
    with open(os.path.join(FIXTURES, "manifest.txt")) as f:
        entries = [l.split() for l in f if l.strip() and not l.startswith("#")]
    with tempfile.TemporaryDirectory() as tmp:
        for e in entries:
            out, spec, opts = e[0], os.path.join(ROOT, e[1]), e[2:]
            cmd = [a.java, "-cp", a.jar, "tla2sany.xml.XMLExporter", "-I", os.path.dirname(spec)] + opts + [spec]
            rc, stdout, stderr = run(cmd, tmp)
            if rc != 0:
                sys.exit("Java failed on %s:\n%s" % (spec, stderr.decode(errors="replace")))
            with open(os.path.join(FIXTURES, "expected", out), "wb") as f:
                f.write(stdout)
            print("wrote %s (%d bytes)" % (out, len(stdout)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-fixtures", action="store_true")
    ap.add_argument("--java", default=os.environ.get("JAVA", "/opt/homebrew/opt/openjdk/bin/java"))
    ap.add_argument("--jar", default=DEF_JAR)
    ap.add_argument("--tlc", default=DEF_TLC)
    ap.add_argument("--args", default="")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--java-cache")
    ap.add_argument("--diffs")
    ap.add_argument("paths", nargs="*")
    a = ap.parse_args()
    if a.write_fixtures:
        write_fixtures(a)
        return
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
    same = differ = 0
    exported = rejected = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for spec, jrc, problems in ex.map(lambda s: one(s, a), specs):
            if jrc == 0:
                exported += 1
            else:
                rejected += 1
            if problems:
                differ += 1
                print("DIFF %s (java exit %d)" % (os.path.relpath(spec, a.base), jrc))
                for p in problems:
                    print("  " + p.replace("\n", "\n  "))
            else:
                same += 1
    print("%d files: %d identical, %d differing; Java exported %d, rejected %d"
          % (len(specs), same, differ, exported, rejected))
    sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()

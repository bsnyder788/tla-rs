#!/usr/bin/env python3
"""Compare the Rust PlusCal translator (`pcal` binary) with Java `pcal.trans`.

For every spec (default: the Java test-model/pcal directory) both translators
are run on a fresh copy of the spec (and its .cfg) with the same arguments;
stdout, exit code and every resulting file (.tla, .old, .cfg, AST.tla) must be
byte-identical.

Usage: compare_pcal.py [--java JAVA] [--jar JAR] [--pcal BIN] [--args "-wf ..."]
                       [--test-args] [files or dirs ...]
  --test-args : use the extra pcal arguments of the Java JUnit test of each spec
"""
import argparse, os, re, shutil, subprocess, sys, tempfile, concurrent.futures

HERE = os.path.dirname(os.path.abspath(__file__))
# Reference checkout: a sibling of the repository (or of its parent directory).
REF = next((p for p in (os.path.join(HERE, "..", "..", "tla-rs-ref"), os.path.join(HERE, "..", "..", "..", "tla-rs-ref"))
            if os.path.isdir(p)), os.path.join(HERE, "..", "..", "tla-rs-ref"))
DEF_JAR = os.path.abspath(os.path.join(REF, "jar", "tla2tools.jar"))
DEF_MODELS = os.path.abspath(os.path.join(REF, "tlaplus", "tlatools", "org.lamport.tlatools", "test-model", "pcal"))
DEF_TESTS = os.path.abspath(os.path.join(REF, "tlaplus", "tlatools", "org.lamport.tlatools", "test", "pcal"))


def test_args():
    m = {}
    for f in os.listdir(DEF_TESTS):
        if not f.endswith(".java"):
            continue
        s = open(os.path.join(DEF_TESTS, f)).read()
        for mm in re.finditer(r'super\("([^"]+)",\s*"pcal"(?:,\s*new String\[\]\s*\{([^}]*)\})?', s):
            extra = re.findall(r'"([^"]*)"', mm.group(2) or "")
            m[mm.group(1)] = extra
    return m


def snapshot(d):
    out = {}
    for f in sorted(os.listdir(d)):
        p = os.path.join(d, f)
        if os.path.isfile(p):
            out[f] = open(p, "rb").read()
    return out


def run_one(spec, args, a):
    base = os.path.basename(spec)
    name = base[:-4]
    res = []
    with tempfile.TemporaryDirectory() as tmp:
        outs = {}
        for who, cmd in (("java", [a.java, "-cp", a.jar, "pcal.trans"]), ("rust", [a.pcal])):
            d = os.path.join(tmp, who)
            os.makedirs(d)
            shutil.copy(spec, d)
            cfg = spec[:-4] + ".cfg"
            if os.path.exists(cfg):
                shutil.copy(cfg, d)
            p = subprocess.run(cmd + args + [base], cwd=d, capture_output=True, timeout=120)
            outs[who] = (p.returncode, p.stdout, p.stderr, snapshot(d))
        j, r = outs["java"], outs["rust"]
        if j[0] != r[0]:
            res.append("exit code java=%d rust=%d" % (j[0], r[0]))
        if j[1] != r[1]:
            res.append("stdout differs:\n--- java\n%s\n--- rust\n%s" % (j[1].decode(errors="replace"), r[1].decode(errors="replace")))
        if r[2]:
            res.append("rust stderr: %s" % r[2].decode(errors="replace")[-2000:])
        if set(j[3]) != set(r[3]):
            res.append("files java=%s rust=%s" % (sorted(j[3]), sorted(r[3])))
        for f in sorted(set(j[3]) & set(r[3])):
            if j[3][f] != r[3][f]:
                jp = os.path.join(tmp, "java", f)
                rp = os.path.join(tmp, "rust", f)
                d = subprocess.run(["diff", jp, rp], capture_output=True).stdout.decode(errors="replace")
                res.append("file %s differs:\n%s" % (f, d[:3000]))
    return name, res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--java", default="/opt/homebrew/opt/openjdk/bin/java")
    ap.add_argument("--jar", default=DEF_JAR)
    ap.add_argument("--pcal", default=os.path.join(os.environ.get("CARGO_TARGET_DIR") or os.path.join(HERE, "..", "target"), "debug", "pcal"))
    ap.add_argument("--args", default="-unixEOL")
    ap.add_argument("--test-args", action="store_true")
    ap.add_argument("-j", "--jobs", type=int, default=6)
    ap.add_argument("paths", nargs="*")
    a = ap.parse_args()
    paths = a.paths or [DEF_MODELS]
    specs = []
    for p in paths:
        if os.path.isdir(p):
            specs += [os.path.join(p, f) for f in sorted(os.listdir(p)) if f.endswith(".tla")]
        else:
            specs.append(p)
    targs = test_args() if a.test_args else {}
    base_args = a.args.split()
    fails = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        futs = []
        for s in specs:
            name = os.path.basename(s)[:-4]
            args = base_args + targs.get(name, [])
            futs.append(ex.submit(run_one, s, args, a))
        for f in futs:
            name, res = f.result()
            if res:
                fails += 1
                print("FAIL %s" % name)
                for r in res:
                    print("  " + r.replace("\n", "\n  "))
            else:
                print("ok   %s" % name)
    print("%d/%d identical" % (len(specs) - fails, len(specs)))
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()

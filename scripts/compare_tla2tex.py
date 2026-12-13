#!/usr/bin/env python3
"""Compare the Rust TLATeX port against tla2tools.jar, byte for byte.

For every .tla file under the given directories (default:
crates/tlc/tests/test-model) and every option variant, run

    java -cp tla2tools.jar tla2tex.TLA <opts> -latexCommand FAKE X.tla
    tlc tla2tex.TLA <opts> -latexCommand FAKE X.tla

in two fresh directories, where FAKE is scripts/tla2tex_fake_latex.sh (a
stand-in for latex that writes a deterministic .log; no TeX installation
is needed).  All files produced are compared byte for byte, as are stdout
(minus the timing line), the first stderr line (Java's `Exception in
thread "main" ...`; its stack frames are not compared) and the exit code.

The `tex` variant wraps the module in a LaTeX document (`\\begin{tla}`,
plus a `\\begin{pcal}` environment for a PlusCal algorithm) and runs
tla2tex.TeX on it.

Usage:
  RUST_TLC=target/release/tlc python3 scripts/compare_tla2tex.py [dirs...]
      [--jar JAR] [--java JAVA] [--jobs N] [--variants a,b] [--show N]
"""
import argparse
import concurrent.futures as cf
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FAKE = os.path.join(ROOT, "scripts", "tla2tex_fake_latex.sh")

VARIANTS = {
    "default": [],
    "shade": ["-shade", "-nops"],
    "ps": ["-shade", "-psCommand", FAKE],
    "noPcalShade": ["-shade", "-noPcalShade", "-nops"],
    "number": ["-number"],
    "tlaOut": ["-tlaOut", "stripped"],
    "alignOut": ["-alignOut", "aligned.tex"],
    "style": [
        "-style", "mystyle.sty", "-ptSize", "12", "-textwidth", "400",
        "-textheight", "600", "-hoffset", "5", "-voffset", "-5",
        "-grayLevel", "0.7", "-shade", "-nops", "-out", "outfile",
        "-latexOutputExt", "pdf",
    ],
    "noProlog": ["-noProlog", "-noEpilog", "-tlaComment", "-ptSize", "11"],
    # latex runs in meta/ and TLA copies meta/X.tex back to X.tex.
    "metadir": ["-metadir", "meta", "-latexOutputExt", "tex"],
    "tex": None,
}

TIMING = re.compile(r"^Total execution time: .* seconds$")


def make_tex_doc(src):
    """A LaTeX document with the module in a tla environment and, if the
    module contains a PlusCal algorithm, the algorithm in a pcal/ppcal
    environment."""
    with open(src, encoding="utf-8", errors="replace") as f:
        text = f.read()
    lines = text.split("\n")
    out = [
        "\\documentclass{article}",
        "\\usepackage{tlatex}",
        "\\begin{document}",
        "Some text.",
        "\\begin{tla}",
    ]
    out += [l for l in lines if "\\end{tla}" not in l]
    out += ["\\end{tla}", "\\begin{tlatex}", "stale output", "\\end{tlatex}"]
    m = re.search(r"--(algorithm|fair)", text)
    if m:
        end = text.find("*)", m.end())
        body = text[m.start():end] if end != -1 else text[m.start():]
        env = "pcal" if "{" in body[:200] else "ppcal"
        out.append("\\begin{%s}" % env)
        out += [l for l in body.split("\n") if "\\end{" not in l]
        out.append("\\end{%s}" % env)
    out += ["More text.", "\\end{document}", ""]
    return "\n".join(out)


def run_one(cmd, cwd):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return ("timeout", "", "")
    out = p.stdout.decode("utf-8", "replace").splitlines()
    out = [l for l in out if not TIMING.match(l)]
    err = p.stderr.decode("utf-8", "replace").splitlines()
    err = [l for l in err if not l.startswith("\t")][:1]
    return (p.returncode, "\n".join(out), "\n".join(err))


def snapshot(d):
    files = {}
    for root, _, names in os.walk(d):
        for n in names:
            path = os.path.join(root, n)
            with open(path, "rb") as f:
                files[os.path.relpath(path, d)] = f.read()
    return files


def compare(task):
    src, variant, java, jar, rust = task
    base = os.path.basename(src)
    with tempfile.TemporaryDirectory(prefix="tla2tex-cmp-") as tmp:
        res = {}
        for side in ("java", "rust"):
            d = os.path.join(tmp, side)
            os.makedirs(d)
            if variant == "tex":
                name = base[:-4] + ".tex"
                with open(os.path.join(d, name), "w") as f:
                    f.write(make_tex_doc(src))
                opts = ["-latexCommand", FAKE, name]
                cls = "tla2tex.TeX"
            else:
                shutil.copy(src, os.path.join(d, base))
                if variant == "metadir":
                    os.makedirs(os.path.join(d, "meta"))
                opts = VARIANTS[variant] + ["-latexCommand", FAKE, base]
                cls = "tla2tex.TLA"
            if side == "java":
                cmd = [java, "-cp", jar, cls] + opts
            else:
                # `tlc tla2tex.TLA ...`, or the standalone `tla2tex` binary,
                # which takes the class name the same way.
                cmd = [rust, cls] + opts
            r = run_one(cmd, d)
            res[side] = (r, snapshot(d))
        (jr, jf), (rr, rf) = res["java"], res["rust"]
        diffs = []
        if jr[0] != rr[0]:
            diffs.append("exit code: java %s rust %s" % (jr[0], rr[0]))
        if jr[1] != rr[1]:
            diffs.append("stdout differs:\n--- java\n%s\n--- rust\n%s" % (jr[1], rr[1]))
        if jr[2] != rr[2]:
            diffs.append("stderr differs:\n--- java\n%s\n--- rust\n%s" % (jr[2], rr[2]))
        for name in sorted(set(jf) | set(rf)):
            if name not in jf:
                diffs.append("only rust wrote " + name)
            elif name not in rf:
                diffs.append("only java wrote " + name)
            elif jf[name] != rf[name]:
                jl = jf[name].decode("utf-8", "replace").split("\n")
                rl = rf[name].decode("utf-8", "replace").split("\n")
                n = next((i for i in range(min(len(jl), len(rl))) if jl[i] != rl[i]), min(len(jl), len(rl)))
                diffs.append(
                    "%s differs at line %d:\n  java: %r\n  rust: %r"
                    % (name, n + 1, jl[n] if n < len(jl) else "<eof>", rl[n] if n < len(rl) else "<eof>")
                )
        return (src, variant, diffs, jr[0])


# Checked-in fixtures for crates/tla2tex/tests/java_fixtures.rs:
# (name, class, input files, args[, directories created first]).  Inputs
# are relative to ROOT.
TM = "crates/tlc/tests/test-model/"
INP = "crates/tla2tex/tests/inputs/"
FIXTURES = [
    ("default_pcal_psyntax", "tla2tex.TLA", [TM + "pcal/Euclid.tla"], []),
    ("shade_number_pcal", "tla2tex.TLA", [TM + "pcal/MacroRealQuicksort.tla"],
     ["-shade", "-nops", "-number", "-style", "tlatex"]),
    ("noPcalShade", "tla2tex.TLA", [TM + "pcal/MacroRealQuicksort.tla"],
     ["-shade", "-noPcalShade", "-nops", "-style", "tlatex"]),
    ("showcase_default", "tla2tex.TLA", [INP + "Showcase.tla"], []),
    ("showcase_tlaOut_alignOut", "tla2tex.TLA", [INP + "Showcase.tla"],
     ["-tlaOut", "stripped", "-alignOut", "aligned", "-style", "tlatex"]),
    ("showcase_shade_ps", "tla2tex.TLA", [INP + "Showcase.tla"],
     ["-shade", "-psCommand", "@FAKE@", "-style", "tlatex"]),
    ("showcase_style_opts", "tla2tex.TLA", [INP + "Showcase.tla"],
     ["-style", "mystyle.sty", "-ptSize", "12", "-textwidth", "400", "-textheight", "600",
      "-hoffset", "5", "-voffset", "-5", "-grayLevel", "0.7", "-shade", "-nops",
      "-out", "outfile", "-latexOutputExt", "pdf", "-noProlog", "-noEpilog", "-tlaComment"]),
    ("dekker_number", "tla2tex.TLA", [TM + "dekker.tla"], ["-number", "-style", "tlatex"]),
    ("tex_envs", "tla2tex.TeX", [INP + "Envs.tex", INP + "Envs.log"], []),
    ("error_lexeme", "tla2tex.TLA", [INP + "Bad.tla"], []),
    ("error_cli", "tla2tex.TLA", [INP + "Bad.tla"], ["-ptSize", "9"]),
    ("help", "tla2tex.TLA", [], ["-help"]),
    # The fake latex writes no .dvi, so copying meta/Euclid.dvi fails.
    ("metadir_copy_error", "tla2tex.TLA", [TM + "pcal/Euclid.tla"], ["-metadir", "meta"], ["meta"]),
    ("metadir_tex", "tla2tex.TLA", [TM + "pcal/Euclid.tla"],
     ["-metadir", "meta", "-latexOutputExt", "tex", "-shade", "-nops"], ["meta"]),
]


def write_fixtures(java, jar):
    """Regenerate crates/tla2tex/tests/fixtures from the jar."""
    fdir = os.path.join(ROOT, "crates/tla2tex/tests/fixtures")
    shutil.rmtree(fdir, ignore_errors=True)
    for name, cls, inputs, args, *rest in FIXTURES:
        dirs = rest[0] if rest else []
        d = os.path.join(fdir, name)
        os.makedirs(os.path.join(d, "input"))
        if dirs:
            with open(os.path.join(d, "dirs"), "w") as f:
                f.write("\n".join(dirs) + "\n")
        main_input = None
        for i in inputs:
            shutil.copy(os.path.join(ROOT, i), os.path.join(d, "input"))
            if main_input is None:
                main_input = os.path.basename(i)
        full = args + (["-latexCommand", "@FAKE@", main_input] if main_input else [])
        with open(os.path.join(d, "cmd"), "w") as f:
            f.write("\n".join([cls] + full) + "\n")
        with tempfile.TemporaryDirectory(prefix="tla2tex-fix-") as tmp:
            for i in inputs:
                shutil.copy(os.path.join(ROOT, i), tmp)
            for sub in dirs:
                os.makedirs(os.path.join(tmp, sub))
            before = snapshot(tmp)
            cmd = [java, "-cp", jar, cls] + [FAKE if a == "@FAKE@" else a for a in full]
            code, out, err = run_one(cmd, tmp)
            after = snapshot(tmp)
        os.makedirs(os.path.join(d, "expected"))
        for fname, data in after.items():
            if before.get(fname) != data:
                os.makedirs(os.path.dirname(os.path.join(d, "expected", fname)), exist_ok=True)
                with open(os.path.join(d, "expected", fname), "wb") as f:
                    f.write(data)
        with open(os.path.join(d, "stdout.txt"), "w") as f:
            f.write(out + "\n")
        with open(os.path.join(d, "stderr.txt"), "w") as f:
            f.write(err + "\n")
        with open(os.path.join(d, "exit"), "w") as f:
            f.write("%s\n" % code)
        print("wrote fixture", name, "exit", code)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dirs", nargs="*", default=[os.path.join(ROOT, "crates/tlc/tests/test-model")])
    ap.add_argument("--jar", default=os.environ.get("TLA2TOOLS_JAR", os.path.expanduser("~/code/tla-rs-ref/jar/tla2tools.jar")))
    ap.add_argument("--java", default=os.environ.get("JAVA", "java"))
    ap.add_argument("--rust", default=os.environ.get("RUST_TLC", os.path.join(ROOT, "target/release/tlc")))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--variants", default=",".join(VARIANTS))
    ap.add_argument("--show", type=int, default=20, help="print details of at most N mismatches")
    ap.add_argument("--write-fixtures", action="store_true",
                    help="regenerate crates/tla2tex/tests/fixtures from the jar and exit")
    a = ap.parse_args()
    # Every run uses cwd=<temp dir>, so make relative paths absolute now.
    a.rust = os.path.abspath(a.rust)
    a.jar = os.path.abspath(os.path.expanduser(a.jar))
    if os.sep in a.java:
        a.java = os.path.abspath(a.java)
    if a.write_fixtures:
        write_fixtures(a.java, a.jar)
        return 0
    files = []
    for d in a.dirs:
        if os.path.isfile(d):
            files.append(os.path.abspath(d))
            continue
        for root, _, names in os.walk(d):
            files += [os.path.join(root, n) for n in names if n.endswith(".tla")]
    files.sort()
    variants = [v for v in a.variants.split(",") if v]
    tasks = [(f, v, a.java, a.jar, a.rust) for v in variants for f in files]
    counts = {v: [0, 0] for v in variants}
    errors = {v: 0 for v in variants}
    shown = 0
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for src, variant, diffs, jexit in ex.map(compare, tasks):
            counts[variant][1] += 1
            if jexit != 0:
                errors[variant] += 1
            if not diffs:
                counts[variant][0] += 1
                continue
            rel = os.path.relpath(src, ROOT)
            print("DIFF [%s] %s" % (variant, rel), flush=True)
            if shown < a.show:
                shown += 1
                for d in diffs[:6]:
                    print("    " + d.replace("\n", "\n    "))
    total_same = sum(c[0] for c in counts.values())
    total = sum(c[1] for c in counts.values())
    for v in variants:
        print("%-12s %d / %d identical (%d runs where Java exits non-zero)" % (v, counts[v][0], counts[v][1], errors[v]))
    print("TOTAL        %d / %d identical" % (total_same, total))
    return 0 if total_same == total else 1


if __name__ == "__main__":
    sys.exit(main())

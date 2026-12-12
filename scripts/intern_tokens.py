#!/usr/bin/env python3
"""Compare the UniqueString token assignment of Java TLC and the Rust port.

Java's `util.UniqueString` numbers every interned string with a global counter
(`InternTable.tokenCnt`); model values fingerprint with that token and strings
(and record fields) are ordered by it. This script logs Java's assignment with
an instrumented copy of `util.InternTable` (compiled against tla2tools.jar
into a cache directory and put first on the class path) and the port's with
`TLA_INTERN_LOG=<file>`; both logs have one `token<TAB>string` line per newly
interned string (backslash, newline, tab and CR escaped).

Usage:
  scripts/intern_tokens.py java <out.log> [--cwd DIR] -- <TLC args...>
  scripts/intern_tokens.py rust <out.log> [--cwd DIR] -- <TLC args...>
  scripts/intern_tokens.py compare [--cwd DIR] [--show N] -- <TLC args...>
  scripts/intern_tokens.py corpus <dir> [--jobs N] [--filter S] [--args='...']
      run every (spec, cfg) under <dir> like scripts/diff_vs_java.py
      (-fp 0 -workers 1 -deadlock) and report the specs whose token
      sequences differ (with the first difference).
  scripts/intern_tokens.py record <name> --cwd DIR -- <TLC args...>
      write Java's log for the run to crates/tlc/tests/intern/<name>.tokens
      (the checked-in references of crates/tlc/tests/intern_tokens.rs; the
      first line records the working directory and the arguments).

env: JAVA (default java), TLA2TOOLS_JAR, JAVA_SRC (the reference Java sources,
default ~/code/tla-rs-ref/tlaplus/tlatools/org.lamport.tlatools/src),
RUST_TLC (default target/release/tlc).

Strings whose contents vary between runs or installations (random seeds and
fingerprint polynomials of TLCGet("config"), the jar's path, temporary file
names) are compared by token only: see VOLATILE.
"""
import argparse, concurrent.futures as cf, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RUST = os.environ.get('RUST_TLC', os.path.join(ROOT, 'target', 'release', 'tlc'))
JAVA = os.environ.get('JAVA', 'java')
JAR = os.environ.get('TLA2TOOLS_JAR', os.path.join(ROOT, '..', 'tla-rs-ref', 'jar', 'tla2tools.jar'))
if not os.path.exists(JAR):
    JAR = os.path.expanduser('~/code/tla-rs-ref/jar/tla2tools.jar')
JAR = os.path.abspath(JAR)
JAVA_SRC = os.environ.get('JAVA_SRC', os.path.expanduser(
    '~/code/tla-rs-ref/tlaplus/tlatools/org.lamport.tlatools/src'))
CACHE = os.path.join(tempfile.gettempdir(), 'tla-rs-intern-patch')
REF_DIR = os.path.join(ROOT, 'crates', 'tlc', 'tests', 'intern')

# A string matching one of these is compared by token only.
VOLATILE = [
    r'^-?\d{12,}$',            # seeds, fingerprints (TLCGet("config"))
    r'(^|/)tla2tools\.jar$|^/.*/tlc[^/]*$',  # TLCGet("config").install (jar or executable)
    r'^/.*/tlc-\d+/',         # standard modules extracted from the jar
    r'^_Possible(Module|AC_.*|PC_.*)_\d+$',  # POSSIBLE's generated names (current time)
    r'^<volatile>$',          # what `record` writes for any of the above
]
VOLATILE_RE = re.compile('|'.join(VOLATILE))


ESC = ('.replace("\\\\","\\\\\\\\").replace("\\n","\\\\n").replace("\\t","\\\\t")'
       '.replace("\\r","\\\\r")')


def javac_patch():
    """Compile the instrumented util.InternTable into CACHE (once).

    -Dintern.log=<file>: log each newly interned string (`token<TAB>string`);
    with -Dintern.all also every lookup of an interned string
    (`=token<TAB>string`); with -Dintern.trace each line ends with a tab and
    the call stack (the first frames outside util.*)."""
    out = os.path.join(CACHE, 'out')
    marker = os.path.join(out, 'util', 'InternTable.class')
    if os.path.exists(marker):
        return out
    src = open(os.path.join(JAVA_SRC, 'util', 'InternTable.java'), encoding='utf-8').read()
    old = 'return new UniqueString(str, ++tokenCnt);\n\t\t}'
    assert old in src, 'InternTable.create changed'
    src = src.replace(old, 'UniqueString u = new UniqueString(str, ++tokenCnt);\n'
                      '\t\t\tlog("", tokenCnt, str);\n\t\t\treturn u;\n\t\t}', 1)
    old = 'if (ent.toString().equals(str))\n                {\n                    return ent;'
    assert old in src, 'InternTable.put changed'
    src = src.replace(old, 'if (ent.toString().equals(str))\n                {\n'
                      '                    if (ALL) log("=", ent.getTok(), str);\n'
                      '                    return ent;', 1)
    decl = '     private InternRMI internSource = null;'
    assert decl in src
    src = src.replace(decl, decl + '''
    static java.io.PrintStream LOG;
    static final boolean ALL = System.getProperty("intern.all") != null;
    static final boolean TRACE = System.getProperty("intern.trace") != null;
    static { try { String f = System.getProperty("intern.log");
      if (f != null) LOG = new java.io.PrintStream(new java.io.FileOutputStream(f), false, "UTF-8");
    } catch (Exception e) { throw new RuntimeException(e); } }
    static void log(String pre, int tok, String str) {
      if (LOG == null) return;
      StringBuilder b = new StringBuilder(pre).append(tok).append('\\t').append(str''' + ESC + ''');
      if (TRACE) {
        b.append('\\t');
        StackTraceElement[] st = new Throwable().getStackTrace();
        int n = 0;
        for (int i = 1; i < st.length && n < 8; i++) {
          String c = st[i].getClassName();
          if (c.startsWith("util.UniqueString") || c.startsWith("util.InternTable")) continue;
          b.append(c.substring(c.lastIndexOf('.') + 1)).append('.').append(st[i].getMethodName())
           .append(':').append(st[i].getLineNumber()).append(' ');
          n++;
        }
      }
      LOG.println(b);
      LOG.flush();
    }''', 1)
    d = os.path.join(CACHE, 'src', 'util')
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, 'InternTable.java'), 'w', encoding='utf-8').write(src)
    os.makedirs(out, exist_ok=True)
    javac = os.path.join(os.path.dirname(JAVA), 'javac') if os.path.dirname(JAVA) else 'javac'
    subprocess.run([javac, '-nowarn', '-cp', JAR, '-d', out, os.path.join(d, 'InternTable.java')],
                   check=True)
    return out


def run_java(log, cwd, args, timeout=300):
    out = javac_patch()
    cmd = [JAVA, '-XX:+UseParallelGC', '-Dtlc2.tool.impl.Tool.cdot=true', f'-Dintern.log={log}',
           '-cp', out + os.pathsep + JAR, 'tlc2.TLC'] + args
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)


def run_rust(log, cwd, args, timeout=300):
    env = dict(os.environ, TLA_INTERN_LOG=log)
    return subprocess.run([RUST] + args, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                          env=env)


def read_log(path):
    out = []
    if not os.path.exists(path):
        return out
    with open(path, encoding='utf-8') as fh:
        for line in fh:
            line = line.rstrip('\n')
            if line.startswith('#'):
                continue
            tok, _, s = line.partition('\t')
            out.append((int(tok), s))
    return out


def override_names():
    """The method names of SpecProcessor.processModuleOverrides (the
    MODULE_OVERRIDES table of crates/tla-front/src/intern_java.rs)."""
    src = open(os.path.join(ROOT, 'crates', 'tla-front', 'src', 'intern_java.rs'), encoding='utf-8').read()
    src = src[src.index('pub const MODULE_OVERRIDES'):]
    out = set()
    for m in re.finditer(r'^ {12}"((?:[^"\\]|\\.)*)",$', src, re.M):
        out.add(m.group(1).replace('\\\\', '\\'))
    return out


def normalize(log):
    """Sort the runs of strings whose order in Java is unspecified: the method
    names processModuleOverrides interns (`getDeclaredMethods()` order varies
    between JVM runs) and the qualified names `I!d` processModuleDefinition
    interns (in the iteration order of the instancee context's Hashtable)."""
    names = override_names()
    kinds = [1 if s in names else 2 if '!' in s else 0 for _, s in log]
    out, i = [], 0
    while i < len(log):
        j = i + 1
        if kinds[i]:
            while j < len(log) and kinds[j] == kinds[i]:
                j += 1
        run = sorted(s for _, s in log[i:j]) if j - i > 1 else [log[i][1]]
        out += [(log[i + k][0], run[k]) for k in range(j - i)]
        i = j
    return out


def same_entry(a, b):
    return a[0] == b[0] and (a[1] == b[1] or (VOLATILE_RE.search(a[1]) and VOLATILE_RE.search(b[1])))


def first_diff(j, r):
    """Index of the first differing entry (None if equal)."""
    for i, (a, b) in enumerate(zip(j, r)):
        if not same_entry(a, b):
            return i
    if len(j) != len(r):
        return min(len(j), len(r))
    return None


def show_diff(j, r, i, ctx=5):
    lines = []
    lo = max(0, i - ctx)
    for k in range(lo, max(len(j), len(r))):
        if k > i + ctx:
            break
        a = j[k] if k < len(j) else ('', '<end>')
        b = r[k] if k < len(r) else ('', '<end>')
        mark = '  ' if k < len(j) and k < len(r) and same_entry(a, b) else '!!'
        lines.append(f'{mark} java {a[0]:>5} {a[1][:60]!s:62} rust {b[0]:>5} {b[1][:60]}')
    return lines


def compare_run(cwd, args, timeout=300):
    with tempfile.TemporaryDirectory() as tmp:
        jl, rl = os.path.join(tmp, 'j.log'), os.path.join(tmp, 'r.log')
        try:
            run_java(jl, cwd, ['-metadir', os.path.join(tmp, 'meta')] + args, timeout)
        except subprocess.TimeoutExpired:
            return 'java-timeout', None, None, None
        try:
            run_rust(rl, cwd, args, timeout)
        except subprocess.TimeoutExpired:
            return 'rust-timeout', None, None, None
        j, r = normalize(read_log(jl)), normalize(read_log(rl))
    i = first_diff(j, r)
    return ('same' if i is None else 'diff'), j, r, i


def pairs(root):
    for d, _, files in os.walk(root):
        for f in sorted(files):
            if not f.endswith('.cfg'):
                continue
            spec = f[:-4] + '.tla'
            if not os.path.exists(os.path.join(d, spec)):
                cands = [x for x in files if x.endswith('.tla') and f.startswith(x[:-4])]
                if not cands:
                    continue
                spec = max(cands, key=len)
            yield d, spec, f


def main():
    argv = sys.argv[1:]
    rest = []
    if '--' in argv:
        k = argv.index('--')
        argv, rest = argv[:k], argv[k + 1:]
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['java', 'rust', 'compare', 'corpus', 'record'])
    ap.add_argument('target', nargs='?')
    ap.add_argument('--cwd', default='.')
    ap.add_argument('--show', type=int, default=5)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=120)
    ap.add_argument('--filter', default='')
    ap.add_argument('--args', default='')
    a = ap.parse_args(argv)
    if a.mode == 'java':
        run_java(os.path.abspath(a.target), a.cwd, rest)
    elif a.mode == 'rust':
        run_rust(os.path.abspath(a.target), a.cwd, rest)
    elif a.mode == 'record':
        os.makedirs(REF_DIR, exist_ok=True)
        dst = os.path.join(REF_DIR, a.target + '.tokens')
        with tempfile.TemporaryDirectory() as tmp:
            log = os.path.join(tmp, 'j.log')
            run_java(log, a.cwd, ['-metadir', os.path.join(tmp, 'meta')] + rest)
            cwd = os.path.relpath(os.path.abspath(a.cwd), ROOT)
            with open(dst, 'w', encoding='utf-8') as out:
                out.write(f'# cwd: {cwd}\n# args: {" ".join(rest)}\n')
                for line in open(log, encoding='utf-8'):
                    tok, _, st = line.rstrip('\n').partition('\t')
                    out.write(f'{tok}\t{"<volatile>" if VOLATILE_RE.search(st) else st}\n')
        print(f'wrote {os.path.relpath(dst)} ({len(read_log(dst))} strings)')
    elif a.mode == 'compare':
        st, j, r, i = compare_run(a.cwd, rest, a.timeout)
        print(f'{st}: java {len(j or [])} strings, rust {len(r or [])} strings')
        if i is not None:
            print('\n'.join(show_diff(j, r, i, a.show)))
        sys.exit(0 if st == 'same' else 1)
    else:
        todo = [p for p in pairs(a.target) if a.filter in os.path.join(*p)]
        extra = a.args.split()

        def one(p):
            d, spec, cfg = p
            return compare_run(d, ['-fp', '0', '-workers', '1', '-deadlock', '-noGenerateSpecTE']
                               + extra + ['-config', cfg, spec], a.timeout)
        counts = {}
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            res = dict(zip(todo, ex.map(one, todo)))
        for (d, spec, cfg), (st, j, r, i) in sorted(res.items()):
            counts[st] = counts.get(st, 0) + 1
            if st != 'same':
                name = os.path.relpath(os.path.join(d, cfg), a.target)
                where = ''
                if i is not None:
                    ja = j[i] if i < len(j) else (0, '<end>')
                    ra = r[i] if i < len(r) else (0, '<end>')
                    where = f' @{i}: java {ja[0]} {ja[1][:40]!r} rust {ra[0]} {ra[1][:40]!r}'
                print(f'{st:13s} {name}{where}')
        print(' '.join(f'{k}={v}' for k, v in sorted(counts.items())))


if __name__ == '__main__':
    main()

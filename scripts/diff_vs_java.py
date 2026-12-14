#!/usr/bin/env python3
"""Differential test: run Java TLC and the Rust port on every (spec, cfg) pair
under a directory and compare their normalized output line by line.

Specs without a .cfg that contain an embedded CONFIG section run with
`-config Spec.tla` (see SPEC_ONLY_VARIANTS for per-spec options).

Usage: scripts/diff_vs_java.py <dir> [--jobs N] [--timeout S] [--show N] [--filter SUBSTR] [--te]
                               [--strict] [--java-cache DIR] [--args='-terse ...']

--java-cache DIR stores Java's output per (spec, config, --args) and reuses it
in later runs, e.g. to compare lenient and strict totals or a fix's before and
after without rerunning Java (not for nondeterministic specs' exact output).

Both TLCs run with -noGenerateSpecTE unless --te is given, in which case both
generate a trace exploration spec (SpecTE) into a temporary directory and the
generated specs are compared as well (modulo the generation timestamp).
env: JAVA (default: java), TLA2TOOLS_JAR (default: ../tla-rs-ref/jar/tla2tools.jar)

Two normalizations:

- lenient (default): drops the version banner, the "Running ..." line, SANY's
  progress lines, "Starting..."/"Finished in"/"Checkpointing" lines and all
  blank lines, and masks the run-dependent parts of the remaining lines (see
  DROP and SUBS). Good for comparing semantics while ignoring layout.
- strict (--strict): drops nothing; only masks content that differs between
  two runs of the same TLC or between the JVM and a native binary (STRICT_SUBS):
    * wall-clock timestamps (yyyy-MM-dd HH:mm:ss) and durations
      ("Finished in ...", "Finished checking temporal properties in ...");
    * rates ("(N s/min)", "(N ds/min)") and the fingerprint-collision
      probability estimates ("val = ...");
    * Java identity hashes ("pkg.Class@1b6d3586");
    * absolute temporary paths: Java's extraction directory of bundled
      standard modules ("<tmp>/tlc-<random>/") and of modules defined after
      the root module in its file ("<tmp>/<random>/"), the location of
      tla2tools.jar in "(jar:file:...!/tla2sany/...)", and the path of a
      generated trace exploration spec;
    * the JVM/machine-specific parts of the version banner (version and
      revision; "TLC2 Version " is kept) and of the "Running ..." line (seed
      when not fixed by -seed, cores, heap, offheap, pid, OS version and Java
      vendor/version; everything else is kept).
  Progress lines and "Checking temporal properties for the current state
  space" printed periodically (every minute) by long runs are timing-dependent
  and can make a long-running spec differ in strict mode.

Exit status is 0 iff all match.
"""
import argparse, concurrent.futures as cf, difflib, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RUST = os.environ.get('RUST_TLC', os.path.join(ROOT, 'target', 'release', 'tlc'))
JAVA = os.environ.get('JAVA', 'java')
JAR = os.environ.get('TLA2TOOLS_JAR', os.path.join(ROOT, '..', 'tla-rs-ref', 'jar', 'tla2tools.jar'))

DROP = [
    r'^TLC2 Version', r'^Running (breadth|depth)-first', r'^Running .* Simulation', r'^Parsing file',
    r'^Semantic processing of module', r'^Linting of module', r'^Starting SANY', r'^SANY finished',
    r'^Starting\.\.\. \(', r'^Finished in ', r'^Checkpointing', r'^\s*$',
]
SUBS = [
    (r'\d{4}-\d\d-\d\d \d\d:\d\d:\d\d', '<TIME>'),
    (r'Finished checking temporal properties in \S+', 'Finished checking temporal properties in <DUR>'),
    (r'calculated \(optimistic\):\s+val = \S+', 'calculated (optimistic): val = <P>'),
    (r'based on the actual fingerprints:\s+val = \S+', 'based on the actual fingerprints: val = <P>'),
    (r'\(\d[\d,]* s/min\)', '(<N> s/min)'), (r'\(\d[\d,]* ds/min\)', '(<N> ds/min)'),
    (r'^Trace exploration spec path: .*', 'Trace exploration spec path: <PATH>'),
    # Object.toString() of Java objects without their own toString (e.g. the
    # FastTool DFID prints after a failed initial predicate): the identity
    # hash is random per run.
    (r'\b((?:[A-Za-z_$][\w$]*\.)+[A-Z][\w$]*)@[0-9a-f]+\b', r'\1@<ID>'),
]
# --strict: only run-dependent content is masked; no line is dropped.
STRICT_SUBS = [
    (r'\d{4}-\d\d-\d\d \d\d:\d\d:\d\d', '<TIME>'),
    (r'^Finished in \S+ at ', 'Finished in <DUR> at '),
    (r'Finished checking temporal properties in \S+', 'Finished checking temporal properties in <DUR>'),
    (r'calculated \(optimistic\):\s+val = \S+', 'calculated (optimistic):  val = <P>'),
    (r'based on the actual fingerprints:\s+val = \S+', 'based on the actual fingerprints:  val = <P>'),
    (r'\(\d[\d,]* s/min\)', '(<N> s/min)'), (r'\(\d[\d,]* ds/min\)', '(<N> ds/min)'),
    (r'^Trace exploration spec path: .*', 'Trace exploration spec path: <PATH>'),
    (r'\b((?:[A-Za-z_$][\w$]*\.)+[A-Z][\w$]*)@[0-9a-f]+\b', r'\1@<ID>'),
    # Temporary extraction directories of SANY's resolver and the jar's location.
    (r'/(?:tlc-)?\d+/([^/\s]+\.tla) \(', r'/<TMPDIR>/\1 ('),
    (r'\S*/<TMPDIR>/', '<TMPDIR>/'),
    (r'\(jar:file:\S*!/', '(jar:file:<JAR>!/'),
    (r'^TLC2 Version .*?(?= \(rev: |$)', 'TLC2 Version <VERSION>'),
    (r'\(rev: [^)]*\)', '(rev: <REV>)'),
    (r'(^Running .*) on \d+ cores with \d+MB heap and \d+MB offheap memory \[pid: \d+\] \(([^,]*?) \S* (\S+), [^,)]* 64bit(?=[,)])',
     r'\1 on <N> cores with <N>MB heap and <N>MB offheap memory [pid: <PID>] (\2 <OSVER> \3, <JVM> 64bit'),
]
# The seed of the "Running ..." line is random unless fixed by -seed.
SEED_SUB = (r'(^Running .* and seed )-?\d+', r'\1<SEED>')
STRICT = False


def norm(text):
    out = []
    for line in text.splitlines():
        if STRICT:
            for p, r in STRICT_SUBS:
                line = re.sub(p, r, line)
            out.append(line)
            continue
        if any(re.search(p, line) for p in DROP):
            continue
        for p, r in SUBS:
            line = re.sub(p, r, line)
        out.append(line.rstrip())
    return out


# Specs without a .cfg whose Java tests run them with their embedded CONFIG
# section (`-config Spec.tla`) are run that way too. Some need other TLC
# options than the defaults: (label, workers, extra options, check deadlock)
# per variant.
SPEC_ONLY_VARIANTS = {
    # Requires two workers; the Java test checks for deadlock (-deadlock is
    # passed by the harness); without -deadlock both tools report a deadlock
    # whose trace cannot be recovered (per-worker nondeterminism).
    # RandomElement is seeded by -seed.
    'Github866.tla': [('', 2, ('-seed', '1'), False), ('[deadlock]', 2, (), True)],
}
DEFAULT_VARIANT = [('', 1, (), False)]
EMBEDDED_CONFIG = re.compile(r'^-{4,}\s*CONFIG\s+\w+', re.M)


def has_embedded_config(path):
    with open(path, encoding='utf-8', errors='replace') as fh:
        return EMBEDDED_CONFIG.search(fh.read()) is not None


def pairs(root):
    """(dir, spec, cfg, variant) of every run; variant: see SPEC_ONLY_VARIANTS."""
    for d, _, files in os.walk(root):
        for f in sorted(files):
            if f.endswith('.tla') and f[:-4] + '.cfg' not in files \
                    and has_embedded_config(os.path.join(d, f)):
                for v in SPEC_ONLY_VARIANTS.get(f, DEFAULT_VARIANT):
                    yield d, f, f, v
                continue
            if not f.endswith('.cfg'):
                continue
            spec = f[:-4] + '.tla'
            if not os.path.exists(os.path.join(d, spec)):
                cands = [x for x in files if x.endswith('.tla') and f.startswith(x[:-4])]
                if not cands:
                    continue
                spec = max(cands, key=len)
            yield d, spec, f, DEFAULT_VARIANT[0]


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', ''


def run_java_cached(args, jcmd, d, spec, cfg, variant):
    """Java's (exit code, output), reused from --java-cache DIR when present
    (keyed by spec, config, variant and options; not with --te)."""
    if not args.java_cache or args.te:
        return run(jcmd, d, args.timeout)
    import hashlib, json
    key = hashlib.sha1(json.dumps([os.path.abspath(d), spec, cfg, list(variant), args.args]).encode()).hexdigest()
    path = os.path.join(args.java_cache, key + '.json')
    if os.path.exists(path):
        with open(path) as fh:
            rc, out = json.load(fh)
        return rc, out
    rc, out = run(jcmd, d, args.timeout)
    os.makedirs(args.java_cache, exist_ok=True)
    with open(path + '.tmp', 'w') as fh:
        json.dump([rc, out], fh)
    os.replace(path + '.tmp', path)
    return rc, out


def read_te(path):
    """A generated SpecTE without its generation timestamp (None if absent)."""
    if not os.path.exists(path):
        return None
    with open(path, encoding='utf-8', errors='replace') as fh:
        return [l for l in fh.read().split('\n') if not l.startswith('\\* Generated on ')]


def check(args, d, spec, cfg, variant):
    _, workers, extra, deadlock = variant
    common = ['-fp', '0', '-workers', str(workers)] + ([] if deadlock else ['-deadlock']) \
        + list(extra) + args.args.split() + ['-config', cfg]
    with tempfile.TemporaryDirectory() as tmp:
        te = {}
        for who in ('java', 'rust'):
            if args.te:
                te[who] = os.path.join(tmp, who, spec[:-4] + '_TTrace.tla')
                # Java writes the binary trace (.bin) before it creates the
                # directory of the TE spec and fails if it does not exist.
                os.makedirs(os.path.dirname(te[who]), exist_ok=True)
                te[who + '_args'] = ['-generateSpecTE', '-teSpecOutDir', te[who]]
            else:
                te[who + '_args'] = ['-noGenerateSpecTE']
        jcmd = [JAVA, '-XX:+UseParallelGC', '-Dtlc2.tool.impl.Tool.cdot=true', '-cp', JAR, 'tlc2.TLC',
                '-metadir', os.path.join(tmp, 'meta')] + te['java_args'] + common + [spec]
        jrc, jout = run_java_cached(args, jcmd, d, spec, cfg, variant)
        rrc, rout = run([RUST] + te['rust_args'] + common + [spec], d, args.timeout)
        jte = read_te(te['java']) if args.te else None
        rte = read_te(te['rust']) if args.te else None
    if jrc == 'TIMEOUT':
        return 'java-timeout', None
    j, r = norm(jout), norm(rout)
    if j == r and jrc == rrc and jte == rte:
        return 'same', None
    diff = list(difflib.unified_diff(j, r, 'java', 'rust', n=1, lineterm=''))
    if j == r and jrc != rrc:
        diff = [f'exit codes differ: java={jrc} rust={rrc}']
    if jte != rte:
        diff += ['--- TE spec ---'] + list(difflib.unified_diff(jte or ['<none>'], rte or ['<none>'],
                                                              'java', 'rust', n=1, lineterm=''))
    return 'diff', diff


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('dir')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=60)
    ap.add_argument('--show', type=int, default=0, help='print diffs of the first N mismatches')
    ap.add_argument('--filter', default='')
    ap.add_argument('--te', action='store_true', help='generate and compare trace exploration specs')
    ap.add_argument('--strict', action='store_true',
                    help='only mask run-dependent content (timestamps, durations, rates, temp paths, JVM details)')
    ap.add_argument('--java-cache', default='',
                    help='directory caching Java\'s outputs (reused by later runs with the same options)')
    ap.add_argument('--args', default='', help='extra (space-separated) TLC options for both, e.g. --args=-terse')
    args = ap.parse_args()
    global STRICT
    STRICT = args.strict
    if '-seed' not in args.args.split():
        STRICT_SUBS.append(SEED_SUB)
    todo = [p for p in pairs(args.dir) if args.filter in os.path.join(*p[:3])]
    results = {}
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(check, args, *p): p for p in todo}
        for f in cf.as_completed(futs):
            results[futs[f]] = f.result()
    counts = {}
    shown = 0
    for (d, spec, cfg, variant), (status, diff) in sorted(results.items()):
        counts[status] = counts.get(status, 0) + 1
        name = os.path.relpath(os.path.join(d, cfg), args.dir) + variant[0]
        if status != 'same':
            print(f'{status:13s} {name}')
            if diff and shown < args.show:
                shown += 1
                print('\n'.join('    ' + l for l in diff[:40]))
    print('summary:', ', '.join(f'{k}={v}' for k, v in sorted(counts.items())))
    sys.exit(0 if counts.get('diff', 0) == 0 else 1)


if __name__ == '__main__':
    main()

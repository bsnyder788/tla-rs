#!/usr/bin/env python3
"""Differential test: run Java TLC and the Rust port on every (spec, cfg) pair
under a directory and compare their normalized output line by line.

Usage: scripts/diff_vs_java.py <dir> [--jobs N] [--timeout S] [--show N] [--filter SUBSTR]
env: JAVA (default: java), TLA2TOOLS_JAR (default: ../tla-rs-ref/jar/tla2tools.jar)

Lines that legitimately differ (versions, paths, pids, timestamps, durations,
SANY progress chatter) are normalized away. Exit status is 0 iff all match.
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
]


def norm(text):
    out = []
    for line in text.splitlines():
        if any(re.search(p, line) for p in DROP):
            continue
        for p, r in SUBS:
            line = re.sub(p, r, line)
        out.append(line.rstrip())
    return out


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


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', ''


def check(args, d, spec, cfg):
    common = ['-fp', '0', '-workers', '1', '-deadlock', '-config', cfg]
    with tempfile.TemporaryDirectory() as meta:
        jcmd = [JAVA, '-XX:+UseParallelGC', '-Dtlc2.tool.impl.Tool.cdot=true', '-cp', JAR, 'tlc2.TLC',
                '-noGenerateSpecTE', '-metadir', meta] + common + [spec]
        jrc, jout = run(jcmd, d, args.timeout)
    rrc, rout = run([RUST] + common + [spec], d, args.timeout)
    if jrc == 'TIMEOUT':
        return 'java-timeout', None
    j, r = norm(jout), norm(rout)
    if j == r and jrc == rrc:
        return 'same', None
    diff = list(difflib.unified_diff(j, r, 'java', 'rust', n=1, lineterm=''))
    if j == r:
        diff = [f'exit codes differ: java={jrc} rust={rrc}']
    return 'diff', diff


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('dir')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=60)
    ap.add_argument('--show', type=int, default=0, help='print diffs of the first N mismatches')
    ap.add_argument('--filter', default='')
    args = ap.parse_args()
    todo = [p for p in pairs(args.dir) if args.filter in os.path.join(*p)]
    results = {}
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(check, args, *p): p for p in todo}
        for f in cf.as_completed(futs):
            results[futs[f]] = f.result()
    counts = {}
    shown = 0
    for (d, spec, cfg), (status, diff) in sorted(results.items()):
        counts[status] = counts.get(status, 0) + 1
        name = os.path.relpath(os.path.join(d, cfg), args.dir)
        if status != 'same':
            print(f'{status:13s} {name}')
            if diff and shown < args.show:
                shown += 1
                print('\n'.join('    ' + l for l in diff[:40]))
    print('summary:', ', '.join(f'{k}={v}' for k, v in sorted(counts.items())))
    sys.exit(0 if counts.get('diff', 0) == 0 else 1)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Run every test of the tlc test binaries in its own process (robust against
crashes / runaway memory in a single test), in parallel, and summarize.

Usage: scripts/run_tests.py [--jobs N] [--timeout S] [--filter SUBSTR] [--bins a,b]
Writes a per-test report to target/test-report.txt (status, binary, test, first
failure line). Requires `cargo test --release -p tlc --no-run` to be current
(this script runs it first).
"""
import argparse, concurrent.futures as cf, json, os, re, signal, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.environ.get('CARGO_TARGET_DIR', os.path.join(ROOT, 'target'))


def build():
    out = subprocess.run(['cargo', 'test', '--release', '-p', 'tlc', '--no-run', '--message-format=json'],
                         cwd=ROOT, capture_output=True, text=True, env={**os.environ, 'CARGO_TARGET_DIR': TARGET})
    bins = {}
    for line in out.stdout.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if m.get('reason') == 'compiler-artifact' and m.get('executable') and m['profile'].get('test'):
            name = m['target']['name']
            if m['target']['kind'] == ['lib']:
                name = 'lib'
            bins[name] = m['executable']
    if out.returncode != 0:
        sys.stderr.write(out.stderr[-4000:])
        sys.exit(1)
    return bins


def list_tests(exe):
    out = subprocess.run([exe, '--list', '--format', 'terse'], capture_output=True, text=True).stdout
    ign = set(subprocess.run([exe, '--list', '--format', 'terse', '--ignored'], capture_output=True, text=True).stdout.splitlines())
    tests = []
    for l in out.splitlines():
        if l.endswith(': test'):
            tests.append((l[:-6], l in ign))
    return tests


def _killpg(pgid):
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def run_one(exe, test, timeout):
    # The test runs in its own session / process group so that on timeout the
    # whole tree (including spawned `tlc` / TLCWorker children) is killed, not
    # just the test binary. Output goes to temp files rather than pipes: a
    # grandchild inheriting a pipe would otherwise keep communicate() blocked
    # after the test binary exited or was killed.
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        p = subprocess.Popen([exe, '--exact', test, '--test-threads=1', '-q'], stdin=subprocess.DEVNULL,
                             stdout=fo, stderr=fe, start_new_session=True,
                             env={**os.environ, 'TLC_TEST_TIMEOUT': str(int(timeout))})
        try:
            p.wait(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            timed_out = True
        # Kill whatever is left of the group (on timeout: everything; on
        # normal exit: orphaned children the test leaked).
        _killpg(p.pid)
        try:
            # Bounded: a SIGKILLed process with a huge heap can take a long
            # time to be torn down; don't let that stall the run.
            p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            pass
        if timed_out:
            return 'TIMEOUT', ''
        fo.seek(0)
        fe.seek(0)
        stdout = fo.read().decode(errors='replace')
        stderr = fe.read().decode(errors='replace')
    out = stdout + stderr
    if p.returncode == 0 and re.search(r'test result: ok\. 1 passed', out):
        return 'PASS', ''
    if p.returncode < 0:
        return 'CRASH', f'signal {-p.returncode}'
    m = re.search(r"assertion failed: (.*)", out) or re.search(r"panicked at [^\n]*\n(.*)", out)
    return 'FAIL', (m.group(1) if m else out.strip().splitlines()[-1] if out.strip() else '')[:200]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--timeout', type=float, default=120)
    ap.add_argument('--filter', default='')
    ap.add_argument('--bins', default='')
    args = ap.parse_args()
    bins = build()
    sel = set(args.bins.split(',')) if args.bins else None
    jobs = []
    ignored = 0
    for name, exe in sorted(bins.items()):
        if sel and name not in sel:
            continue
        for t, ign in list_tests(exe):
            if args.filter and args.filter not in t:
                continue
            if ign:
                ignored += 1
                continue
            jobs.append((name, exe, t))
    results = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(run_one, exe, t, args.timeout): (name, t) for name, exe, t in jobs}
        for f in cf.as_completed(futs):
            name, t = futs[f]
            st, msg = f.result()
            results.append((st, name, t, msg))
    results.sort(key=lambda r: (r[1], r[2]))
    rep = os.path.join(TARGET, 'test-report.txt')
    with open(rep, 'w') as f:
        for st, name, t, msg in results:
            f.write(f'{st}\t{name}\t{t}\t{msg}\n')
    per = {}
    for st, name, _, _ in results:
        per.setdefault(name, {}).setdefault(st, 0)
        per[name][st] += 1
    for name, c in sorted(per.items()):
        print(f'{name:22s} ' + ' '.join(f'{k}={v}' for k, v in sorted(c.items())))
    tot = {}
    for st, *_ in results:
        tot[st] = tot.get(st, 0) + 1
    print('TOTAL', ' '.join(f'{k}={v}' for k, v in sorted(tot.items())), f'IGNORED={ignored}')
    print('report:', rep)


if __name__ == '__main__':
    main()

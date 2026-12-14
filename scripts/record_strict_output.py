#!/usr/bin/env python3
"""Record Java TLC's console output for the cases of
crates/tlc/tests/strict_output.rs (crates/tlc/tests/strict_output/<case>/,
run with the options in <case>/ARGS, with and without -tool) into
crates/tlc/tests/expected/strict/<case>[_tool].out/.exit.

Only run-dependent content is masked (the same rules as `normalize` in
strict_output.rs): the run directory (<DIR>), Java's temporary directory
(<TMP>) and the random names of its subdirectories (<N>), the location of
tla2tools.jar (<JAR>), the version banner and the "Running ..." line,
timestamps, durations ("Finished in", "Finished checking temporal
properties in"), rates and the fingerprint-collision probability.

usage: record_strict_output.py [case ...]   (default: every case)

env: JAVA (default: java), TLA2TOOLS_JAR (default: ../tla-rs-ref/jar/tla2tools.jar)
"""
import os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CASES = os.path.join(ROOT, 'crates', 'tlc', 'tests', 'strict_output')
EXPECTED = os.path.join(ROOT, 'crates', 'tlc', 'tests', 'expected', 'strict')
JAVA = os.environ.get('JAVA', 'java')
JAR = os.environ.get('TLA2TOOLS_JAR', os.path.join(ROOT, '..', 'tla-rs-ref', 'jar', 'tla2tools.jar'))
COMMON = ['-noGenerateSpecTE', '-fp', '0', '-seed', '1', '-workers', '1', '-deadlock']


def prepare(case, dst):
    """Copies case `case` to `dst` and adds its generated files."""
    shutil.copytree(os.path.join(CASES, case), dst)
    if case == 'mv_cfg':
        # One model value more than TLC supports (32768).
        with open(os.path.join(dst, 'MV.cfg'), 'w') as fh:
            fh.write('CONSTANT S = {' + ', '.join('m%d' % i for i in range(32769)) + '}\nINIT Init\nNEXT Next\n')


def normalize(text, run_dir):
    tmp = os.path.realpath(tempfile.gettempdir())
    out = []
    for line in text.replace(os.path.realpath(run_dir), '<DIR>').split('\n'):
        if line.startswith('TLC2 Version '):
            line = 'TLC2 Version <V>'
        elif line.startswith('Running '):
            line = 'Running <BANNER>'
        elif line.startswith('Parsing file '):
            line = line.replace(tmp, '<TMP>')
            line = re.sub(r'<TMP>/(tlc-)?\d+/', r'<TMP>/\1<N>/', line)
            line = re.sub(r'\(jar:file:.*!/', '(jar:file:<JAR>!/', line)
        line = re.sub(r'\d{4}-\d\d-\d\d \d\d:\d\d:\d\d', '<TIME>', line)
        line = re.sub(r'^Finished in \S+ at ', 'Finished in <DUR> at ', line)
        line = re.sub(r'^Finished checking temporal properties in \S+', 'Finished checking temporal properties in <DUR>', line)
        line = re.sub(r'\(\d[\d,]* (d?s)/min\)', r'(<N> \1/min)', line)
        line = re.sub(r'val = \S+', 'val = <P>', line)
        out.append(line)
    return '\n'.join(out)


def main():
    os.makedirs(EXPECTED, exist_ok=True)
    only = sys.argv[1:]  # optional case names (default: all)
    for case in sorted(os.listdir(CASES)):
        if only and case not in only:
            continue
        with open(os.path.join(CASES, case, 'ARGS')) as fh:
            args = fh.read().split()
        for suffix, extra in (('', []), ('_tool', ['-tool'])):
            with tempfile.TemporaryDirectory() as t:
                d = os.path.join(t, case)
                prepare(case, d)
                p = subprocess.run([JAVA, '-XX:+UseParallelGC', '-cp', JAR, 'tlc2.TLC'] + COMMON + extra + args,
                                   cwd=d, capture_output=True, text=True)
                text = normalize(p.stdout + p.stderr, d)
            with open(os.path.join(EXPECTED, case + suffix + '.out'), 'w') as fh:
                fh.write(text)
            with open(os.path.join(EXPECTED, case + suffix + '.exit'), 'w') as fh:
                fh.write('%d\n' % p.returncode)
            print(case + suffix, p.returncode)


if __name__ == '__main__':
    main()

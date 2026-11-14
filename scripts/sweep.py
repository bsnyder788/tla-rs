#!/usr/bin/env python3
"""Run the Rust TLC over every (spec, cfg) pair in a directory tree and cluster
the error messages. Usage: scripts/sweep.py <dir> [timeout_s]"""
import os, subprocess, sys, re, collections
root = sys.argv[1]; timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 10
tlc = os.path.join(os.path.dirname(__file__), '..', 'target', 'release', 'tlc')
res = collections.Counter(); examples = collections.defaultdict(list)
for d, _, files in os.walk(root):
    for f in sorted(files):
        if not f.endswith('.cfg'): continue
        spec = f[:-4] + '.tla'
        if not os.path.exists(os.path.join(d, spec)):
            # cfg variants like FooA.cfg for Foo.tla: try longest prefix
            cands = [x for x in files if x.endswith('.tla') and f.startswith(x[:-4])]
            if not cands: continue
            spec = max(cands, key=len)
        args = [tlc, '-deadlock', '-config', os.path.join(d, f), os.path.join(d, spec)]
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
            out = p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            res['TIMEOUT'] += 1; examples['TIMEOUT'].append(f); continue
        m = re.search(r'^Error: (.*)$', out, re.M)
        if 'panicked' in out:
            key = 'PANIC: ' + re.search(r"panicked at [^\n]*\n([^\n]*)", out).group(1)[:90]
        elif m:
            key = m.group(1)[:100]
            key = re.sub(r'line \d+, col \d+ to line \d+, col \d+', 'LOC', key)
            key = re.sub(r'`[^`]*\'', '`X\'', key)
        else:
            key = 'OK'
        res[key] += 1
        examples[key].append(os.path.relpath(os.path.join(d, f), root))
for k, n in res.most_common():
    print(f'{n:4d}  {k}   e.g. {", ".join(examples[k][:3])}')

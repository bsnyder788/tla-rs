#!/usr/bin/env python3
"""Generate crates/tla-front/src/intern_java.rs: the strings Java's static
initializers (and other fixed code paths) intern, in Java's order.

Java's `UniqueString` tokens come from a global counter, so the strings
interned by class initializers (SANY's built-in operator table, the parser's
operator table, the syntax-tree node names, TLC's TLCGet keys, ...) take
tokens before (or between) the strings of the spec. The port interns the same
tables at the same points (see `tla_front::intern`).

The tables are taken from a run of Java TLC with an instrumented
`util.InternTable` (see scripts/intern_tokens.py) that logs *every* intern
call (also of strings already interned) with its call stack, on the specs in
SPECS; each table is the de-duplicated sequence of the strings interned by
the call sites that match its predicate.

Usage: scripts/gen_intern_tables.py   (env: JAVA, TLA2TOOLS_JAR, JAVA_SRC)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import intern_tokens as it  # noqa: E402

OUT = os.path.join(ROOT, 'crates', 'tla-front', 'src', 'intern_java.rs')
MODEL = os.path.join(ROOT, 'crates', 'tlc', 'tests', 'test-model')
# (directory, spec, cfg): together they reach every table below.
SPECS = [('', 'Alias.tla', 'AliasLasso.cfg')]


def frames(stack):
    return stack.split(' ')


# name -> (doc, predicate on the call stack)
TABLES = [
    ('SANY_INIT', '`SANY.frontEndInitialize`: `Context` (`BuiltInOperators`, the null '
     'nodes, the built-in operators\' formal parameters)',
     lambda f: any(x.startswith('Context.<clinit>') for x in f)),
    ('PARSER_INIT', 'the first `TLAplusParser` (`FcnOp`, the `Operators` table, `At`)',
     lambda f: any(x.startswith('TLAplusParser.<init>') for x in f)),
    ('ST_CONSTANTS', '`SyntaxTreeConstants.<clinit>` (the node kind names), when the first '
     'non-terminal syntax tree node is created',
     lambda f: f[0].startswith('SyntaxTreeConstants.<clinit>')),
    ('GENERATOR_INIT', '`Generator.<clinit>` and `Generator.<init>` (semantic analysis of '
     'the first module)',
     lambda f: f[0].startswith('Generator.<clinit>') or f[0].startswith('Generator.<init>')
     or (f[0].startswith('LabelNode.<init>') and f[1].startswith('Generator.<init>'))),
    ('AST_CONSTANTS', '`ASTConstants.<clinit>` (the first expression the Generator visits)',
     lambda f: f[0].startswith('ASTConstants.<clinit>')),
    ('ACTION', '`Action.<clinit>`', lambda f: f[0].startswith('Action.<clinit>')),
    ('TLCGETSET', '`TLCGetSet.<clinit>`', lambda f: f[0].startswith('TLCGetSet.<clinit>')),
    ('RECORD_VALUE', '`RecordValue.<clinit>`', lambda f: f[0].startswith('RecordValue.<clinit>')),
    ('COUNTER_EXAMPLE', '`CounterExample.<clinit>`',
     lambda f: f[0].startswith('CounterExample.<clinit>')),
    ('PRINT_TLC_STATE', '`RecordValue.PrintTLCState.<clinit>`',
     lambda f: f[0].startswith('RecordValue$PrintTLCState.<clinit>')),
]


def java_all_log(d, spec, cfg):
    out = it.javac_patch()
    with tempfile.TemporaryDirectory() as tmp:
        log = os.path.join(tmp, 'all.log')
        cmd = [it.JAVA, '-XX:+UseParallelGC', f'-Dintern.log={log}', '-Dintern.all=1',
               '-Dintern.trace=1', '-cp', out + os.pathsep + it.JAR, 'tlc2.TLC',
               '-metadir', os.path.join(tmp, 'meta'), '-noGenerateSpecTE', '-fp', '0',
               '-workers', '1', '-config', cfg, spec]
        subprocess.run(cmd, cwd=os.path.join(MODEL, d), capture_output=True, timeout=300)
        rows = []
        for line in open(log, encoding='utf-8'):
            parts = line.rstrip('\n').split('\t')
            if len(parts) < 3:
                continue
            rows.append((parts[1], frames(parts[2])))
        return rows


# The Java classes TLC loads for modules of these names
# (`TLAClass.loadClass`: `tlc2.module.<name>`).
MODULE_CLASSES = ['_JsonTrace', '_Possible', '_TLCTrace', 'AnySet', 'Bags', 'FiniteSets', 'Integers',
                  'Json', 'Naturals', 'Randomization', 'Sequences', 'Strings', 'TLC',
                  'TLCBuiltInOverrides', 'TLCEval', 'TLCExt', 'TLCGetSet', 'TransitiveClosure']

LIST_OVERRIDES = r"""
import java.lang.reflect.*;
public class ListOverrides {
  public static void main(String[] args) throws Exception {
    for (String c : args) {
      Class<?> k;
      try { k = Class.forName("tlc2.module." + c); } catch (Throwable e) { continue; }
      StringBuilder b = new StringBuilder(c);
      for (Method m : k.getDeclaredMethods()) {
        int f = m.getModifiers();
        if (Modifier.isPublic(f) && Modifier.isStatic(f))
          b.append('\t').append(tlc2.tool.impl.TLARegistry.mapName(m.getName()));
      }
      System.out.println(b);
    }
  }
}
"""


def module_overrides():
    """`SpecProcessor.processModuleOverrides`: the names it interns for each
    module class (`TLARegistry.mapName` of its public static methods)."""
    d = os.path.join(it.CACHE, 'listoverrides')
    os.makedirs(d, exist_ok=True)
    src = os.path.join(d, 'ListOverrides.java')
    open(src, 'w').write(LIST_OVERRIDES)
    javac = os.path.join(os.path.dirname(it.JAVA), 'javac') if os.path.dirname(it.JAVA) else 'javac'
    subprocess.run([javac, '-nowarn', '-cp', it.JAR, '-d', d, src], check=True)
    out = subprocess.run([it.JAVA, '-cp', d + os.pathsep + it.JAR, 'ListOverrides'] + MODULE_CLASSES,
                         capture_output=True, text=True, check=True).stdout
    res = []
    for line in out.splitlines():
        parts = line.split('\t')
        names = []
        for n in parts[1:]:
            if n not in names:
                names.append(n)
        res.append((parts[0], sorted(names)))
    return res


def unescape(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c == '\\' and i + 1 < len(s):
            n = s[i + 1]
            out.append({'n': '\n', 't': '\t', 'r': '\r', '\\': '\\'}.get(n, n))
            i += 2
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def rust_str(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n') + '"'


def main():
    if not os.environ.get('INTERN_ALL_PATCH_OK'):
        # The all-calls instrumentation needs the trace variant of the patch.
        pass
    rows = []
    for d, spec, cfg in SPECS:
        rows += java_all_log(d, spec, cfg)
    lines = ['//! GENERATED by `scripts/gen_intern_tables.py` from a run of Java TLC with',
             '//! an instrumented `util.InternTable`; do not edit. The strings Java\'s',
             '//! class initializers (and other fixed code paths) intern, in order.', '']
    for name, doc, pred in TABLES:
        seen, tab = set(), []
        for s, f in rows:
            if pred(f):
                s = unescape(s)
                if s not in seen:
                    seen.add(s)
                    tab.append(s)
        if not tab:
            sys.exit(f'table {name}: no matching intern calls (add a spec that reaches it)')
        lines.append(f'/// {doc}.')
        lines.append(f'pub const {name}: &[&str] = &[')
        lines += [f'    {rust_str(s)},' for s in tab]
        lines.append('];')
        lines.append('')
    lines.append('/// `SpecProcessor.processModuleOverrides`: for a module whose name is that of')
    lines.append('/// a class in `tlc2.module`, the names (`TLARegistry.mapName`) of the class\'s')
    lines.append('/// public static methods. Java interns them in `getDeclaredMethods()` order,')
    lines.append('/// which is unspecified and varies between JVM runs; sorted here.')
    lines.append('pub const MODULE_OVERRIDES: &[(&str, &[&str])] = &[')
    for c, names in module_overrides():
        lines.append(f'    (')
        lines.append(f'        {rust_str(c)},')
        lines.append(f'        &[')
        lines += [f'            {rust_str(n)},' for n in names]
        lines.append(f'        ],')
        lines.append(f'    ),')
    lines.append('];')
    lines.append('')
    open(OUT, 'w', encoding='utf-8').write('\n'.join(lines))
    # The layout above is not rustfmt's (short tables fit on one line): format
    # it so the checked-in file is rustfmt-clean.
    subprocess.run(['rustfmt', '--edition', '2021', OUT], check=True)
    print(f'wrote {os.path.relpath(OUT, ROOT)}')


if __name__ == '__main__':
    main()

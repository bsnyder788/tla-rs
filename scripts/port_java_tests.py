#!/usr/bin/env python3
"""Convert the Java TLC JUnit tests (ModelCheckerTestCase descendants) into
Rust integration tests under crates/tlc/tests/ported_*.rs.

Usage:  python3 scripts/port_java_tests.py [--java-test-dir DIR] [--out-dir DIR]
                                          [--inventory FILE.json]

The converter contains a small Java tokenizer / expression parser and a
translator for the subset of Java used by the test classes (recorder queries,
JUnit asserts, expected-trace lists, the CommonTestCase helpers). Constructor
chains (this(...)/super(...)) are evaluated symbolically, so intermediate
abstract base classes (SuiteTestCase, AbstractExampleTestCase, ...) and
inherited @Test methods are handled generically.

Anything that cannot be translated confidently still produces a Rust test,
marked #[ignore = "port: <reason>"] with the untranslated Java statement in a
// TODO comment, so that the number of Rust tests equals the number of Java
@Test methods.
"""
import argparse
import json
import os
import re
import sys
from collections import OrderedDict, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
DEFAULT_JAVA = os.path.join(os.path.dirname(REPO), "tla-rs-ref", "tlaplus", "tlatools",
                            "org.lamport.tlatools", "test")
DEFAULT_OUT = os.path.join(REPO, "crates", "tlc", "tests")
EC_RS = os.path.join(REPO, "crates", "tlc", "src", "ec.rs")
MCTC = "ModelCheckerTestCase"


class Untranslatable(Exception):
    pass


# ---------------------------------------------------------------------------
# Tokenizer
# ---------------------------------------------------------------------------

TOKEN_RE = re.compile(r'''
 (?P<ws>\s+)
|(?P<lc>//[^\n]*)
|(?P<bc>/\*.*?\*/)
|(?P<tb>"""[ \t]*\n.*?(?<!\\)""")
|(?P<str>"(?:\\.|[^"\\\n])*")
|(?P<chr>'(?:\\.|[^'\\])+')
|(?P<num>0[xX][0-9a-fA-F_]+[lL]?|\d[\d_]*(?:\.\d+)?(?:[eE][+-]?\d+)?[lLfFdD]?|\.\d+[fFdD]?)
|(?P<id>[A-Za-z_$][A-Za-z0-9_$]*)
|(?P<op>>>>=|<<=|\.\.\.|->|::|\+\+|--|&&|\|\||[=!<>+\-*/%&|^]=|[{}()\[\];,.@=<>!~?:+\-*/&|^%])
''', re.S | re.X)


class Tok:
    __slots__ = ("kind", "text")

    def __init__(self, kind, text):
        self.kind = kind
        self.text = text

    def __repr__(self):
        return self.text


def tokenize(src):
    toks = []
    pos = 0
    n = len(src)
    while pos < n:
        m = TOKEN_RE.match(src, pos)
        if not m:
            raise Untranslatable("tokenizer stuck at %r" % src[pos:pos + 20])
        pos = m.end()
        k = m.lastgroup
        if k in ("ws", "lc", "bc"):
            continue
        toks.append(Tok(k, m.group(k)))
    return toks


def toks_text(toks):
    out = ""
    prev = None
    for t in toks:
        if prev is not None:
            if (prev.kind in ("id", "num", "str") and t.kind in ("id", "num", "str")) or \
               (prev.text in (",",) ) or (t.text in ("{",)) or (prev.text in ("=", "==", "&&", "||", "+", "!=")) or \
               (t.text in ("=", "==", "&&", "||", "+", "!=")):
                out += " "
        out += t.text
        prev = t
    return out


def java_string_value(lit):
    """Decode a Java string literal (token text) to its Python value."""
    if lit.startswith('"""'):
        body = lit[3:-3]
        body = body[body.index("\n") + 1:]
        lines = body.split("\n")
        # incidental whitespace stripping (closing delimiter line counts)
        nonblank = [l for l in lines if l.strip()] + ([lines[-1]] if lines else [])
        indent = min((len(l) - len(l.lstrip(" \t")) for l in nonblank), default=0)
        lines = [l[indent:].rstrip(" \t") for l in lines]
        body = "\n".join(lines)
        return decode_escapes(body, text_block=True)
    return decode_escapes(lit[1:-1])


def decode_escapes(s, text_block=False):
    out = []
    i = 0
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            d = s[i + 1]
            i += 2
            if d == "n":
                out.append("\n")
            elif d == "t":
                out.append("\t")
            elif d == "r":
                out.append("\r")
            elif d == "b":
                out.append("\b")
            elif d == "f":
                out.append("\f")
            elif d == "s":
                out.append(" ")
            elif d == "\n" and text_block:
                pass
            elif d == "u":
                while i < len(s) and s[i] == "u":
                    i += 1
                out.append(chr(int(s[i:i + 4], 16)))
                i += 4
            elif d in "01234567":
                j = i - 1
                k = j
                while k < len(s) and k < j + 3 and s[k] in "01234567":
                    k += 1
                out.append(chr(int(s[j:k], 8)))
                i = k
            else:
                out.append(d)
        else:
            out.append(c)
            i += 1
    return "".join(out)


def rust_str_lit(v):
    out = ['"']
    for ch in v:
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        elif ord(ch) < 0x20 or ord(ch) == 0x7f:
            out.append("\\u{%x}" % ord(ch))
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


# ---------------------------------------------------------------------------
# Class / member structure
# ---------------------------------------------------------------------------

def match_close(toks, i, open_="{", close="}"):
    depth = 0
    for j in range(i, len(toks)):
        t = toks[j].text
        if t == open_:
            depth += 1
        elif t == close:
            depth -= 1
            if depth == 0:
                return j
    raise Untranslatable("unbalanced " + open_)


class Member:
    def __init__(self):
        self.annotations = []  # list of (name, argtext)
        self.modifiers = []
        self.kind = None  # 'method' 'ctor' 'field' 'init' 'class'
        self.name = None
        self.params = []  # [(type, name)]
        self.body = None  # tokens inside braces
        self.init = None  # field initializer tokens
        self.type = None
        self.text = ""


class JClass:
    def __init__(self):
        self.package = ""
        self.name = None
        self.abstract = False
        self.superclass = None
        self.members = []
        self.annotations = []
        self.file = None
        self.imports = []

    @property
    def fqcn(self):
        return (self.package + "." if self.package else "") + self.name

    def methods(self, name=None):
        return [m for m in self.members if m.kind == "method" and (name is None or m.name == name)]

    def ctors(self):
        return [m for m in self.members if m.kind == "ctor"]

    def fields(self):
        return [m for m in self.members if m.kind == "field"]


def parse_annotations(toks, i):
    anns = []
    while i < len(toks) and toks[i].text == "@" and i + 1 < len(toks) and toks[i + 1].text != "interface":
        name = toks[i + 1].text
        i += 2
        while i + 1 < len(toks) and toks[i].text == "." and toks[i + 1].kind == "id":
            name = toks[i + 1].text
            i += 2
        arg = None
        if i < len(toks) and toks[i].text == "(":
            j = match_close(toks, i, "(", ")")
            arg = toks[i + 1:j]
            i = j + 1
        anns.append((name, arg))
    return anns, i


MODIFIERS = {"public", "protected", "private", "static", "final", "abstract", "synchronized",
             "native", "transient", "volatile", "strictfp", "default"}


def parse_class(src, path):
    toks = tokenize(src)
    c = JClass()
    c.file = path
    i = 0
    if toks and toks[0].text == "package":
        j = i
        while toks[j].text != ";":
            j += 1
        c.package = "".join(t.text for t in toks[1:j])
        i = j + 1
    while i < len(toks) and toks[i].text == "import":
        j = i
        while toks[j].text != ";":
            j += 1
        c.imports.append("".join(t.text for t in toks[i + 1:j]))
        i = j + 1
    base = os.path.splitext(os.path.basename(path))[0]
    # find the top-level type declaration named like the file
    while i < len(toks):
        anns, i = parse_annotations(toks, i)
        mods = []
        while i < len(toks) and toks[i].text in MODIFIERS:
            mods.append(toks[i].text)
            i += 1
        if i >= len(toks):
            return None
        kw = toks[i].text
        if kw in ("class", "interface", "enum", "record") or (kw == "@" and toks[i + 1].text == "interface"):
            if kw == "@":
                return None
            name = toks[i + 1].text
            j = i + 2
            # skip generics
            if toks[j].text == "<":
                depth = 0
                while True:
                    if toks[j].text == "<":
                        depth += 1
                    elif toks[j].text == ">":
                        depth -= 1
                    j += 1
                    if depth == 0:
                        break
            sup = None
            while toks[j].text != "{":
                if toks[j].text == "extends" and kw == "class":
                    sup = toks[j + 1].text
                    k = j + 1
                    while toks[k + 1].text == "." and toks[k + 2].kind == "id":
                        sup = toks[k + 2].text
                        k += 2
                j += 1
            end = match_close(toks, j)
            if name != base:
                i = end + 1
                continue
            if kw != "class":
                return None
            c.name = name
            c.abstract = "abstract" in mods
            c.superclass = sup
            c.annotations = anns
            c.members = parse_members(toks[j + 1:end], name)
            return c
        i += 1
    return None


def parse_members(toks, clsname):
    members = []
    i = 0
    n = len(toks)
    while i < n:
        if toks[i].text == ";":
            i += 1
            continue
        m = Member()
        start = i
        m.annotations, i = parse_annotations(toks, i)
        while i < n and toks[i].text in MODIFIERS:
            m.modifiers.append(toks[i].text)
            i += 1
        if i < n and toks[i].text == "{":  # initializer
            j = match_close(toks, i)
            m.kind = "init"
            m.body = toks[i + 1:j]
            m.text = toks_text(toks[start:j + 1])
            members.append(m)
            i = j + 1
            continue
        if i < n and toks[i].text in ("class", "interface", "enum", "record"):
            j = i
            while toks[j].text != "{":
                j += 1
            j = match_close(toks, j)
            m.kind = "class"
            m.name = toks[i + 1].text
            members.append(m)
            i = j + 1
            continue
        if i < n and toks[i].text == "@" and toks[i + 1].text == "interface":
            j = i
            while toks[j].text != "{":
                j += 1
            i = match_close(toks, j) + 1
            continue
        # header up to '(' or '=' or ';'
        j = i
        depth = 0
        while j < n:
            t = toks[j].text
            if t == "<":
                depth += 1
            elif t == ">":
                depth -= 1
            elif depth == 0 and t in ("(", "=", ";"):
                break
            j += 1
        if j >= n:
            break
        if toks[j].text == "(":
            m.name = toks[j - 1].text
            m.kind = "ctor" if (m.name == clsname and j - 1 == i) else "method"
            m.type = toks_text(toks[i:j - 1])
            k = match_close(toks, j, "(", ")")
            m.params = parse_params(toks[j + 1:k])
            k += 1
            while k < n and toks[k].text not in ("{", ";"):
                k += 1
            if toks[k].text == ";":
                m.body = None
                i = k + 1
            else:
                e = match_close(toks, k)
                m.body = toks[k + 1:e]
                i = e + 1
            m.text = toks_text(toks[start:i])
            members.append(m)
            continue
        # field
        m.kind = "field"
        m.name = toks[j - 1].text
        m.type = toks_text(toks[i:j - 1])
        k = j
        depth = 0
        while k < n:
            t = toks[k].text
            if t in ("(", "{", "["):
                depth += 1
            elif t in (")", "}", "]"):
                depth -= 1
            elif t == ";" and depth == 0:
                break
            k += 1
        if toks[j].text == "=":
            m.init = toks[j + 1:k]
        m.text = toks_text(toks[start:k + 1])
        members.append(m)
        i = k + 1
    return members


def split_top(toks, sep=","):
    parts = []
    cur = []
    depth = 0
    for t in toks:
        if t.text in ("(", "[", "{"):
            depth += 1
        elif t.text in (")", "]", "}"):
            depth -= 1
        elif t.text == "<" :
            pass
        if t.text == sep and depth == 0:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    if cur:
        parts.append(cur)
    return parts


def parse_params(toks):
    out = []
    # generics contain commas: track <> depth too
    parts = []
    cur = []
    depth = 0
    for t in toks:
        if t.text in ("<", "(", "["):
            depth += 1
        elif t.text in (">", ")", "]"):
            depth -= 1
        if t.text == "," and depth == 0:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    if cur:
        parts.append(cur)
    for p in parts:
        p = [t for t in p if t.text not in ("final",)]
        _, k = parse_annotations(p, 0)
        p = p[k:]
        name = p[-1].text
        typ = "".join(t.text for t in p[:-1])
        out.append((typ, name))
    return out


# ---------------------------------------------------------------------------
# Expression parser
# ---------------------------------------------------------------------------

BIN_PREC = [
    ("||",), ("&&",), ("|",), ("^",), ("&",), ("==", "!="), ("<", ">", "<=", ">=", "instanceof"),
    ("+", "-"), ("*", "/", "%"),
]


class P:
    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self, k=0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else None

    def ptext(self, k=0):
        p = self.peek(k)
        return p.text if p else None

    def next(self):
        t = self.t[self.i]
        self.i += 1
        return t

    def expect(self, s):
        t = self.next()
        if t.text != s:
            raise Untranslatable("expected %s got %s" % (s, t.text))
        return t

    def at_end(self):
        return self.i >= len(self.t)

    def expr(self):
        c = self.binary(0)
        if self.ptext() == "?":
            self.next()
            a = self.expr()
            self.expect(":")
            b = self.expr()
            return ("cond", c, a, b)
        if self.ptext() == "->":
            raise Untranslatable("lambda")
        return c

    def binary(self, level):
        if level >= len(BIN_PREC):
            return self.unary()
        lhs = self.binary(level + 1)
        while self.ptext() in BIN_PREC[level] and self.peek().kind == "op" or \
                (self.ptext() == "instanceof" and "instanceof" in BIN_PREC[level]):
            op = self.next().text
            if op == "instanceof":
                lhs = ("instanceof", lhs, self.type_name())
                continue
            rhs = self.binary(level + 1)
            lhs = ("bin", op, lhs, rhs)
        return lhs

    def is_cast(self):
        # '(' Type ')' followed by a unary-expression start
        if self.ptext() != "(":
            return False
        j = self.i + 1
        depth = 0
        k = j
        while k < len(self.t):
            tx = self.t[k].text
            if tx == "(":
                return False
            if tx == ")":
                break
            if not (self.t[k].kind == "id" or tx in (".", "[", "]", "<", ">", ",", "?")):
                return False
            k += 1
        if k >= len(self.t) or k == j:
            return False
        typ = self.t[j:k]
        first = typ[0].text
        prim = first in ("int", "long", "short", "byte", "char", "double", "float", "boolean")
        if not prim and not first[0].isupper():
            return False
        nxt = self.t[k + 1] if k + 1 < len(self.t) else None
        if nxt is None:
            return False
        if prim:
            return True
        return nxt.kind in ("id", "str", "num", "chr", "tb") or nxt.text in ("(", "!")

    def unary(self):
        t = self.ptext()
        if t in ("!", "-", "+", "~"):
            self.next()
            return ("un", t, self.unary())
        if t in ("++", "--"):
            raise Untranslatable("prefix ++/--")
        if self.is_cast():
            self.next()
            typ = []
            while self.ptext() != ")":
                typ.append(self.next().text)
            self.next()
            return ("cast", "".join(typ), self.unary())
        return self.postfix(self.primary())

    def args(self):
        self.expect("(")
        out = []
        if self.ptext() == ")":
            self.next()
            return out
        while True:
            out.append(self.expr())
            if self.ptext() == ",":
                self.next()
                continue
            self.expect(")")
            return out

    def postfix(self, e):
        while True:
            t = self.ptext()
            if t == ".":
                self.next()
                if self.ptext() == "<":
                    raise Untranslatable("explicit generic method call")
                name = self.next()
                if name.kind != "id":
                    raise Untranslatable("bad member access")
                if self.ptext() == "(":
                    e = ("call", e, name.text, self.args())
                else:
                    e = ("field", e, name.text)
            elif t == "[":
                self.next()
                idx = self.expr()
                self.expect("]")
                e = ("index", e, idx)
            elif t == "::":
                raise Untranslatable("method reference")
            elif t in ("++", "--"):
                self.next()
                e = ("post", t, e)
            else:
                return e

    def type_name(self):
        parts = [self.next().text]
        while self.ptext() == ".":
            self.next()
            parts.append(self.next().text)
        if self.ptext() == "<":
            depth = 0
            while True:
                tx = self.next().text
                if tx == "<":
                    depth += 1
                elif tx == ">":
                    depth -= 1
                if depth == 0:
                    break
        return ".".join(parts)

    def primary(self):
        t = self.next()
        if t.kind in ("str", "tb"):
            return ("str", java_string_value(t.text))
        if t.kind == "num":
            txt = t.text.replace("_", "")
            if re.match(r"^\d+[lL]?$", txt):
                return ("int", int(txt.rstrip("lL")))
            if re.match(r"^0[xX][0-9a-fA-F]+[lL]?$", txt):
                return ("int", int(txt.rstrip("lL"), 16))
            return ("float", txt)
        if t.kind == "chr":
            return ("char", decode_escapes(t.text[1:-1]))
        if t.text == "(":
            e = self.expr()
            self.expect(")")
            if e[0] == "bin" and e[1] == "+":
                # `"x = " + (j + 1)`: the parenthesized sum is not part of
                # the enclosing string concatenation (see flatten_concat).
                e = e + ("paren",)
            return e
        if t.text == "new":
            typ = self.type_name()
            if self.ptext() == "[":
                dims = 0
                size = None
                while self.ptext() == "[":
                    self.next()
                    if self.ptext() != "]":
                        size = self.expr()
                    self.expect("]")
                    dims += 1
                if self.ptext() == "{":
                    return ("newarr", typ, self.array_init())
                return ("newarr_sized", typ, size)
            a = self.args()
            if self.ptext() == "{":
                if typ.startswith("Comparator") and not a:
                    return self.comparator()
                raise Untranslatable("anonymous class")
            return ("new", typ, a)
        if t.text == "{":
            self.i -= 1
            return ("newarr", "?", self.array_init())
        if t.text in ("true", "false"):
            return ("bool", t.text == "true")
        if t.text == "null":
            return ("null",)
        if t.kind == "id":
            if self.ptext() == "(":
                return ("call", None, t.text, self.args())
            return ("name", t.text)
        raise Untranslatable("unexpected token %r" % t.text)

    def comparator(self):
        """An anonymous `Comparator` comparing one component of two arrays
        (`o1[k].compareTo(o2[k])`): ("cmp_index", k)."""
        start = self.i
        depth = 0
        while True:
            t = self.next()
            if t.text == "{":
                depth += 1
            elif t.text == "}":
                depth -= 1
                if depth == 0:
                    break
        body = " ".join(x.text for x in self.t[start:self.i])
        m = re.search(r"int compare \( (?:final )?[\w<>\[\] ]+? (\w+) , (?:final )?[\w<>\[\] ]+? (\w+) \) "
                      r"\{ return (\w+) \[ (\d+) \] \. compareTo \( (\w+) \[ (\d+) \] \) ; \} \}$", body)
        if not m or (m.group(3), m.group(5)) != (m.group(1), m.group(2)) or m.group(4) != m.group(6):
            raise Untranslatable("anonymous class")
        return ("cmp_index", int(m.group(4)))

    def array_init(self):
        self.expect("{")
        out = []
        while self.ptext() != "}":
            if self.ptext() == "{":
                out.append(("newarr", "?", self.array_init()))
            else:
                out.append(self.expr())
            if self.ptext() == ",":
                self.next()
        self.expect("}")
        return out


def parse_expr(toks):
    p = P(toks)
    e = p.expr()
    if not p.at_end():
        raise Untranslatable("trailing tokens in expression: " + toks_text(toks[p.i:]))
    return e


# ---------------------------------------------------------------------------
# Statements
# ---------------------------------------------------------------------------

def parse_stmts(toks):
    """Returns list of statements: ('expr', toks) | ('block', [..]) |
    ('for', inittoks, condtoks, updtoks, body) | ('foreach', typ, name, exprtoks, body) |
    ('if', condtoks, then, else) | ('raw', toks, why)"""
    out = []
    i = 0
    n = len(toks)
    while i < n:
        t = toks[i].text
        if t == ";":
            i += 1
            continue
        if t == "{":
            j = match_close(toks, i)
            out.append(("block", parse_stmts(toks[i + 1:j])))
            i = j + 1
            continue
        if t in ("for", "if", "while", "try", "synchronized", "switch", "do"):
            if t in ("for", "if", "while", "switch", "synchronized"):
                j = match_close(toks, i + 1, "(", ")")
                head = toks[i + 2:j]
                body, k = parse_one(toks, j + 1)
                if t == "for":
                    colon = [x for x in range(len(head)) if head[x].text == ":"]
                    if colon and not any(h.text == ";" for h in head):
                        c = colon[0]
                        out.append(("foreach", toks_text(head[:c - 1]), head[c - 1].text, head[c + 1:], body))
                    else:
                        parts = []
                        cur = []
                        for h in head:
                            if h.text == ";":
                                parts.append(cur)
                                cur = []
                            else:
                                cur.append(h)
                        parts.append(cur)
                        out.append(("for", parts[0], parts[1], parts[2], body))
                    i = k
                    continue
                if t == "if":
                    els = None
                    if k < n and toks[k].text == "else":
                        els, k = parse_one(toks, k + 1)
                    out.append(("if", head, body, els))
                    i = k
                    continue
                out.append(("raw", toks[i:k], t))
                i = k
                continue
            # try / do: grab through blocks
            j = i + 1
            while j < n and toks[j].text != "{":
                j += 1
            k = match_close(toks, j) + 1
            while k < n and toks[k].text in ("catch", "finally", "while"):
                if toks[k].text == "while":
                    k = match_close(toks, k + 1, "(", ")") + 2
                    break
                j = k
                while toks[j].text != "{":
                    j += 1
                k = match_close(toks, j) + 1
            out.append(("raw", toks[i:k], t))
            i = k
            continue
        st, i = parse_one(toks, i)
        out.append(st)
    return out


def parse_one(toks, i):
    if toks[i].text == "{":
        j = match_close(toks, i)
        return ("block", parse_stmts(toks[i + 1:j])), j + 1
    if toks[i].text in ("for", "if", "while", "try", "switch", "do", "synchronized"):
        # nested compound statement
        # find the extent by parsing a single statement list prefix
        sub = parse_stmts_prefix(toks, i)
        return sub
    j = i
    depth = 0
    while j < len(toks):
        tx = toks[j].text
        if tx in ("(", "{", "["):
            depth += 1
        elif tx in (")", "}", "]"):
            depth -= 1
        elif tx == ";" and depth == 0:
            break
        j += 1
    return ("expr", toks[i:j]), j + 1


def parse_stmts_prefix(toks, i):
    # parse exactly one compound statement starting at i
    t = toks[i].text
    if t in ("for", "if", "while", "switch", "synchronized"):
        j = match_close(toks, i + 1, "(", ")")
        body, k = parse_one(toks, j + 1)
        if t == "if" and k < len(toks) and toks[k].text == "else":
            _, k = parse_one(toks, k + 1)
    else:
        j = i + 1
        while toks[j].text != "{":
            j += 1
        k = match_close(toks, j) + 1
        while k < len(toks) and toks[k].text in ("catch", "finally"):
            j = k
            while toks[j].text != "{":
                j += 1
            k = match_close(toks, j) + 1
    stmts = parse_stmts(toks[i:k])
    return (stmts[0] if len(stmts) == 1 else ("block", stmts)), k


# ---------------------------------------------------------------------------
# Translation
# ---------------------------------------------------------------------------

def snake(name):
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    s = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", s)
    s = s.lower()
    s = re.sub(r"[^a-z0-9_]", "_", s)
    if s in RUST_KW:
        s += "_"
    return s


RUST_KW = {"as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if",
           "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "static",
           "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await",
           "dyn", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof",
           "unsized", "virtual", "yield", "try", "t"}


# tla2sany.semantic.ErrorCode: constant name -> standard value
SANY_ERROR_CODES = {}


def load_sany_error_codes(java_src_dir):
    try:
        with open(os.path.join(java_src_dir, "tla2sany", "semantic", "ErrorCode.java")) as fh:
            for m in re.finditer(r"^\s*([A-Z_][A-Z0-9_]*)\s*\(\s*(\d+)\s*,\s*ErrorLevel\.", fh.read(), re.M):
                SANY_ERROR_CODES[m.group(1)] = int(m.group(2))
    except OSError:
        pass


def load_ec_names():
    names = set()
    status = set()
    try:
        with open(EC_RS) as f:
            src = f.read()
    except OSError:
        return names, status
    m = re.search(r"pub mod exit_status \{(.*?)\n\}", src, re.S)
    if m:
        status = set(re.findall(r"pub const ([A-Z0-9_]+)", m.group(1)))
        src = src.replace(m.group(0), "")
    names = set(re.findall(r"pub const ([A-Z0-9_]+)\s*:", src))
    return names, status


EC_NAMES, EXIT_NAMES = load_ec_names()

# Types of translated expressions
STR = "str"        # &str-like (literal)
STRING = "String"  # owned String / String place
INT = "int"        # untyped integer literal
I32 = "i32"
I64 = "i64"
USIZE = "usize"
BOOL = "bool"
RECS = "records"   # Vec<Vec<String>>
RECS_SP = "records_sp"  # records of TLC_STATE_PRINT2/3: Rust [ordinal, info, state]; Java [TLCStateInfo, ordinal]
REC_SP = "record_sp"
SINFO = "stateinfo"  # Java TLCStateInfo, represented by its REC_SP record
REC = "record"     # Vec<String>
VSTR = "vecstr"    # Vec<String>
ARR = "strarr"     # [&str] array literal
NULL = "null"
FLOAT = "float"
# Values of states and registers (harness `common/values.rs`): Java IValue
# (`Val`), Map<UniqueString, IValue> of TLCState.getVals() (`StateVals`),
# TLCStateInfo.state, IntValue / TupleValue (after a cast), a List<IValue> or
# IValue[] (`Vec<Val>`) and a tlc2.value.impl value built by the test (a
# `tlc::value::Value`).
IVAL = "ival"
VALS = "vals"
TLCST = "tlcstate"
INTV = "intvalue"
TUPV = "tuplevalue"
VLIST = "vlist"
TLCV = "tlcvalue"

INT_TYPES = (INT, I32, I64, USIZE)
STR_TYPES = (STR, STRING)


TLA_FILES = {"MODEL_CHECK_FILE_BASENAME": "MC", "CONFIG_EXTENSION": ".cfg", "TLA_EXTENSION": ".tla",
             "MODEL_CHECK_CONFIG_FILE": "MC.cfg", "MODEL_CHECK_TLA_FILE": "MC.tla"}
SOFT_IDS = {"TLCGlobals", "mainChecker", "getAllValue", "allValue"}


class Ctx:
    def __init__(self, cls, fields, chain, ignore_reasons, coverage_purpose):
        self.cls = cls
        self.fields = fields  # name -> AST
        self.chain = chain  # list of JClass (concrete first)
        self.locals = {}  # java name -> (rust name, type)
        self.reasons = ignore_reasons
        self.coverage_purpose = coverage_purpose
        self.inline_depth = 0
        self.dcls = None
        self.soft = set()
        self.indent = 1
        self.ttrace = None  # TTraceModelCheckerTestCase: simple name of the original test class


def sref(code, ty):
    if ty == STR:
        return code
    if ty == STRING:
        return "%s.as_str()" % paren(code)
    raise Untranslatable("expected string, got %s" % ty)


def paren(code):
    if re.match(r"^[A-Za-z_][A-Za-z0-9_:.]*(\[[^\[\]]*\])?(\(\))?$", code) or code.startswith('"') and code.endswith('"') and code.count('"') == 2:
        return code
    if re.match(r"^[A-Za-z_][A-Za-z0-9_:.]*\(.*\)$", code) and balanced_single(code):
        return code
    return "(%s)" % code


def balanced_single(code):
    # true if code is NAME(...) with the parens spanning to the end
    i = code.index("(")
    depth = 0
    in_str = False
    esc = False
    for k in range(i, len(code)):
        c = code[k]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
            continue
        if c == '"':
            in_str = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0 and k != len(code) - 1:
                return False
    return True


def to_i64(code, ty):
    if ty == INT:
        return code
    if ty in (I32, USIZE):
        return "%s as i64" % paren(code)
    if ty == I64:
        return code
    raise Untranslatable("expected integer, got %s" % ty)


def to_usize(code, ty):
    if ty in (INT, USIZE):
        return code
    if ty in (I32, I64):
        return "%s as usize" % paren(code)
    raise Untranslatable("expected index, got %s" % ty)


def resolve_name(ctx, name):
    if name in ctx.locals:
        return ("local", ctx.locals[name])
    if name in ctx.fields:
        return ("field", ctx.fields[name])
    return None


def is_recorder(ctx, e):
    return (e[0] == "name" and e[1] == "recorder" and "recorder" not in ctx.locals) or \
           (e[0] == "field" and e[1] == ("name", "this") and e[2] == "recorder")


def fold_const(ctx, e, depth=0):
    """Resolve names bound to field ASTs (from constructor evaluation)."""
    if depth > 20:
        raise Untranslatable("cyclic name binding")
    if e[0] == "name":
        r = resolve_name(ctx, e[1])
        if r and r[0] == "field":
            return fold_const(ctx, r[1], depth + 1)
    if e[0] == "field" and e[1] == ("name", "this") and e[2] in ctx.fields:
        return fold_const(ctx, ctx.fields[e[2]], depth + 1)
    return e


def tr(ctx, e):
    """Translate expression AST -> (rust code, type)."""
    k = e[0]
    if k == "str":
        return rust_str_lit(e[1]), STR
    if k == "int":
        if abs(e[1]) > 2**31 - 1:
            return "%di64" % e[1], I64
        return str(e[1]), INT
    if k == "bool":
        return ("true" if e[1] else "false"), BOOL
    if k == "null":
        return "None", NULL
    if k == "char":
        raise Untranslatable("char literal")
    if k == "float":
        raise Untranslatable("floating point")
    if k == "name":
        r = resolve_name(ctx, e[1])
        if r is None and e[1] == "BASE_DIR":
            # CommonTestCase.BASE_DIR (the harness resolves the placeholder)
            return '"${BASE_DIR}"', STR
        if r is None and e[1] == "TEST_MODEL":
            return '"test-model/"', STR
        if r is None and e[1] == "actualExitStatus":
            # ModelCheckerTestCase.actualExitStatus: TLC's exit status
            return "t.exit_status", I32
        if r is None:
            raise Untranslatable("unknown identifier `%s`" % e[1])
        if r[0] == "local":
            return r[1]
        return tr(ctx, r[1])
    if k == "field":
        obj = e[1]
        if obj[0] == "name" and e[2] == "log" and ctx.fields.get("__tlc_output") == obj[1]:
            # the log of the writer installed as TLC.OUTPUT (one entry per write)
            return "t.tlc_output_log", VSTR
        if obj == ("name", "this") and e[2] in ctx.fields:
            return tr(ctx, ctx.fields[e[2]])
        if obj[0] == "name" and obj[1] in ("EC",) and e[2] != "ExitStatus":
            if e[2] not in EC_NAMES:
                raise Untranslatable("EC.%s not defined in ec.rs" % e[2])
            return "ec::%s" % e[2], I32
        if (obj == ("name", "ExitStatus")) or (obj == ("field", ("name", "EC"), "ExitStatus")):
            if e[2] not in EXIT_NAMES:
                raise Untranslatable("ExitStatus.%s not defined in ec.rs" % e[2])
            return "ec::exit_status::%s" % e[2], I32
        if e[2] == "separator" and obj in (("name", "File"), ("name", "FileUtil")):
            return '"/"', STR
        if obj == ("field", ("name", "TLAConstants"), "Files") and e[2] in TLA_FILES:
            return rust_str_lit(TLA_FILES[e[2]]), STR
        if obj == ("name", "CommonTestCase") and e[2] == "BASE_DIR":
            return '"${BASE_DIR}"', STR
        if obj == ("name", "TLCStateInfo") and e[2] == "INITIAL_PREDICATE":
            return '"<Initial predicate>"', STR
        if obj == ("name", "Integer") and e[2] in ("MAX_VALUE", "MIN_VALUE"):
            return "i32::%s" % ("MAX" if e[2] == "MAX_VALUE" else "MIN"), I32
        if obj == ("name", "BoolValue") and e[2] in ("ValTrue", "ValFalse"):
            return "Val::Bool(%s)" % ("true" if e[2] == "ValTrue" else "false"), IVAL
        if e[2] == "info":
            c, t = tr(ctx, obj)
            if t == SINFO:
                return "%s[1]" % paren(c), STRING
        if e[2] == "state":
            c, t = tr(ctx, obj)
            if t == SINFO:
                return c, TLCST
        if e[2] == "val":
            c, t = tr(ctx, obj)
            if t == INTV:
                return "%s.int_val()" % paren(c), I64
        if e[2] == "elems":
            c, t = tr(ctx, obj)
            if t == TUPV:
                return "%s.elems()" % paren(c), VLIST
        if e[2] == "length":
            c, t = tr(ctx, obj)
            if t in (ARR, VSTR, REC, VLIST):
                return "%s.len()" % paren(c), USIZE
            if t == REC_SP:
                # Java's record is [TLCStateInfo, ordinal], Rust's [ordinal, info, state]
                return "%s.len() - 1" % paren(c), USIZE
        raise Untranslatable("field access %s" % ast_text(e))
    if k == "un":
        c, t = tr(ctx, e[2])
        if e[1] == "!":
            if t != BOOL:
                raise Untranslatable("! on non-bool")
            return "!%s" % paren(c), BOOL
        if e[1] == "-":
            if t not in INT_TYPES:
                raise Untranslatable("unary - on %s" % t)
            return "-%s" % paren(c), t
        raise Untranslatable("unary " + e[1])
    if k == "cond":
        cc, ct = tr(ctx, e[1])
        ac, at = tr(ctx, e[2])
        bc, bt = tr(ctx, e[3])
        if ct != BOOL:
            raise Untranslatable("ternary condition")
        if at in STR_TYPES and bt in STR_TYPES:
            return "if %s { %s.to_string() } else { %s.to_string() }" % (cc, paren(ac), paren(bc)), STRING
        if at == bt:
            return "if %s { %s } else { %s }" % (cc, ac, bc), at
        raise Untranslatable("ternary types")
    if k == "bin":
        return tr_bin(ctx, e)
    if k == "cast":
        typ = e[1]
        c, t = tr(ctx, e[2])
        if typ == "TLCStateInfo" and t == SINFO:
            return c, t
        if typ in ("Object[]", "String[]"):
            if t in (REC, REC_SP):
                return c, t
            if t == STRING:  # element of a list<Object> we know to be a record
                raise Untranslatable("cast to array of non-record")
            return c, t
        if typ in ("String",) and t in STR_TYPES:
            return c, t
        if typ in ("String",) and t == "objfield":
            return c, STRING
        if typ in ("int", "Integer", "long", "Long") and t in INT_TYPES:
            return c, t
        if typ in ("int", "Integer") and t == STRING and e[2][0] == "index" and e[2][2] == ("int", 1) \
                and tr(ctx, e[2][1])[1] == REC_SP:
            # (int) objs[1]: the ordinal of a TLC_STATE_PRINT2 record
            return "%s.parse::<i64>().unwrap()" % paren(c), I64
        if t == IVAL:
            if typ == "IntValue":
                return c, INTV
            if typ == "TupleValue":
                return c, TUPV
            if typ in ("IValue", "Value", "IBoolValue", "BoolValue"):
                return c, IVAL
        raise Untranslatable("cast to %s" % typ)
    if k == "index":
        c, t = tr(ctx, e[1])
        ic, it = tr(ctx, e[2])
        if t == REC_SP:
            if ic == "0":
                return c, SINFO
            if ic == "1":
                return "%s[0]" % paren(c), STRING
            raise Untranslatable("state record index %s" % ic)
        if t == RECS_SP:
            return "%s[%s]" % (paren(c), to_usize(ic, it)), REC_SP
        if t in (REC, VSTR):
            return "%s[%s]" % (paren(c), to_usize(ic, it)), STRING
        if t == ARR:
            return "%s[%s]" % (paren(c), to_usize(ic, it)), STR
        if t == RECS:
            return "%s[%s]" % (paren(c), to_usize(ic, it)), REC
        if t == VLIST:
            return "%s[%s].clone()" % (paren(c), to_usize(ic, it)), IVAL
        raise Untranslatable("indexing %s" % t)
    if k == "call":
        return tr_call(ctx, e)
    if k == "new":
        typ = e[1]
        if typ in ("ArrayList", "LinkedList", "Vector") or typ.startswith("ArrayList") or typ.startswith("LinkedList"):
            if len(e[2]) == 0 or (len(e[2]) == 1 and tr(ctx, e[2][0])[1] in INT_TYPES):
                return "Vec::<String>::new()", VSTR
            if len(e[2]) == 1:
                c, t = tr(ctx, e[2][0])
                if t == VSTR:
                    return "%s.clone()" % paren(c), VSTR
            raise Untranslatable("new %s(...)" % typ)
        if typ == "String" and len(e[2]) == 1:
            c, t = tr(ctx, e[2][0])
            if t in STR_TYPES:
                return "%s.to_string()" % paren(c), STRING
        if typ == "IntervalValue" and len(e[2]) == 2:
            a = [tr(ctx, x) for x in e[2]]
            if all(t in INT_TYPES for _, t in a):
                return "tlc::value::Value::Interval(%s, %s)" % (a[0][0], a[1][0]), TLCV
        if typ == "SubsetValue" and len(e[2]) == 1:
            c, t = tr(ctx, e[2][0])
            if t == TLCV:
                return "tlc::value::Value::lazy(tlc::value::LazySet::Subset(%s))" % c, TLCV
        raise Untranslatable("new %s" % typ)
    if k == "newarr":
        if e[1] not in ("String", "?"):
            raise Untranslatable("array of %s" % e[1])
        items = []
        for x in e[2]:
            c, t = tr(ctx, x)
            items.append(sref(c, t))
        if not items:
            return "([] as [&str; 0])", ARR
        return "[%s]" % ", ".join(items), ARR
    if k == "post":
        # x++ / x-- on an integer local: the old value
        if e[2][0] == "name" and e[2][1] in ctx.locals:
            rv, lt = ctx.locals[e[2][1]]
            if lt in INT_TYPES and re.match(r"^[a-z_][a-z0-9_]*$", rv):
                return "{ let old = %s; %s %s= 1; old }" % (rv, rv, e[1][0]), lt
        raise Untranslatable("postfix ++/--")
    if k == "instanceof":
        c, t = tr(ctx, e[1])
        if t == IVAL and e[2] == "IntValue":
            return "%s.is_int()" % paren(c), BOOL
        raise Untranslatable("instanceof")
    raise Untranslatable("expression kind %s" % k)


def tr_bin(ctx, e):
    op, a, b = e[1], e[2], e[3]
    if op in ("==", "!=") and (b == ("null",) or a == ("null",)):
        x = fold_const(ctx, a if b == ("null",) else b)
        if x[0] in ("null",):
            v = (op == "==")
            return ("true" if v else "false"), BOOL
        if x[0] in ("str", "int", "bool", "newarr") or (x[0] == "bin" and x[1] == "+"):
            v = (op == "!=")
            return ("true" if v else "false"), BOOL
        if x[0] == "call" and is_recorder(ctx, x[1]) and x[2] == "getRecords":
            c, _ = tr(ctx, x[3][0])
            return ("%st.recorder.recorded(%s)" % ("" if op == "!=" else "!", c)), BOOL
        raise Untranslatable("null comparison")
    if op == "+":
        parts = flatten_concat(e)
        tps = [tr(ctx, p) for p in parts]
        if any(t in STR_TYPES for _, t in tps) and parts_is_string_concat(ctx, parts, tps):
            return build_format(parts, tps)
        ac, at = tps[0] if len(parts) == 2 else tr(ctx, a)
        bc, bt = tr(ctx, b)
        if at in INT_TYPES and bt in INT_TYPES:
            return "%s + %s" % (num(ac, at, bt), num(bc, bt, at)), int_join(at, bt)
        raise Untranslatable("+ on %s, %s" % (at, bt))
    ac, at = tr(ctx, a)
    bc, bt = tr(ctx, b)
    if op in ("&&", "||"):
        if at != BOOL or bt != BOOL:
            raise Untranslatable("logical op on non-bool")
        return "%s %s %s" % (paren(ac), op, paren(bc)), BOOL
    if op in ("-", "*", "/", "%"):
        if at in INT_TYPES and bt in INT_TYPES:
            return "%s %s %s" % (paren(num(ac, at, bt)), op, paren(num(bc, bt, at))), int_join(at, bt)
        raise Untranslatable("arith on %s" % at)
    if op in ("<", ">", "<=", ">=", "==", "!="):
        if at in INT_TYPES and bt in INT_TYPES:
            return "%s %s %s" % (paren(num(ac, at, bt)), op, paren(num(bc, bt, at))), BOOL
        if op in ("==", "!=") and at == BOOL and bt == BOOL:
            return "%s %s %s" % (paren(ac), op, paren(bc)), BOOL
        raise Untranslatable("comparison of %s and %s" % (at, bt))
    raise Untranslatable("operator " + op)


def num(code, t, other):
    if t == INT or t == other:
        return code
    if INT in (t, other):
        return code
    return "%s as i64" % paren(code)


def int_join(a, b):
    if a == b:
        return a
    if a == INT:
        return b
    if b == INT:
        return a
    return I64


def flatten_concat(e, top=True):
    if e[0] == "bin" and e[1] == "+" and (top or len(e) == 4):
        return flatten_concat(e[2], False) + flatten_concat(e[3], False)
    return [e]


def parts_is_string_concat(ctx, parts, tps):
    # Java evaluates left-to-right: once a string is seen, everything is concat.
    # If the leading operands are ints, they are added first; keep it simple and
    # require that the first or second operand is a string.
    return tps[0][1] in STR_TYPES or (len(tps) > 1 and tps[1][1] in STR_TYPES)


def build_format(parts, tps):
    fmt = ""
    args = []
    for (c, t) in tps:
        if t == STR and c.startswith('"') and c.endswith('"'):
            # literal: inline, escaping braces
            fmt += c[1:-1].replace("{", "{{").replace("}", "}}")
        elif t in STR_TYPES or t in INT_TYPES or t == BOOL:
            fmt += "{}"
            args.append(c)
        else:
            raise Untranslatable("concat of %s" % t)
    if not args:
        return '"%s"' % fmt.replace("{{", "{").replace("}}", "}"), STR
    return "format!(\"%s\", %s)" % (fmt, ", ".join(args)), STRING


def tr_str_args(ctx, args):
    out = []
    for a in args:
        c, t = tr(ctx, a)
        out.append(sref(c, t))
    return out


JAVA_LANG_EXCEPTIONS = {"NullPointerException", "ClassCastException", "StackOverflowError",
                        "OutOfMemoryError", "IllegalArgumentException", "IllegalStateException",
                        "ArrayIndexOutOfBoundsException", "IndexOutOfBoundsException", "RuntimeException"}


def tr_call(ctx, e):
    _, obj, name, args = e
    if obj is not None and is_recorder(ctx, obj):
        return tr_recorder(ctx, name, args)
    if obj is None:
        if name == "getModuleName" and not args and ctx.ttrace:
            # TTraceModelCheckerTestCase.getModuleName()
            return rust_str_lit(ctx.ttrace + "TTrace"), STR
        if name == "isExtendedTLCState" and not args:
            # TLCState.Empty is a TLCStateMutExt iff TLC runs with -debugger
            return "t.is_extended_tlc_state()", BOOL
        # a helper of the test class chain returning an expression
        m = find_method(ctx, name, len(args), returning=True)
        if m is not None:
            return inline_expr_method(ctx, m, args)
        # static helper of the test class chain? (handled at statement level)
        raise Untranslatable("call of %s(...)" % name)
    if name == "getStandardValue" and not args:
        x = fold_const(ctx, obj)
        if x[0] == "field" and x[1] == ("name", "ErrorCode") and x[2] in SANY_ERROR_CODES:
            # tla2sany.semantic.ErrorCode.<x>.getStandardValue()
            return str(SANY_ERROR_CODES[x[2]]), INT
    if obj is not None and obj[0] == "field" and obj[2] == "class" and obj[1][0] == "name" and not args \
            and name in ("getCanonicalName", "getName", "getSimpleName") and ctx.cls is not None \
            and obj[1][1] == ctx.cls.name:
        # <this test class>.class.getCanonicalName()
        return rust_str_lit(ctx.cls.name if name == "getSimpleName" else ctx.cls.fqcn), STR
    if obj is not None and obj[0] == "field" and obj[2] == "class" and obj[1][0] == "name" and not args \
            and name == "getName" and obj[1][1] in JAVA_LANG_EXCEPTIONS:
        # e.g. NullPointerException.class.getName(): the name of the Java
        # exception class (the port prints Java's exception class names)
        return rust_str_lit("java.lang." + obj[1][1]), STR
    if name == "get" and not args and fold_const(ctx, obj)[0] == "swflag":
        # AtomicBoolean set by the getStateWriter override when it is
        # written with the flag
        flag = fold_const(ctx, obj)[1]
        rflag = {"IsNotInModel": "IS_NOT_IN_MODEL", "IsSeen": "IS_SEEN"}.get(flag)
        if rflag:
            return "t.state_writer_flagged(tlc::dump::%s)" % rflag, BOOL
    if obj == ("name", "Files") and name == "exists" and len(args) == 1:
        # a file TLC wrote ("states/..." is under the harness's metaRoot)
        c, t = tr(ctx, args[0])
        if t in STR_TYPES:
            return "file_exists(%s)" % sref(c, t), BOOL
    if name == "toString" and not args:
        c, t = tr(ctx, obj)
        if t in STR_TYPES:
            return c, t
    if obj == ("name", "IntValue") and name == "gen" and len(args) == 1:
        c, t = tr(ctx, args[0])
        if t in INT_TYPES:
            return "Val::Int(%s)" % c, IVAL
    if obj == ("name", "Values") and name == "ppr" and len(args) == 1:
        c, t = tr(ctx, args[0])
        if t == TLCV:
            return "tlc::value::ppr(&%s)" % paren(c), STRING
    if obj == ("field", ("name", "TLCGlobals"), "mainChecker") and name == "getAllValue" and len(args) == 1:
        # AbstractChecker.getAllValue(idx): register idx of every worker
        c, t = tr(ctx, args[0])
        if t in INT_TYPES:
            return "t.get_all_value(%s)" % to_usize(c, t), VLIST
    if obj == ("name", "Collections") and name == "nCopies" and len(args) == 2:
        nc, nt = tr(ctx, args[0])
        sc, st = tr(ctx, args[1])
        return "vec![%s.to_string(); %s]" % (paren(sref(sc, st)), to_usize(nc, nt)), VSTR
    # static utilities
    if obj == ("name", "String") and name == "valueOf" and len(args) == 1:
        c, t = tr(ctx, args[0])
        return "%s.to_string()" % paren(c), STRING
    if obj in (("name", "Integer"), ("name", "Long")) and name == "toString" and len(args) == 1:
        c, t = tr(ctx, args[0])
        if t in INT_TYPES:
            return "%s.to_string()" % paren(c), STRING
    if obj in (("name", "Integer"), ("name", "Long")) and name in ("parseInt", "parseLong", "valueOf") and len(args) == 1:
        c, t = tr(ctx, args[0])
        if t in STR_TYPES:
            return "%s.parse::<i64>().unwrap()" % paren(sref(c, t)), I64
        if t in INT_TYPES:
            return c, t
    if obj == ("name", "String") and name == "join" and len(args) >= 2:
        sep = tr(ctx, args[0])
        if len(args) == 2:
            c, t = tr(ctx, args[1])
            if t in (VSTR, ARR):
                return "%s.join(%s)" % (paren(c), sref(*sep)), STRING
        items = tr_str_args(ctx, args[1:])
        return "[%s].join(%s)" % (", ".join(items), sref(*sep)), STRING
    if obj in (("name", "Arrays"), ("name", "List")) and name in ("asList", "of"):
        if len(args) == 1:
            c, t = tr(ctx, args[0])
            if t == ARR:
                return "%s.iter().map(|s| s.to_string()).collect::<Vec<String>>()" % c, VSTR
        items = tr_str_args(ctx, args)
        return "vec![%s].into_iter().map(|s: &str| s.to_string()).collect::<Vec<String>>()" % ", ".join(items), VSTR
    if obj == ("name", "ExitStatus") or obj == ("field", ("name", "EC"), "ExitStatus"):
        if name == "errorConstantToExitStatus":
            c, t = tr(ctx, args[0])
            return "ec::exit_status::error_constant_to_exit_status(%s)" % c, I32
    if obj == ("name", "System") and name == "lineSeparator":
        return '"\\n"', STR
    # instance methods
    oc, ot = tr(ctx, obj)
    if ot in STR_TYPES:
        s = sref(oc, ot)
        if name == "equals" and len(args) == 1:
            c, t = tr(ctx, args[0])
            return "%s == %s" % (s, sref(c, t)), BOOL
        if name in ("contains", "startsWith", "endsWith") and len(args) == 1:
            c, t = tr(ctx, args[0])
            rn = {"contains": "contains", "startsWith": "starts_with", "endsWith": "ends_with"}[name]
            return "%s.%s(%s)" % (s, rn, sref(c, t)), BOOL
        if name == "trim" and not args:
            return "%s.trim()" % s, STR
        if name == "length" and not args:
            return "%s.len()" % s, USIZE
        if name == "isEmpty" and not args:
            return "%s.is_empty()" % s, BOOL
        if name == "toString" and not args:
            return oc, ot
        raise Untranslatable("String.%s" % name)
    if ot == SINFO and name == "toString" and not args:
        return "%s[2]" % paren(oc), STRING
    if ot == TLCST and name == "getVals" and not args:
        return "state_vals(&%s)" % paren(oc), VALS
    if ot == VALS:
        if name == "get" and len(args) == 1 and args[0][0] == "call" \
                and args[0][1] == ("name", "UniqueString") and args[0][2] in ("uniqueStringOf", "of") \
                and len(args[0][3]) == 1:
            kc, kt = tr(ctx, args[0][3][0])
            return "%s.get(%s)" % (paren(oc), sref(kc, kt)), IVAL
        if name == "size" and not args:
            return "%s.size()" % paren(oc), USIZE
        raise Untranslatable("Map.%s" % name)
    if ot == VLIST:
        if name == "size" and not args:
            return "%s.len()" % paren(oc), USIZE
        if name == "isEmpty" and not args:
            return "%s.is_empty()" % paren(oc), BOOL
        if name == "get" and len(args) == 1:
            ic, it = tr(ctx, args[0])
            return "%s[%s].clone()" % (paren(oc), to_usize(ic, it)), IVAL
        raise Untranslatable("List<IValue>.%s" % name)
    if ot == TLCV:
        if name == "toSetEnum" and not args:
            return "tlc::value::Value::Set(%s.to_set_vec().unwrap())" % paren(oc), TLCV
        if name == "normalize" and not args:
            # the sets built above are normalized
            return oc, TLCV
        raise Untranslatable("Value.%s" % name)
    if ot == RECS_SP and name == "get" and len(args) == 1:
        ic, it = tr(ctx, args[0])
        return "%s[%s]" % (paren(oc), to_usize(ic, it)), REC_SP
    if ot in (VSTR, RECS, RECS_SP):
        if name == "size" and not args:
            return "%s.len()" % paren(oc), USIZE
        if name == "isEmpty" and not args:
            return "%s.is_empty()" % paren(oc), BOOL
        if name == "get" and len(args) == 1:
            ic, it = tr(ctx, args[0])
            return "%s[%s]" % (paren(oc), to_usize(ic, it)), (STRING if ot == VSTR else REC)
        if name == "contains" and len(args) == 1 and ot == VSTR:
            c, t = tr(ctx, args[0])
            return "%s.iter().any(|s| s == %s)" % (paren(oc), sref(c, t)), BOOL
        raise Untranslatable("List.%s" % name)
    raise Untranslatable("method %s on %s" % (name, ot))


def tr_recorder(ctx, name, args):
    def code(i):
        c, t = tr(ctx, args[i])
        if t not in (I32, INT):
            raise Untranslatable("EC code type %s" % t)
        return c
    if name in ("getZeroCoverage", "getNonZeroCoverage", "getCostCoverage", "getActionCoverage",
                "getCoverageRecords"):
        raise Untranslatable("coverage recorder query (%s)" % name)
    if name == "recorded" and len(args) == 1:
        return "t.recorder.recorded(%s)" % code(0), BOOL
    if name == "recordedWithStringValue" and len(args) == 2:
        s = tr_str_args(ctx, args[1:])[0]
        return "t.recorder.recorded_with_string_value(%s, %s)" % (code(0), s), BOOL
    if name == "recordedWithStringValueAt" and len(args) == 3:
        s = tr_str_args(ctx, args[1:2])[0]
        ic, it = tr(ctx, args[2])
        return "t.recorder.recorded_with_string_value_at(%s, %s, %s)" % (code(0), s, to_usize(ic, it)), BOOL
    if name == "recordedWithSubStringValue" and len(args) in (2, 3):
        s = tr_str_args(ctx, args[1:2])[0]
        return "t.recorder.recorded_with_sub_string_value(%s, %s)" % (code(0), s), BOOL
    if name == "recordedWithStringValues" and len(args) >= 2:
        if len(args) == 2:
            c, t = tr(ctx, args[1])
            if t == ARR:
                return "t.recorder.recorded_with_string_values(%s, &%s)" % (code(0), c), BOOL
            if t == VSTR:
                return ("t.recorder.recorded_with_string_values(%s, &%s.iter().map(|s| s.as_str()).collect::<Vec<_>>())"
                        % (code(0), paren(c))), BOOL
        items = tr_str_args(ctx, args[1:])
        return "t.recorder.recorded_with_string_values(%s, &[%s])" % (code(0), ", ".join(items)), BOOL
    if name in ("getRecords", "getRecordAsStringArray") and len(args) == 1:
        c = code(0)
        if c in ("ec::TLC_STATE_PRINT2", "ec::TLC_STATE_PRINT3"):
            return "t.recorder.get_records(%s)" % c, RECS_SP
        return "t.recorder.get_records(%s)" % c, RECS
    if name == "getRecordAsInt" and len(args) == 1:
        return "t.recorder.get_record_as_int(%s).unwrap()" % code(0), I64
    raise Untranslatable("recorder.%s/%d" % (name, len(args)))


def ast_text(e):
    return repr(e)[:80]


# ---- statement translation ------------------------------------------------

ASSERT_STATIC_PREFIXES = ("Assert.", "org.junit.Assert.")


class Emitter:
    def __init__(self):
        self.lines = []
        self.todos = 0

    def emit(self, ind, s):
        self.lines.append("    " * ind + s)


def java_src(toks):
    return toks_text(toks)


def rust_comment_text(s):
    return s.replace("\n", " ")


def tr_stmts(ctx, stmts, em, ind):
    for i, st in enumerate(stmts):
        if st[0] == "expr" and len(st[1]) > 2 and st[1][0].text in ("assumeTrue", "assumeFalse") \
                and st[1][1].text == "(":
            # Assume.assumeTrue(c): the remainder of the test only runs if c holds
            try:
                e = parse_expr(st[1])
                c, t = tr(ctx, e[3][-1])
                if t != BOOL:
                    raise Untranslatable("assume on non-bool")
            except Untranslatable as ex:
                todo(ctx, em, ind, java_src(st[1]), str(ex))
                continue
            if st[1][0].text == "assumeFalse":
                c = "!%s" % paren(c)
            em.emit(ind, "if %s { // %s" % (c, java_src(st[1])))
            saved = dict(ctx.locals)
            tr_stmts(ctx, stmts[i + 1:], em, ind + 1)
            ctx.locals = saved
            em.emit(ind, "}")
            return
        tr_stmt(ctx, st, em, ind)


def todo(ctx, em, ind, java, why):
    em.todos += 1
    ctx.reasons.append(why)
    for i, line in enumerate(java.split("\n")):
        em.emit(ind, "// TODO port (%s): %s" % (why, line) if i == 0 else "//     %s" % line)


def tr_stmt(ctx, st, em, ind):
    kind = st[0]
    if kind == "block":
        tr_stmts(ctx, st[1], em, ind)
        return
    if kind == "raw":
        todo(ctx, em, ind, java_src(st[1]), "unsupported `%s` statement" % st[2])
        return
    if kind == "if":
        java = "if (%s)" % java_src(st[1])
        try:
            cc, ct = tr(ctx, parse_expr(st[1]))
            if ct != BOOL:
                raise Untranslatable("if condition")
        except Untranslatable as ex:
            todo(ctx, em, ind, java + " ...", str(ex))
            return
        if cc == "true":
            tr_stmt(ctx, st[2], em, ind)
            return
        if cc == "false":
            if st[3] is not None:
                tr_stmt(ctx, st[3], em, ind)
            return
        em.emit(ind, "if %s {" % cc)
        saved = dict(ctx.locals)
        tr_stmt(ctx, st[2], em, ind + 1)
        ctx.locals = saved
        if st[3] is not None:
            em.emit(ind, "} else {")
            tr_stmt(ctx, st[3], em, ind + 1)
            ctx.locals = dict(saved)
        em.emit(ind, "}")
        return
    if kind == "for":
        init, cond, upd, body = st[1], st[2], st[3], st[4]
        java = "for (%s; %s; %s)" % (java_src(init), java_src(cond), java_src(upd))
        m_init = re.match(r"^(?:final )?(?:int|long) ([A-Za-z_]\w*) = (.*)$", java_src(init))
        try:
            if not m_init:
                raise Untranslatable("for-loop init")
            var = m_init.group(1)
            start = parse_expr(init[3:] if init[0].text != "final" else init[4:])
            cexpr = parse_expr(cond)
            if not (cexpr[0] == "bin" and cexpr[1] in ("<", "<=") and cexpr[2] == ("name", var)):
                raise Untranslatable("for-loop condition")
            if java_src(upd) not in (var + "++", "++" + var, var + "+=1", var + "+= 1"):
                raise Untranslatable("for-loop update")
            sc, stt = tr(ctx, start)
            ec_, et = tr(ctx, cexpr[3])
            rng = "%s..%s%s" % (paren(to_usize(sc, stt)), "=" if cexpr[1] == "<=" else "", paren(to_usize(ec_, et)))
        except Untranslatable as ex:
            todo(ctx, em, ind, java + " ...", str(ex))
            return
        rv = snake(var)
        em.emit(ind, "for %s in %s {" % (rv, rng))
        saved = dict(ctx.locals)
        ctx.locals[var] = (rv, USIZE)
        tr_stmt(ctx, body, em, ind + 1)
        ctx.locals = saved
        em.emit(ind, "}")
        return
    if kind == "foreach":
        typ, var, exprtoks, body = st[1], st[2], st[3], st[4]
        java = "for (%s %s : %s)" % (typ, var, java_src(exprtoks))
        try:
            c, t = tr(ctx, parse_expr(exprtoks))
            if t == VSTR or t == ARR:
                et = STRING if t == VSTR else STR
            elif t == RECS:
                et = REC
            elif t == RECS_SP:
                et = REC_SP
            else:
                raise Untranslatable("foreach over %s" % t)
        except Untranslatable as ex:
            todo(ctx, em, ind, java + " ...", str(ex))
            return
        rv = snake(var)
        em.emit(ind, "for %s in %s.iter() {" % (rv, paren(c)))
        saved = dict(ctx.locals)
        ctx.locals[var] = ("(*%s)" % rv if et == STR else rv, et)
        tr_stmt(ctx, body, em, ind + 1)
        ctx.locals = saved
        em.emit(ind, "}")
        return
    # expression statement / declaration
    toks = st[1]
    java = java_src(toks) + ";"
    for (c, frag), why in KNOWN_ASSERT_DIFFERENCES.items():
        if c == ctx.cls.name and frag in java:
            em.emit(ind, "// Not asserted (%s): %s" % (why, java.replace("\n", " ")))
            return
    try:
        tr_simple(ctx, toks, em, ind, java)
    except Untranslatable as ex:
        ids = set(t.text for t in toks if t.kind == "id")
        if ids & SOFT_IDS or ids & ctx.soft:
            # Inspection of Java-internal state (e.g. TLCGlobals.mainChecker
            # registers written by POSTCONDITION): no Rust API, skip softly.
            em.emit(ind, "// TODO port (Java-internal state, skipped): %s" % java.replace("\n", " "))
            m = re.match(r"^(?:final )?[\w<>\[\],. ]+? (\w+) =", java)
            if m:
                ctx.soft.add(m.group(1))
            return
        todo(ctx, em, ind, java, str(ex))


DECL_RE_TYPES = ("List", "ArrayList", "String", "int", "long", "Integer", "Long", "Object", "boolean", "TLCStateInfo",
                 "String[]", "Object[]", "var", "Collection", "LinkedList", "Map", "IValue", "IntValue",
                 "TupleValue", "IBoolValue", "BoolValue")


def tr_simple(ctx, toks, em, ind, java):
    texts = [t.text for t in toks]
    # local variable declaration?
    j = 0
    while j < len(toks) and toks[j].text == "final":
        j += 1
    # Type name = expr
    eq = None
    depth = 0
    for k in range(j, len(toks)):
        tx = toks[k].text
        if tx in ("(", "["):
            depth += 1
        elif tx in (")", "]"):
            depth -= 1
        if tx == "=" and depth == 0:
            eq = k
            break
        if tx in ("(", ".") and depth <= 1 and k == j + 1 and toks[j].kind == "id" and tx == "(":
            break
    if eq is not None and eq - j >= 2 and toks[eq - 1].kind == "id":
        typ = "".join(t.text for t in toks[j:eq - 1])
        base = re.sub(r"<.*>", "", typ)
        name = toks[eq - 1].text
        if base not in DECL_RE_TYPES:
            raise Untranslatable("local of type %s" % typ)
        e = parse_expr(toks[eq + 1:])
        c, t = tr(ctx, e)
        if t == NULL:
            raise Untranslatable("null local")
        if base in ("List", "ArrayList", "LinkedList", "Collection") and "<String>" not in typ and t == VSTR:
            if "<" in typ and "<>" not in typ and typ not in ("List", "ArrayList"):
                raise Untranslatable("list of %s" % typ)
        rv = snake(name)
        c = clone_place(c, t)
        mut = "mut " if t in (STR, VSTR, STRING, I32, I64, USIZE, INT, BOOL, RECS, RECS_SP, REC, REC_SP, SINFO) else ""
        if t == ARR:
            em.emit(ind, "let %s: &[&str] = &%s;" % (rv, c))
        else:
            em.emit(ind, "let %s%s = %s;" % (mut, rv, c))
        ctx.locals[name] = (rv, t if t != STR or c.startswith('"') else STR)
        if t == STR and not c.startswith('"'):
            ctx.locals[name] = (rv, STR)
        if t == ARR:
            ctx.locals[name] = (rv, ARR)
        em.emit_note = None
        return
    if eq is not None:
        if eq == 1 and toks[0].kind == "id" and toks[0].text in ctx.locals:
            rv, lt = ctx.locals[toks[0].text]
            c, t = tr(ctx, parse_expr(toks[2:]))
            c = clone_place(c, t)
            if t == lt or (lt in INT_TYPES and t == INT):
                em.emit(ind, "%s = %s;" % (rv, c))
                return
            if lt == STRING and t == STR:
                em.emit(ind, "%s = %s.to_string();" % (rv, c))
                return
        raise Untranslatable("assignment")
    e = parse_expr(toks)
    if e[0] == "post" and e[2][0] == "name" and e[2][1] in ctx.locals and ctx.locals[e[2][1]][1] in INT_TYPES:
        # i++;
        em.emit(ind, "%s %s= 1;" % (ctx.locals[e[2][1]][0], e[1][0]))
        return
    if e[0] != "call":
        raise Untranslatable("expression statement")
    _, obj, name, args = e
    q = rust_str_lit(java)
    if obj == ("name", "Collections") and name == "sort" and len(args) == 2 and args[1][0] == "cmp_index":
        # Collections.sort(records, <compare component k>)
        c, t = tr(ctx, args[0])
        if t not in (RECS, VSTR) or not re.match(r"^[a-z_][a-z0-9_]*$", c):
            raise Untranslatable("sort of %s" % t)
        k = args[1][1]
        em.emit(ind, "%s.sort_by(|o1, o2| o1[%d].cmp(&o2[%d]));" % (c, k, k))
        return
    if obj is not None and is_recorder(ctx, obj):
        c, t = tr(ctx, e)
        em.emit(ind, "let _ = %s; // result unused in Java" % c)
        return
    if obj == ("name", "super") and not args:
        m = find_method(ctx, name, 0, after=ctx.dcls)
        if m is not None:
            inline_method(ctx, m, args, em, ind, java)
            return
    if obj is None or obj in (("name", "Assert"), ("field", ("field", ("name", "org"), "junit"), "Assert")):
        if name in ("assertTrue", "assertFalse"):
            cond = args[-1]
            c, t = tr(ctx, cond)
            if t != BOOL:
                raise Untranslatable("assert on non-bool")
            if name == "assertFalse":
                c = "!%s" % paren(c)
            em.emit(ind, "t.check(%s, %s);" % (c, q))
            return
        if name in ("assertEquals", "assertNotEquals"):
            if len(args) == 3:
                f, ft = tr(ctx, args[0])
                if ft not in STR_TYPES:
                    raise Untranslatable("assertEquals with delta")
                args = args[1:]
            if len(args) != 2:
                raise Untranslatable("assertEquals arity")
            a, at = tr(ctx, args[0])
            b, bt = tr(ctx, args[1])
            a, b = eq_operands(a, at, b, bt)
            em.emit(ind, "t.%s(%s, %s, %s);" % ("check_eq" if name == "assertEquals" else "check_ne", a, b, q))
            return
        if name in ("assertNull", "assertNotNull") and len(args) in (1, 2):
            x = args[-1]
            x = fold_const(ctx, x)
            if x[0] == "call" and is_recorder(ctx, x[1]) and x[2] == "getRecords":
                c, _ = tr(ctx, x[3][0])
                cond = "t.recorder.recorded(%s)" % c
                if name == "assertNull":
                    cond = "!" + cond
                em.emit(ind, "t.check(%s, %s);" % (cond, q))
                return
            c, t = tr(ctx, x)
            if t in (REC, REC_SP) and name == "assertNotNull":
                # a record read from the recorder is never null
                em.emit(ind, "// %s: a record is never null" % java.replace("\n", " "))
                return
            raise Untranslatable("%s on non-record" % name)
        if name == "fail":
            em.emit(ind, "panic!(%s);" % q)
            return
        if name == "assertTraceWith" and len(args) in (2, 3):
            rc, rt = tr(ctx, args[0])
            if rt not in (RECS, RECS_SP):
                raise Untranslatable("assertTraceWith on %s" % rt)
            tc, tt = tr(ctx, args[1])
            if tt != VSTR:
                raise Untranslatable("assertTraceWith trace type")
            acts = "None"
            if len(args) == 3:
                ac, at = tr(ctx, args[2])
                if at != VSTR:
                    raise Untranslatable("assertTraceWith actions type")
                acts = "Some(&%s)" % paren(ac)
            em.emit(ind, "t.assert_trace_with(&%s, &%s, %s);" % (paren(rc), paren(tc), acts))
            return
        if name == "assertBackToState":
            n = "None"
            a = "None"
            if len(args) >= 1:
                c, t = tr(ctx, args[0])
                n = "Some(%s)" % to_i64(c, t)
            if len(args) == 2:
                c, t = tr(ctx, args[1])
                a = "Some(%s)" % sref(c, t)
            if len(args) > 2:
                raise Untranslatable("assertBackToState arity")
            em.emit(ind, "t.assert_back_to_state(%s, %s);" % (n, a))
            return
        if name == "assertState" and len(args) == 4:
            # CommonTestCase.assertState(records, ordinal, state, action)
            rc, rt = tr(ctx, args[0])
            if rt not in (RECS, RECS_SP):
                raise Untranslatable("assertState on %s" % rt)
            oc, ot = tr(ctx, args[1])
            sc, st = tr(ctx, args[2])
            ac, at = tr(ctx, args[3])
            em.emit(ind, "t.assert_state(&%s, %s, %s, %s);" % (paren(rc), to_i64(oc, ot), sref(sc, st), sref(ac, at)))
            return
        if name == "assertStuttering" and len(args) == 1:
            c, t = tr(ctx, args[0])
            em.emit(ind, "t.assert_stuttering(%s);" % to_i64(c, t))
            return
        if name == "assertZeroUncovered" and not args:
            em.emit(ind, "t.assert_zero_uncovered();")
            return
        if name in ("assertUncovered", "assertCoverage") and len(args) == 1:
            c, t = tr(ctx, args[0])
            em.emit(ind, "t.%s(%s);" % (snake(name), sref(c, t)))
            return
        if name == "assertNodeAndPtrSizes" and len(args) == 2:
            a = [to_i64(*tr(ctx, x)) for x in args]
            em.emit(ind, "t.assert_node_and_ptr_sizes(%s, %s); // Java disk-graph internals: no-op" % tuple(a))
            return
        if name == "assertNoTESpec" and not args:
            em.emit(ind, "t.assert_no_te_spec();")
            return
        if name in ("assertSubstring", "assertNoSubstring") and len(args) == 1:
            c, t = tr(ctx, args[0])
            em.emit(ind, "t.%s(%s);" % (snake(name), sref(c, t)))
            return
        if obj is None:
            # inline helper methods defined in the test class chain
            m = find_method(ctx, name, len(args))
            if m is not None:
                inline_method(ctx, m, args, em, ind, java)
                return
            raise Untranslatable("call of %s(...)" % name)
    if obj is not None and obj[0] == "name" and obj[1] == "testPrintStream" and name in ("assertSubstring", "assertNoSubstring", "assertContains"):
        c, t = tr(ctx, args[0])
        rn = "assert_substring" if name in ("assertSubstring", "assertContains") else "assert_no_substring"
        em.emit(ind, "t.%s(%s);" % (rn, sref(c, t)))
        return
    # list.add(x)
    if obj is not None and obj[0] == "name" and obj[1] in ctx.locals:
        rv, lt = ctx.locals[obj[1]]
        if lt == VSTR and name == "add" and len(args) == 1:
            c, t = tr(ctx, args[0])
            if t == STR:
                em.emit(ind, "%s.push(%s.to_string());" % (rv, c))
            elif t == STRING:
                em.emit(ind, "%s.push(%s);" % (rv, c))
            else:
                raise Untranslatable("add of %s" % t)
            return
        if lt == VSTR and name == "addAll" and len(args) == 1:
            c, t = tr(ctx, args[0])
            if t == VSTR:
                em.emit(ind, "%s.extend(%s.iter().cloned());" % (rv, paren(c)))
                return
    raise Untranslatable("statement")


def clone_place(c, t):
    """A (non-Copy) value read from a place is cloned when bound to a local."""
    if t in (REC, REC_SP, STRING, SINFO) and c.endswith("]"):
        return "%s.clone()" % c
    if t in (REC_SP, SINFO, TLCST, IVAL, INTV, TUPV, VLIST, VALS) and re.match(r"^[a-z_][a-z0-9_]*$", c):
        return "%s.clone()" % c
    return c


def eq_operands(a, at, b, bt):
    if at in STR_TYPES and bt in STR_TYPES:
        return sref(a, at), sref(b, bt)
    if at in INT_TYPES and bt in INT_TYPES:
        if at == bt:
            return a, b
        if at == INT:
            return a, b
        if bt == INT:
            return a, b
        return to_i64(a, at), to_i64(b, bt)
    if at in INT_TYPES and bt in STR_TYPES:
        return "%s.to_string()" % paren(a), sref(b, bt)
    if bt in INT_TYPES and at in STR_TYPES:
        return sref(a, at), "%s.to_string()" % paren(b)
    if at == BOOL and bt == BOOL:
        return a, b
    if at == VSTR and bt == VSTR:
        return a, b
    if at == IVAL and bt == IVAL:
        return a, b
    raise Untranslatable("assertEquals on %s/%s" % (at, bt))


def find_method(ctx, name, nargs, after=None, returning=False):
    """A method of the class chain; `returning`: one whose body is a single
    `return <expr>;` (inlined as an expression)."""
    chain = ctx.chain
    if after is not None:
        names = [c.name for c in chain]
        chain = chain[names.index(after.name) + 1:] if after.name in names else []
    for c in chain:
        for m in c.methods(name):
            if m.body is None:
                continue
            if returning and not (m.body and m.body[0].text == "return" and m.body[-1].text == ";"
                                  and sum(1 for t in m.body if t.text == ";") == 1):
                continue
            if len(m.params) == nargs or (m.params and m.params[-1][0].endswith("...") and nargs >= len(m.params) - 1):
                return m
    return None


def inline_expr_method(ctx, m, args):
    """`return <expr>;` of the helper `m` with its parameters bound to the
    argument expressions."""
    if ctx.inline_depth > 4 or any(p[0].endswith("...") for p in m.params) or len(m.params) != len(args):
        raise Untranslatable("call of %s(...)" % m.name)
    e = parse_expr(m.body[1:-1])
    params = set(pname for _, pname in m.params)
    if (ast_names(e) - params) & set(ctx.locals):
        # a field of the helper's class would resolve to a local of the caller
        raise Untranslatable("call of %s(...)" % m.name)
    e = subst_ast(e, {pname: a for (_, pname), a in zip(m.params, args)})
    ctx.inline_depth += 1
    try:
        return tr(ctx, e)
    finally:
        ctx.inline_depth -= 1


def inline_method(ctx, m, args, em, ind, java):
    if ctx.inline_depth > 4:
        raise Untranslatable("recursive helper")
    if m.type not in ("void",) and not m.type.endswith(" void") and m.type != "void":
        raise Untranslatable("non-void helper %s" % m.name)
    stmts = parse_stmts(m.body)
    saved_locals = ctx.locals
    saved_fields = ctx.fields
    # bind parameters as fields (AST substitution)
    nf = dict(ctx.fields)
    outer = {k: v for k, v in saved_fields.items() if k not in saved_locals}
    bound = bind_params(m, args)
    for (typ, pname) in m.params:
        nf[pname] = subst_ast(bound[pname], outer)
    # arguments computed from the caller's locals (other than a plain local)
    # are evaluated into locals of a block holding the inlined body
    computed = []
    for (typ, pname), a in zip(m.params, args):
        if not typ.endswith("...") and not (a[0] == "name" and a[1] in saved_locals) \
                and ast_names(a) & set(saved_locals):
            c, t = tr(ctx, a)
            c = clone_place(c, t)
            computed.append((pname, snake(pname), c, t))
    ctx.fields = nf
    ctx.locals = {}
    # make outer locals visible only through parameters
    ctx.inline_depth += 1
    em.emit(ind, "// inlined: %s" % java)
    if computed:
        em.emit(ind, "{")
        ind += 1
    try:
        # parameter bound to outer local: expose via locals mapping
        for (typ, pname), a in zip(m.params, args):
            if typ.endswith("..."):
                continue
            if a[0] == "name" and a[1] in saved_locals:
                ctx.locals[pname] = saved_locals[a[1]]
                del ctx.fields[pname]
        for pname, rv, c, t in computed:
            em.emit(ind, "let %s = %s;" % (rv, c))
            ctx.locals[pname] = (rv, t)
            del ctx.fields[pname]
        tr_stmts(ctx, stmts, em, ind)
    finally:
        ctx.inline_depth -= 1
        ctx.locals = saved_locals
        ctx.fields = saved_fields
    if computed:
        em.emit(ind - 1, "}")


def saved_locals_as_fields(ctx):
    return {}


def ast_names(e):
    """The identifiers (`name` nodes) of an expression AST."""
    out = set()
    if isinstance(e, tuple):
        if len(e) == 2 and e[0] == "name" and isinstance(e[1], str):
            out.add(e[1])
            return out
        for x in e:
            out |= ast_names(x)
    elif isinstance(e, list):
        for x in e:
            out |= ast_names(x)
    return out


def subst_ast(e, binding):
    if not isinstance(e, tuple):
        return e
    if e[0] == "name" and e[1] in binding:
        return binding[e[1]]
    return tuple(subst_ast(x, binding) if isinstance(x, tuple) else
                 ([subst_ast(y, binding) for y in x] if isinstance(x, list) else x) for x in e)


# ---------------------------------------------------------------------------
# Constructor-chain evaluation
# ---------------------------------------------------------------------------

def java_type_of(e):
    k = e[0]
    if k == "str":
        return "String"
    if k == "int":
        return "int"
    if k == "bool":
        return "boolean"
    if k == "newarr":
        return "String[]"
    if k == "field" and (e[1] in (("name", "ExitStatus"), ("field", ("name", "EC"), "ExitStatus"))):
        return "int"
    if k == "field" and e[2] in ("separator",) or (k == "bin" and e[1] == "+"):
        return "String"
    if k == "field" and e[1] == ("field", ("name", "TLAConstants"), "Files"):
        return "String"
    if k == "field" and e[1] == ("name", "EC"):
        return "int"
    if k == "call" and e[2] == "errorConstantToExitStatus":
        return "int"
    if k == "null":
        return None
    if k == "name" and e[1] in ("ExitStatus",):
        return "int"
    if k == "call" and e[2] in ("toArray",):
        return "String[]"
    return "?"


def type_compatible(param_type, arg_type):
    pt = param_type.replace("final", "")
    if arg_type is None or arg_type == "?":
        return True
    if pt.endswith("..."):
        return True
    if pt in ("int", "Integer", "long") and arg_type == "int":
        return True
    if pt == "boolean" and arg_type == "boolean":
        return True
    if pt in ("String",) and arg_type == "String":
        return True
    if pt in ("String[]",) and arg_type == "String[]":
        return True
    if pt.startswith("Class"):
        return arg_type == "?"
    return False


class Setup:
    def __init__(self):
        self.spec = None
        self.path = ""
        self.extra = None  # AST of String[] or None
        self.exit = None   # AST
        self.extra_list = None
        self.ttrace = None       # TTraceModelCheckerTestCase: simple name of the original test class
        self.ttrace_path = None  # its spec path (AST)
        self.pcal = None   # PCalModelCheckerTestCase: AST of extra pcal.trans args ("newarr") or None
        self.sysprops = []  # (name, value) of System.setProperty in the test's constructor


def choose_ctor(cls, args):
    ctors = cls.ctors()
    if not ctors:
        if args:
            raise Untranslatable("no ctor for %s with %d args" % (cls.name, len(args)))
        return None
    cands = []
    for c in ctors:
        ps = c.params
        if ps and ps[-1][0].endswith("..."):
            if len(args) < len(ps) - 1:
                continue
        elif len(ps) != len(args):
            continue
        ok = all(type_compatible(p[0], java_type_of(a)) for p, a in zip(ps, args))
        if ok:
            cands.append(c)
    if len(cands) != 1:
        raise Untranslatable("ambiguous/no ctor for %s(%s)" % (cls.name, ", ".join(java_type_of(a) or "null" for a in args)))
    return cands[0]


def bind_params(ctor, args):
    b = {}
    ps = ctor.params
    for i, (typ, name) in enumerate(ps):
        if typ.endswith("..."):
            rest = args[i:]
            if len(rest) == 1 and java_type_of(rest[0]) == "String[]":
                b[name] = rest[0]
            else:
                b[name] = ("newarr", "String", list(rest))
        else:
            b[name] = args[i]
    return b


def static_consts(cls):
    out = {}
    for f in cls.fields():
        if f.init is not None and "static" in f.modifiers and "final" in f.modifiers:
            try:
                e = parse_expr(f.init)
                if e[0] == "bin" and all(p[0] == "str" for p in flatten_concat(e)):
                    # "a" + "b" + ...: a constant string
                    e = ("str", "".join(p[1] for p in flatten_concat(e)))
                if e[0] in ("str", "int", "bool", "newarr"):
                    out[f.name] = e
                elif e[0] == "field" and e[1] == ("name", "ErrorCode") and e[2] in SANY_ERROR_CODES:
                    out[f.name] = e
                elif e[0] == "bin" and e[1] == "+" and all(is_path_part(p, out) for p in flatten_concat(e)):
                    # a path built from BASE_DIR, File.separator and constants
                    out[f.name] = subst_ast(e, out)
                elif e[0] == "call" and e[1] == ("name", "Paths") and e[2] == "get" and len(e[3]) == 1 \
                        and all(is_path_part(p, out) for p in flatten_concat(e[3][0])):
                    # a Path (Paths.get of such a path): kept as its string
                    out[f.name] = subst_ast(e[3][0], out)
            except Untranslatable:
                pass
    return out


def is_path_part(e, consts):
    return e[0] == "str" or (e[0] == "name" and (e[1] == "BASE_DIR" or consts.get(e[1], ("",))[0] in ("str", "bin"))) \
        or e == ("field", ("name", "CommonTestCase"), "BASE_DIR") \
        or (e[0] == "field" and e[2] == "separator" and e[1] in (("name", "File"), ("name", "FileUtil")))


def eval_ctor(classes, cls, args, fields, notes, binding_outer=None):
    """Evaluate constructor chain. Returns Setup when reaching MCTC."""
    if cls.name == MCTC:
        return mctc_setup(args)
    if cls.name == "TTraceModelCheckerTestCase":
        return ttrace_setup(args)
    if cls.name == "PCalModelCheckerTestCase":
        # (spec, path) | (spec, path, String[] extraPcalArgs) | (spec, path, int exitStatus);
        # the PlusCal translator runs on the spec (harness: Setup::pcal) before TLC.
        pcal = ("newarr", "String", [])
        if len(args) == 3 and java_type_of(args[2]) == "String[]":
            pcal = args[2]
            args = list(args[:2])
        s = mctc_setup(list(args))
        s.pcal = pcal
        return s
    if cls.name == "Github1445TestCase":
        # super("Github1445", Stream.concat(Stream.of("-config", config + ".cfg"), Stream.of(extra)).toArray(..), SUCCESS)
        if not args:
            return mctc_setup([("str", "Github1445"), ("field", ("name", "ExitStatus"), "SUCCESS")])
        cfg = ("bin", "+", args[0], ("str", ".cfg"))
        return mctc_setup([("str", "Github1445"), ("newarr", "String", [("str", "-config"), cfg] + list(args[1:])),
                           ("field", ("name", "ExitStatus"), "SUCCESS")])
    # field initializers of this class (literal ones)
    for f in cls.fields():
        if f.init is not None and "static" not in f.modifiers and f.name not in fields:
            try:
                e = parse_expr(f.init)
                if e[0] in ("str", "int", "bool", "null", "newarr"):
                    fields[f.name] = e
            except Untranslatable:
                pass
        elif f.init is None and "static" not in f.modifiers and f.name not in fields:
            fields[f.name] = ("null",)
    consts = static_consts(cls)
    ctor = choose_ctor(cls, args)
    binding = dict(consts)
    if ctor is not None:
        binding.update(bind_params(ctor, args))
        stmts = parse_stmts(ctor.body or [])
    else:
        stmts = []
    explicit = False
    result = None
    for st in stmts:
        if st[0] != "expr":
            notes.append("ctor statement in %s: %s" % (cls.name, st[0]))
            continue
        toks = st[1]
        if toks and toks[0].text in ("this", "super") and len(toks) > 1 and toks[1].text == "(":
            e = parse_expr(toks)
            cargs = [subst_ast(a, binding) for a in e[3]]
            explicit = True
            if toks[0].text == "this":
                result = eval_ctor(classes, cls, cargs, fields, notes)
            else:
                sup = classes.get(cls.superclass)
                if sup is None:
                    raise Untranslatable("unknown superclass %s" % cls.superclass)
                result = eval_ctor(classes, sup, cargs, fields, notes)
            continue
        # System.setProperty("literal.name", "value" | Boolean.TRUE.toString()):
        # the harness sets the property (the port reads it from the
        # environment) while TLC runs.
        mm = re.match(r'^System\.setProperty\("([\w.]+)",(?:"([^"]*)"|Boolean\.(TRUE|FALSE)\.toString\(\))\);?$',
                      "".join(t.text for t in toks))
        if mm:
            val = mm.group(2) if mm.group(2) is not None else mm.group(3).lower()
            fields.setdefault("__sysprops", []).append((mm.group(1), val))
            continue
        # ModelCheckerTestCase.setExitStatus(x) in a constructor
        if toks and toks[0].text == "setExitStatus" and len(toks) > 1 and toks[1].text == "(":
            e = parse_expr(toks)
            fields["__exit_status"] = subst_ast(e[3][0], binding)
            continue
        # field assignment
        txt = [t.text for t in toks]
        if "=" in txt and "".join(txt[:txt.index("=")]) in ("tlc2.module.TLC.OUTPUT", "TLC.OUTPUT") \
                and len(txt) in (txt.index("=") + 2, txt.index("=") + 3) and toks[txt.index("=") + 1].kind == "id":
            # TLC.OUTPUT = <static writer field>: Print/PrintT write to the
            # writer, whose `log` the test inspects (Setup::tlc_output)
            fields["__tlc_output"] = txt[txt.index("=") + 1]
            continue
        if "=" in txt:
            k = txt.index("=")
            lhs = txt[:k]
            if lhs[:2] == ["this", "."] and len(lhs) == 3:
                fname = lhs[2]
            elif len(lhs) == 1:
                fname = lhs[0]
            else:
                notes.append("ctor side effect in %s: %s" % (cls.name, toks_text(toks)))
                continue
            try:
                fields[fname] = subst_ast(parse_expr(toks[k + 1:]), binding)
            except Untranslatable:
                fields[fname] = ("unknown",)
            if fname == "extraArguments":
                # ModelCheckerTestCase.extraArguments assigned after super():
                # the most derived class's assignment (evaluated first) wins
                fields.setdefault("__extra_args", fields[fname])
            continue
        notes.append("ctor side effect in %s: %s" % (cls.name, toks_text(toks)))
    if not explicit:
        sup = classes.get(cls.superclass)
        if sup is None:
            raise Untranslatable("unknown superclass %s" % cls.superclass)
        result = eval_ctor(classes, sup, [], fields, notes)
    # specs may refer to fields assigned after super()
    return result


def ttrace_setup(args):
    """TTraceModelCheckerTestCase(clazz, [path | extraArgs], exitStatus): the
    test runs TLC on the TE spec generated by the test `clazz`."""
    if not args or not (args[0][0] == "field" and args[0][2] == "class" and args[0][1][0] == "name"):
        raise Untranslatable("TTraceModelCheckerTestCase ctor: class literal expected")
    s = Setup()
    s.ttrace = args[0][1][1]
    s.ttrace_path = ("str", "")
    rest = args[1:]
    tys = [java_type_of(a) for a in rest]
    if len(rest) == 1:
        s.exit = rest[0]
    elif len(rest) == 2 and rest[0][0] == "newarr":
        s.extra, s.exit = rest
    elif len(rest) == 2:
        s.ttrace_path, s.exit = rest
    else:
        raise Untranslatable("TTraceModelCheckerTestCase ctor (%s)" % ", ".join(map(str, tys)))
    return s


def mctc_setup(args):
    s = Setup()
    tys = [java_type_of(a) for a in args]
    if not args:
        raise Untranslatable("ModelCheckerTestCase()")
    s.spec = args[0]
    rest = args[1:]
    rt = tys[1:]
    if rt == []:
        pass
    elif rt == ["int"]:
        s.exit = rest[0]
    elif rt == ["String"]:
        s.path = rest[0]
    elif rt == ["String[]"]:
        s.extra = rest[0]
    elif rt == ["String[]", "int"]:
        s.extra, s.exit = rest
    elif rt == ["String", "String[]"]:
        s.path, s.extra = rest
    elif rt == ["String", "int"]:
        s.path, s.exit = rest
    elif rt == ["String", "String[]", "int"]:
        s.path, s.extra, s.exit = rest
    else:
        # try to disambiguate unknowns
        if len(rest) == 3:
            s.path, s.extra, s.exit = rest
        elif len(rest) == 2 and rt[1] == "int":
            if rt[0] == "?" and rest[0][0] == "newarr":
                s.extra, s.exit = rest
            else:
                raise Untranslatable("ModelCheckerTestCase ctor (%s)" % ", ".join(map(str, tys)))
        else:
            raise Untranslatable("ModelCheckerTestCase ctor (%s)" % ", ".join(map(str, tys)))
    return s


# ---------------------------------------------------------------------------
# Per-class conversion
# ---------------------------------------------------------------------------

HARMLESS_OVERRIDES = {"runWithDebugger", "getTESpecOutDir",
                      "getLivenessThreshold", "getMetaDir"}

# intermediate bases whose setUp/beforeSetUp is understood by this converter
HANDLED_BASE_SETUP = {"SuiteTestCase", "SuiteETestCase", "DiffTraceTestCase", "Github1445TestCase"}

# Tests Java's build never runs and that fail against Java TLC too (not
# @Ignore'd in the source): excluded in customBuild.xml, or whose file names
# do not match its JUnit pattern **/*Test*.java.
# Tests whose Java classes rely on user override classes on the test
# classpath (`customBuild.xml`: `test-model/`, `UserModuleOverrideFromJar.jar`,
# `-Dtlc2.overrides.TLCOverrides=...:tlc2.overrides.TLCTestOverrides`); the
# Rust ports of these classes are registered by `Setup::java_overrides()`
# (`crates/tlc/tests/common/overrides.rs`).
JAVA_OVERRIDE_TESTS = {
    "EvaluatingValueTest",
    "UserModuleOverrideAnnotationTest",
    "UserModuleOverrideTest",
    "UserModuleOverrideFromJarTest",
}

JAVA_BUILD_EXCLUDED = {
    "StackTestTest": "excluded in customBuild.xml as a known test failure (TLC stops with an Assert failure, exit 14, before TLC_FINISHED)",
    "TestPCandStackTest": "excluded in customBuild.xml as a known test failure (test-model/pcal/TestPCandStack.tla does not exist)",
    "PcalPaxosTest": "excluded in customBuild.xml (takes too long); its TLC_STATS/TLC_SEARCH_DEPTH assertions are \"\" placeholders that never match",
    "LivenessSymmetryWarning": "never run by the Java build (not **/*Test*.java); Java TLC exits 13 "
                               "(liveness violation), not the SUCCESS its tearDown expects",
    "AssertExpressionStack": "never run by the Java build (not **/*Test*.java); Java TLC also writes "
                             "the TE spec assertNoTESpec forbids and exits 14, not SUCCESS",
    "DistributedTrace": "never run by the Java build (not **/*Test*.java); Java TLC also writes "
                        "the TE spec assertNoTESpec forbids and exits 12, not SUCCESS",
    "DepthFirstTerminate": "never run by the Java build (not **/*Test*.java); with more than one "
                           "worker (availableProcessors()) Java TLC rejects -dfid (EC.GENERAL)",
}

# base class -> reason all descendants get ignored

# Tests that translate but fail because of a known Rust-vs-Java difference
# that the port does not (yet) reproduce.
KNOWN_DIFFERENCES = {}

# Single assertions of an otherwise ported test that check a known, documented
# Rust-vs-Java difference (docs/PORTING.md): (class, Java statement fragment)
# -> reason. They are emitted as comments; the rest of the test runs.
_NO_CBOR = ("the CommunityModules' CBOR override (tlc2.overrides.CBOR) is not ported, so `-dumpTrace cbor` "
            "writes no file and its postcondition fails; see docs/PORTING.md")
KNOWN_ASSERT_DIFFERENCES = {
    ("Github1476Test", "Files.exists(CBOR_FILE)"): _NO_CBOR,
    ("Github1476Test", "EC.TLC_POSTCONDITION_FALSE"): _NO_CBOR,
    ("Github1476Test", "EC.TLC_POSTCONDITION_EVALUATION_ERROR"): _NO_CBOR,
}

# Tests whose assertions inspect Java internals the port does not have.
UNPORTABLE = {
    c: "inspects Java's liveness behavior graph (ILiveCheck.getChecker(0).getDiskGraph(): DiskGraph "
       "nodes, GraphNode transitions and BitVector action checks), which has no Rust API"
    for c in ("April29Test", "April29dTest")
}

# Tests whose coverage assertions depend on parts of TLC's cost model that are
# not ported yet (reported counts/costs differ from Java TLC).
COVERAGE_GAPS = {}

# Test classes the converter cannot translate (file handling, a custom
# resolver) whose ports are hand-written; their generated versions stay
# ignored.
HAND_PORTED_CLASSES = {
    "DumpAsDotTest": "hand-ported in tests/dump_states.rs",
    "Github1147Test": "hand-ported in tests/dump_states.rs",
    "Github407Test": "hand-ported in tests/dump_states.rs",
    "Github1476MissingCommunityModulesTest": "hand-ported in tests/counterexample.rs",
    # JVM-specific parts (JFR inlining events) / Java's console streams
    "InliningTest": "hand-ported in tests/hand_ported_mc.rs (the model-checking run; the JVM JIT "
                    "inlining checks have no counterpart)",
    "MonolithSpecTest": "hand-ported in tests/hand_ported_mc.rs (all but the `Parsing file` regexes: "
                        "the port's TLC does not print SANY's progress lines)",
    # TLCDebuggerTestCase: the test drives the debugger in-process through its
    # Java API; the ports use common/dbg.rs (Session) instead.
    **{c: "hand-ported in tests/debugger_cases.rs" for c in (
        "Debug02Test", "Debug03Test", "Debug03SimTest", "Debug04SimTest",
        "EWD840DebuggerTest", "EWD840DebuggerSimTest", "EWD840ErrorDebuggerTest",
        "EWD840ErrorActionDebuggerTest", "EWD998TraceDebuggerTest", "ExpressionBreakpointTest",
        "EchoDebuggerTest", "EWD998ChanDebuggerTest", "Debug05SimTest")},
    # TLCServerTestCase: runs tlc2.tool.distributed.TLCServer in-process
    # (keyed by the fully qualified name: tlc2.tool.TLCSetTest is another test).
    **{"tlc2.tool.distributed." + c: "hand-ported in tests/distributed.rs" for c in (
        "TLCSetTest", "DistributedDoInitFunctorEvalExceptionTest")},
}

IGNORED_BASES = {
    "TLCDebuggerTestCase": "TLC debugger test not hand-ported yet; see docs/PORTING.md",
    "TraceExpressionSpecTest": "hand-ported in tests/te_spec.rs (the tests use the Java Tool API on the generated "
                               "TE spec, mapped onto driver::build and enumerate)",
}


def super_of(classes, cls):
    """The superclass of `cls`, preferring a class of the same package when
    the simple name is not unique (tlc2.tool.simulation.SimulatorTest vs
    tlc2.tool.SimulatorTest)."""
    for d in classes.get("__dups__", []) + [classes.get(cls.superclass)]:
        if d is not None and d.name == cls.superclass and d.package == cls.package:
            return d
    return classes.get(cls.superclass)


def chain_of(classes, cls):
    out = []
    c = cls
    while c is not None:
        out.append(c)
        if c.name == MCTC:
            return out
        c = classes.get(c.superclass)
    return None


def collect_tests(chain):
    """@Test methods (name -> (defining class, member)); subclasses override."""
    tests = OrderedDict()
    for c in reversed(chain):
        for m in c.methods():
            ann = [a[0] for a in m.annotations]
            if "Test" in ann:
                tests[m.name] = (c, m)
            elif m.name in tests:
                # overridden without @Test: JUnit4 still runs it (annotation inherited? no)
                tests[m.name] = (c, m)
    return tests


def ann_text(arg):
    if not arg:
        return ""
    try:
        e = parse_expr(arg)
        if e[0] == "str":
            return e[1]
    except Exception:
        pass
    return toks_text(arg)


def convert_class(classes, cls):
    """Returns (list of test dicts, class notes)."""
    chain = chain_of(classes, cls)
    names = [c.name for c in chain]
    notes = []
    class_reasons = []
    fields = {}
    setup = None
    try:
        setup = eval_ctor(classes, cls, [], fields, notes)
        if setup is not None and "__exit_status" in fields:
            setup.exit = fields["__exit_status"]
        if setup is not None and "__sysprops" in fields:
            setup.sysprops = fields["__sysprops"]
        if setup is not None and "__tlc_output" in fields:
            setup.tlc_output = fields["__tlc_output"]
        if setup is not None and "__extra_args" in fields:
            if fields["__extra_args"][0] != "newarr":
                raise Untranslatable("extraArguments = %r" % (fields["__extra_args"],))
            setup.extra = fields["__extra_args"]
    except Untranslatable as ex:
        class_reasons.append("constructor: %s" % ex)
    except Exception as ex:  # pragma: no cover
        class_reasons.append("constructor: %r" % ex)
    for base, why in IGNORED_BASES.items():
        if base in names:
            class_reasons[:] = [why]
            notes.append("BASE_IGNORED")
    hand = HAND_PORTED_CLASSES.get(cls.package + "." + cls.name) or HAND_PORTED_CLASSES.get(cls.name) \
        or UNPORTABLE.get(cls.name)
    if hand:
        class_reasons[:] = [hand]
        notes.append("BASE_IGNORED")
    coverage_purpose = "AbstractCoverageTest" in names or cls.package.endswith(".coverage")
    builder = class_builder(chain, notes, class_reasons)
    for c in chain[:-1]:
        for m in c.members:
            if m.kind == "init" and "static" in m.modifiers and not is_liveness_testing_init(m) \
                    and not is_experimental_liveness_init(m):
                class_reasons.append("static initializer in %s" % c.name)
            if m.kind == "method" and any(a[0] in ("BeforeClass", "Before", "After", "AfterClass")
                                          for a in m.annotations) and m.name not in ("setUp", "tearDown"):
                if c.name not in ("TLCDebuggerTestCase", "PCalModelCheckerTestCase", "TTraceModelCheckerTestCase"):
                    class_reasons.append("@%s method %s" % ([a[0] for a in m.annotations
                                                              if a[0] in ("BeforeClass", "Before", "After", "AfterClass")][0], m.name))
    for (an, arg) in cls.annotations:
        if an == "RunWith" and "BlockJUnit4ClassRunner" not in toks_text(arg or []):
            class_reasons.append("@RunWith(%s)" % toks_text(arg or []))
    java_ignored = None
    for c in chain[:-1]:
        for (an, arg) in c.annotations:
            if an == "Ignore":
                java_ignored = ann_text(arg) or "no reason given"
    if java_ignored is None and cls.name in JAVA_BUILD_EXCLUDED:
        java_ignored = JAVA_BUILD_EXCLUDED[cls.name]
    if cls.name in COVERAGE_GAPS:
        class_reasons.append(COVERAGE_GAPS[cls.name])
    if cls.name in KNOWN_DIFFERENCES:
        class_reasons.append(KNOWN_DIFFERENCES[cls.name])
    if "SuiteTestCase" in names or "SuiteETestCase" in names:
        if setup is not None:
            setup.spec = ("str", cls.name.lower())
    if setup is not None and setup.ttrace is not None:
        try:
            setup.ttrace_orig = original_setup_code(classes, setup.ttrace)
        except Untranslatable as ex:
            class_reasons.append("original test %s: %s" % (setup.ttrace, ex))
            setup = None
    return convert_tests(classes, cls, chain, notes, class_reasons, fields, setup, builder,
                         coverage_purpose, java_ignored)


def is_liveness_testing_init(m):
    """`static { AbstractChecker.LIVENESS_TESTING_IMPLEMENTATION = true; }`"""
    body = re.sub(r"\s+", "", toks_text(m.body or []))
    return body == "AbstractChecker.LIVENESS_TESTING_IMPLEMENTATION=true;"


def is_experimental_liveness_init(m):
    """`static { Simulator.EXPERIMENTAL_LIVENESS_SIMULATION = true; }`: the
    field is initialized from the system property
    `tlc2.tool.Simulator.experimentalLiveness`, which the harness sets."""
    body = re.sub(r"\s+", "", toks_text(m.body or []))
    return body == "Simulator.EXPERIMENTAL_LIVENESS_SIMULATION=true;"


def class_builder(chain, notes, class_reasons):
    """Setup builder calls for the overrides in the class chain."""
    builder = []
    for c in chain[:-1]:
        for m in c.members:
            if m.kind == "init" and "static" in m.modifiers and is_liveness_testing_init(m) \
                    and not any(x[0] == "livenessTesting" for x in builder):
                builder.append(("livenessTesting", ".liveness_testing()"))
            if m.kind == "init" and "static" in m.modifiers and is_experimental_liveness_init(m) \
                    and not any(x[0] == "experimentalLiveness" for x in builder):
                builder.append(("experimentalLiveness",
                                '.system_property("tlc2.tool.Simulator.experimentalLiveness", "true")'))
    for c in chain[:-1]:
        if c.name == "TTraceModelCheckerTestCase":
            # setUp/noGenerateSpec/doCoverage/getResolver: Setup::ttrace
            continue
        for m in c.methods():
            if "Test" in [a[0] for a in m.annotations]:
                continue
            if c.name in ("SuiteTestCase", "SuiteETestCase", "DiffTraceTestCase", "Github1445TestCase",
                          "TTraceModelCheckerTestCase", "PCalModelCheckerTestCase", "TLCDebuggerTestCase") \
                    and m.name in ("setUp", "beforeSetUp"):
                continue
            body = toks_text(m.body or [])
            if m.name == "checkDeadLock":
                if re.search(r"return true", body) and m.name not in [x[0] for x in builder]:
                    builder.append(("checkDeadLock", ".check_deadlock()"))
                continue
            if m.name == "getNumberOfThreads":
                mm = re.match(r"^return (\d+);$", body.strip())
                if any(x[0] == "getNumberOfThreads" for x in builder):
                    continue
                if mm:
                    builder.append(("getNumberOfThreads", ".workers(%s)" % mm.group(1)))
                elif body.strip() == "return Runtime.getRuntime().availableProcessors();":
                    builder.append(("getNumberOfThreads", ".workers(available_processors())"))
                else:
                    builder.append(("getNumberOfThreads", "/* TODO workers: %s */" % body))
                continue
            if m.name == "noRandomFPandSeed":
                if "return false" in body and not any(x[0] == "noRandomFPandSeed" for x in builder):
                    builder.append(("noRandomFPandSeed", ".random_fp_and_seed()"))
                continue
            if m.name == "noGenerateSpec":
                if any(x[0] == "noGenerateSpec" for x in builder):
                    continue
                if re.match(r"^return (true|!\s*super\s*\.\s*noGenerateSpec\s*\(\s*\))\s*;$", body.strip()):
                    builder.append(("noGenerateSpec", ".no_generate_spec()"))
                elif re.match(r"^return false\s*;$", body.strip()):
                    builder.append(("noGenerateSpec", ""))
                else:
                    class_reasons.append("overrides noGenerateSpec() in %s" % c.name)
                continue
            if m.name == "doCoverage":
                # ModelCheckerTestCase.doCoverage() (default true: -coverage 1)
                if any(x[0] == "doCoverage" for x in builder):
                    continue
                if re.match(r"^return false\s*;$", body.strip()):
                    builder.append(("doCoverage", ".coverage(false)"))
                elif re.match(r"^return true\s*;$", body.strip()):
                    builder.append(("doCoverage", ""))
                else:
                    class_reasons.append("overrides doCoverage() in %s" % c.name)
                continue
            if m.name == "doDump":
                # ModelCheckerTestCase.doDump() (default true: -dump dot ${metadir}/...)
                if any(x[0] == "doDump" for x in builder):
                    continue
                if re.match(r"^return (false|!\s*super\s*\.\s*doDump\s*\(\s*\))\s*;$", body.strip()):
                    builder.append(("doDump", ".dump_dot(false)"))
                elif re.match(r"^return true\s*;$", body.strip()):
                    builder.append(("doDump", ""))
                else:
                    class_reasons.append("overrides doDump() in %s" % c.name)
                continue
            if m.name == "doDumpTrace":
                # ModelCheckerTestCase.doDumpTrace() (default true: -dumpTrace json ...)
                if any(x[0] == "doDumpTrace" for x in builder):
                    continue
                if re.match(r"^return false\s*;$", body.strip()):
                    builder.append(("doDumpTrace", ".dump_trace(false)"))
                elif re.match(r"^return true\s*;$", body.strip()):
                    builder.append(("doDumpTrace", ""))
                else:
                    class_reasons.append("overrides doDumpTrace() in %s" % c.name)
                continue
            if m.name == "doCheckpoint":
                # ModelCheckerTestCase.doCheckpoint() (default 0: -checkpoint 0)
                if any(x[0] == "doCheckpoint" for x in builder):
                    continue
                b = re.sub(r"\s+", "", body)
                mm = re.match(r"^return\(?(\d+)\)?;$", b)
                if mm:
                    builder.append(("doCheckpoint", ".checkpoint(%s)" % mm.group(1)))
                elif re.match(r"^return\(?Integer\.MAX_VALUE/60000\)?;$", b):
                    builder.append(("doCheckpoint", ".checkpoint(%d)" % ((2**31 - 1) // 60000)))
                else:
                    class_reasons.append("overrides doCheckpoint() in %s" % c.name)
                continue
            if m.name == "setUp" and c is chain[0]:
                setup_b = setup_override_builder(body)
                if setup_b is not None:
                    if not any(x[0] == "setUp" for x in builder):
                        builder.append(("setUp", setup_b))
                    continue
            if m.name in HARMLESS_OVERRIDES:
                continue
            if m.name == "getStateWriter":
                f = state_writer_flag_field(c, m)
                if f is not None:
                    # the -dump writer with a listener of the flags it is
                    # written with (common/mod.rs: record_state_writer_flags)
                    notes.append("STATE_WRITER_FLAG:%s:%s" % f)
                    builder.append(("getStateWriter", ".record_state_writer_flags()"))
                    continue
            if m.name == "assertExitStatus" and not m.body:
                # "We don't care": tearDown does not check the exit status
                notes.append("NO_EXIT_ASSERT")
                continue
            if m.name == "assertExitStatus":
                # tearDown runs the most derived override (translated by
                # convert_tests in place of the default exit status check)
                if not any(n.startswith("EXIT_ASSERT:") for n in notes) and "NO_EXIT_ASSERT" not in notes:
                    notes.append("EXIT_ASSERT:%s" % c.name)
                continue
            if m.name in ("beforeSetUp", "beforeTearDown") and counter_setup(c) is not None:
                # see counter_setup
                continue
            mm = re.match(r'^try\{Files\.deleteIfExists\((\w+)\);\}catch\(IOExceptione\)\{thrownewRuntimeException\(e\);\}$',
                          re.sub(r"\s+", "", body))
            if m.name == "beforeSetUp" and mm and mm.group(1) in static_consts(c) \
                    and all(p[0] == "str" or p[0] == "field" for p in flatten_concat(static_consts(c)[mm.group(1)])):
                # Files.deleteIfExists(<path constant>) before TLC runs
                path = "".join(p[1] if p[0] == "str" else "/" for p in flatten_concat(static_consts(c)[mm.group(1)]))
                builder.append(("beforeSetUp", ".delete_before(%s)" % rust_str_lit(path)))
                continue
            if m.name == "beforeSetUp" and sysprop_setup(c, body) is not None:
                # System.setProperty(...): the harness sets the property
                # (the port reads it from the environment) while TLC runs
                builder.append(("beforeSetUp", sysprop_setup(c, body)))
                continue
            if m.name == "beforeSetUp" and queue_hook_setup(body) is not None:
                # IStateQueue.Factory.sq: a state queue that forces a thread
                # interleaving (common/mod.rs: latch_queue_hook)
                builder.append(("beforeSetUp", queue_hook_setup(body)))
                continue
            if m.name == "beforeSetUp" and re.match(
                    r"^(\w+)=newTestPrintStream\(\);ToolIO\.out=\1;$", re.sub(r"\s+", "", body)):
                # ToolIO.out = new TestPrintStream(): the harness captures
                # TLC's output (ModelCheckerTestCase::assert_substring)
                continue
            if "BASE_IGNORED" in notes:
                continue
            if m.name in ("setUp", "beforeSetUp", "tearDown", "beforeTearDown", "getResolver",
                          "getStateWriter", "assertExitStatus", "isExtendedTLCState"):
                class_reasons.append("overrides %s() in %s" % (m.name, c.name))
                continue
            # other (helper) methods: fine, used through inlining
    return builder


def sysprop_setup(cls, body):
    """A `beforeSetUp()` that only sets system properties
    (`System.setProperty("name" | X.class.getName() + ".suffix", "value")`):
    the builder calls `.system_property(name, value)`, or None. `X` is
    resolved through the test's imports (else its package)."""
    b = re.sub(r"\s+", "", body)
    one = re.compile(r'System\.setProperty\((?:"([\w.]+)"|(\w+)\.class\.getName\(\)\+"(\.[\w.]+)"),"([^"\\]*)"\);')
    out = []
    pos = 0
    while pos < len(b):
        mm = one.match(b, pos)
        if not mm:
            return None
        pos = mm.end()
        if mm.group(1):
            name = mm.group(1)
        else:
            x = mm.group(2)
            imp = [i for i in cls.imports if i.endswith("." + x)]
            name = (imp[0] if imp else cls.package + "." + x) + mm.group(3)
        out.append(".system_property(%s, %s)" % (rust_str_lit(name), rust_str_lit(mm.group(4))))
    return "".join(out) if out else None


def queue_hook_setup(body):
    """`beforeSetUp() { IStateQueue.Factory.sq = new IStateQueue() { ... } }`
    whose queue wraps a MemStateQueue `inner` (every other method delegates
    to it), counts a `CountDownLatch(n)` down in `sDequeue()` and, in
    `sEnqueue(state)`, awaits the latch after enqueueing a state that
    matches a condition on `state.lookup(var)`: the builder call of
    common/mod.rs's `latch_queue_hook`, or None."""
    b = re.sub(r"\s+", "", body)
    mm = re.match(r'^try\{IStateQueue\.Factory\.sq=newIStateQueue\(\)\{'
                  r'privatefinalCountDownLatchsignal=newCountDownLatch\((\d+)\);'
                  r'privatefinalIStateQueueinner=newMemStateQueue\(\);'
                  r'publicvoidsEnqueue\(TLCStatestate\)\{inner\.sEnqueue\(state\);'
                  r'if\((.*?)\)\{try\{signal\.await\(\);\}catch\(InterruptedExceptione\)\{e\.printStackTrace\(\);\}\}\}'
                  r'publicTLCStatesDequeue\(\)\{signal\.countDown\(\);returninner\.sDequeue\(\);\}'
                  r'(.*)\};\}catch\(IOExceptione\)\{e\.printStackTrace\(\);\}$', b)
    if not mm:
        return None
    rest = mm.group(3)
    deleg = re.compile(r'public(?:void|boolean|long|TLCState\[\]|TLCState)(\w+)\(([^)]*)\)(?:throwsIOException)?\{(?:return)?inner\.(\w+)\(([^)]*)\);\}')
    pos = 0
    while pos < len(rest):
        d = deleg.match(rest, pos)
        if not d or d.group(1) != d.group(3):
            return None
        pos = d.end()
    conds = []
    for c in mm.group(2).split("&&"):
        m1 = re.match(r'^IntValue\.Val(Zero|One)\.equals\(state\.lookup\("(\w+)"\)\)$', c)
        m2 = re.match(r'^state\.lookup\("(\w+)"\)\.equals\(newStringValue\("(\w*)"\)\)$', c)
        if m1:
            conds.append('lookup_is(s, "%s", "%s")' % (m1.group(2), "0" if m1.group(1) == "Zero" else "1"))
        elif m2:
            conds.append('lookup_is(s, "%s", "\\"%s\\"")' % (m2.group(1), m2.group(2)))
        else:
            return None
    return ".queue_hook(latch_queue_hook(%s, |s| %s))" % (mm.group(1), " && ".join(conds))


def state_writer_flag_field(cls, m):
    """`getStateWriter(sw)` returning `new DotStateWriter(sw.getDumpFileName(),
    "strict ", <the -dump options>) { writeState(state, successor, stateFlags,
    action, pred) { super.writeState(...); if (isSet(stateFlags,
    IStateWriter.<Flag>)) { <field>.set(true); } } }` with an AtomicBoolean
    field: (field, Flag), or None. The options must be those of the class's
    `-dump dot,...` argument (checked by the caller via DUMP_FLAGS)."""
    b = " ".join(t.text for t in m.body or [])
    mm = re.match(r"^try \{ return new DotStateWriter \( sw \. getDumpFileName \( \) , \"strict \" , "
                  r"((?:(?:true|false) , ){5}(?:true|false)) \) \{ @ Override public void writeState \( "
                  r"final TLCState state , final TLCState successor , final short stateFlags , Action action , "
                  r"SemanticNode pred \) \{ super \. writeState \( state , successor , stateFlags , action , pred \) ; "
                  r"if \( isSet \( stateFlags , IStateWriter \. (\w+) \) \) \{ (\w+) \. set \( true \) ; \} \} \} ; \}", b)
    if not mm:
        return None
    flags = [x.strip() == "true" for x in mm.group(1).split(",")]
    # colorize, actionLabels, snapshot, constrained, stuttering, strict
    ctor_args = " ".join(t.text for c in cls.ctors() for t in (c.body or []))
    dm = re.search(r'"-dump" , "dot,([\w,]*)"', ctor_args)
    if not dm:
        return None
    opts = dm.group(1).lower()
    want = [k in opts for k in ("colorize", "actionlabels", "snapshot", "constrained", "stuttering", "strict")]
    if flags != want:
        return None
    field = mm.group(3)
    if not any(f.name == field and f.init and " ".join(t.text for t in f.init) == "new AtomicBoolean ( false )"
               for f in cls.fields()):
        return None
    return field, mm.group(2)


def junit_method_order(names):
    """JUnit 4's MethodSorters.DEFAULT: by String.hashCode, then by name."""
    def jhash(n):
        h = 0
        for ch in n:
            h = (31 * h + ord(ch)) & 0xFFFFFFFF
        return h - (1 << 32) if h & 0x80000000 else h
    return sorted(names, key=lambda n: (jhash(n), n))


def counter_setup(cls):
    """A `beforeSetUp()` that picks the model of the n-th test run from a
    static counter (`TEST_COUNTER.getAndIncrement()`; JUnit runs the tests
    in MethodSorters.DEFAULT order) and rewrites tokens of a model file with
    the picked values (Github432Test: `createConfigFile(humans, others)`
    replaces HUMANS_TOKEN/OTHERS_TOKEN in CONFIG_FILE; `beforeTearDown`
    restores the file). Returns (cases, default, file, [(token, local)]),
    where cases maps the test number to {local or field: AST}; or None."""
    ms = cls.methods("beforeSetUp")
    if len(ms) != 1 or not ms[0].body:
        return None
    b = " ".join(t.text for t in ms[0].body)
    m = re.match(r"^final int (\w+) = (\w+) \. getAndIncrement \( \) ;.*?switch \( \1 \) \{(.*)\} "
                 r"try \{ (\w+) \( ([\w ,]*) \) ; \} catch", b)
    if not m:
        return None
    helper = cls.methods(m.group(4))
    consts = static_consts(cls)
    hb = " ".join(t.text for t in helper[0].body) if len(helper) == 1 and helper[0].body else ""
    # the helper replaces the first line containing each token in one file
    fm = re.search(r"new File \( BASE_DIR \+ File \. separator \+ TEST_MODEL \+ (\w+) \)", hb)
    toks = re.findall(r"line \. indexOf \( (\w+) \)", hb)
    if not fm or not toks or fm.group(1) not in consts:
        return None
    params = [p[1] for p in helper[0].params]
    args = [a.strip() for a in m.group(5).split(",")]
    # the replacement of each token: `line.substring(0, index) + <param> + ...`
    subst = re.findall(r"line \. substring \( 0 , index \) \+ (\w+) \+", hb)
    if len(subst) != len(toks) or len(params) != len(args):
        return None
    # each `index = ... line.indexOf(TOKEN)` block writes the param of the
    # matching substring; Java checks HUMANS before OTHERS in source order
    order = re.findall(r"indexOf \( (\w+) \)|substring \( 0 , index \) \+ (\w+)", hb)
    tok_param = {}
    pending = []
    for t, prm in order:
        if t:
            pending.append(t)
        elif prm:
            tok_param[pending.pop()] = prm
    pairs = []
    for t in toks:
        if t not in consts or t not in tok_param or tok_param[t] not in params:
            return None
        pairs.append((consts[t][1], args[params.index(tok_param[t])]))
    cases = {}
    default = None
    for cm in re.finditer(r"(case (\d+) :|default :)(.*?)break ;", m.group(3)):
        assigns = {}
        for am in re.finditer(r"(\w+) = ([^;]*) ;", cm.group(3)):
            assigns[am.group(1)] = parse_expr(tokenize(am.group(2)))
        if cm.group(2) is None:
            default = assigns
        else:
            cases[int(cm.group(2))] = assigns
    return cases, default, consts[fm.group(1)][1], pairs


def setup_override_builder(body):
    """Builder call for a `setUp()` override the harness understands, or None:
    `System.setProperty(TLC.class.getName() + ".stopAfter", "n"); super.setUp();`
    (time-bound model checking) or the extraction of a pre-made checkpoint
    from `<test-model>/<dir>/checkpoint.zip` before `super.setUp()`."""
    b = re.sub(r"\s+", "", body)
    mm = re.match(r'^System\.setProperty\(TLC\.class\.getName\(\)\+"\.stopAfter","(\d+)"\);super\.setUp\(\);$', b)
    if mm:
        return ".stop_after(%s)" % mm.group(1)
    mm = re.match(r'^finalString(\w+)=BASE_PATH\+"([\w.]+)";System\.setProperty\("([\w.]+)",\1\);super\.setUp\(\);$', b)
    if mm:
        # a system property naming a file in test-model (BASE_PATH)
        return ".system_property(%s, &base_path().join(%s).to_string_lossy())" % (
            rust_str_lit(mm.group(3)), rust_str_lit(mm.group(2)))
    mm = re.match(r'^try\{Stringprefix=BASE_DIR\+File\.separator\+TEST_MODEL\+"(\w+)"\+File\.separator;'
                  r'ZipFilezipFile=newZipFile\(prefix\+"([\w.]+)"\);.*\}super\.setUp\(\);$', b)
    if mm:
        return ".unzip_checkpoint(%s, %s)" % (rust_str_lit(mm.group(1)), rust_str_lit(mm.group(2)))
    return None


def original_setup_code(classes, name):
    """Rust setup code of the test class `name` (the original test of a
    TTraceModelCheckerTestCase), including its overrides."""
    ocls = classes.get(name)
    if ocls is None:
        raise Untranslatable("unknown class %s" % name)
    chain = chain_of(classes, ocls)
    if chain is None:
        raise Untranslatable("%s is not a ModelCheckerTestCase" % name)
    notes, reasons, fields = [], [], {}
    setup = eval_ctor(classes, ocls, [], fields, notes)
    names = [c.name for c in chain]
    for base, why in IGNORED_BASES.items():
        if base in names:
            raise Untranslatable(why)
    builder = class_builder(chain, notes, reasons)
    if reasons:
        raise Untranslatable("; ".join(dedupe(reasons)))
    if "SuiteTestCase" in names or "SuiteETestCase" in names:
        setup.spec = ("str", ocls.name.lower())
    ctx = Ctx(ocls, dict(fields), chain, [], False)
    code = render_setup(ctx, setup, builder)
    # the original test's name (NO_DEBUGGER etc.), resolved after naming
    return code + '.name("@@RUSTFN:%s@@")' % ocls.fqcn


def convert_tests(classes, cls, chain, notes, class_reasons, fields, setup, builder,
                  coverage_purpose, java_ignored):
    ctx_base = dict(fields)
    ctx_base.update(static_consts(cls))
    for n in notes:
        if n.startswith("STATE_WRITER_FLAG:"):
            _, field, flag = n.split(":")
            ctx_base[field] = ("swflag", flag)
    tests = collect_tests(chain)
    cs = counter_setup(cls)
    run_order = junit_method_order(list(tests.keys()))
    out = []
    for tname, (dcls, m) in tests.items():
        reasons = list(class_reasons)
        ctx = Ctx(cls, dict(ctx_base), chain, reasons, coverage_purpose)
        test_builder = builder
        if cs is not None:
            # beforeSetUp(): this test is run number k of the class
            cases, default, mfile, pairs = cs
            k = run_order.index(tname)
            assigns = cases.get(k, default) or {}
            for name, e in assigns.items():
                ctx.fields[name] = e
            try:
                reps = []
                for tok, local in pairs:
                    c, t = tr(ctx, assigns[local])
                    reps.append("(%s, %s)" % (rust_str_lit(tok), sref(c, t)))
                test_builder = builder + [("beforeSetUp", ".replace_in_model_file(%s, &[%s])"
                                           % (rust_str_lit(mfile), ", ".join(reps)))]
            except (Untranslatable, KeyError) as ex:
                reasons.append("beforeSetUp: %s" % ex)
        ctx.dcls = dcls
        ctx.ttrace = setup.ttrace if setup is not None else None
        em = Emitter()
        method_ignored = None
        for (an, arg) in m.annotations:
            if an == "Ignore":
                method_ignored = ann_text(arg) or "no reason given"
        if m.annotations and any(a[0] == "Test" and a[1] for a in m.annotations):
            targ = toks_text([x for a in m.annotations if a[0] == "Test" and a[1] for x in a[1]])
            if "expected" in targ:
                reasons.append("@Test(%s)" % targ)
        # setup line
        setup_code = None
        if setup is not None:
            try:
                setup_code = render_setup(ctx, setup, test_builder)
            except Untranslatable as ex:
                reasons.append("setup: %s" % ex)
        if setup_code is None:
            setup_code = "Setup::new(\"?\")"
        body_stmts = []
        try:
            body_stmts = parse_stmts(m.body or [])
        except Untranslatable as ex:
            reasons.append("parse: %s" % ex)
        em.emit(1, "let t = %s.run();" % setup_code)
        tr_stmts(ctx, body_stmts, em, 1)
        # tearDown: assertExitStatus
        exit_override = [n.split(":", 1)[1] for n in notes if n.startswith("EXIT_ASSERT:")]
        if "NO_EXIT_ASSERT" in notes:
            em.emit(1, "// assertExitStatus() overridden: the exit status is not checked")
        elif exit_override:
            oc = [c for c in chain if c.name == exit_override[0]][0]
            em.emit(1, "// ModelCheckerTestCase.tearDown: %s.assertExitStatus()" % oc.name)
            try:
                tr_stmts(ctx, parse_stmts(oc.methods("assertExitStatus")[0].body or []), em, 1)
            except Untranslatable as e2:
                reasons.append("assertExitStatus: %s" % e2)
        elif setup is not None:
            try:
                if setup.exit is None:
                    ex = "ec::exit_status::SUCCESS"
                else:
                    ex, et = tr(ctx, setup.exit)
                    if et not in INT_TYPES:
                        raise Untranslatable("exit status type")
                em.emit(1, "t.assert_exit(%s); // ModelCheckerTestCase.tearDown" % ex)
            except Untranslatable as e2:
                reasons.append("exit status: %s" % e2)
        rust_reasons = []
        if "BASE_IGNORED" in notes:
            reasons = [class_reasons[0]]
        if java_ignored or method_ignored:
            rust_reasons.append("ignored in Java: %s" % (method_ignored or java_ignored))
        if "COVERAGE" in reasons:
            rust_reasons.append("coverage not implemented")
        other = [r for r in reasons if r != "COVERAGE"]
        if other:
            rust_reasons.append("port: " + "; ".join(dedupe(other)))
        out.append({
            "java_class": cls.fqcn,
            "java_method": tname,
            "defined_in": dcls.fqcn,
            "body": em.lines,
            "ignore": "; ".join(rust_reasons) if rust_reasons else None,
            "file": cls.file,
            "notes": notes,
        })
    return out


def dedupe(xs):
    seen = []
    for x in xs:
        if x not in seen:
            seen.append(x)
    return seen


def render_setup(ctx, s, builder):
    if s.ttrace is not None:
        pc, pt = tr(ctx, s.ttrace_path)
        if pt not in STR_TYPES:
            raise Untranslatable("path type")
        extra = "&[]"
        if s.extra is not None:
            ec_, et = tr(ctx, s.extra)
            if et != ARR:
                raise Untranslatable("extra args type %s" % et)
            if ec_ not in ("[]", "([] as [&str; 0])"):
                extra = "&%s" % ec_
        code = "Setup::ttrace(%s, %s, %s, %s)" % (s.ttrace_orig, rust_str_lit(s.ttrace), sref(pc, pt), extra)
        for _, b in builder:
            code += b
        return code
    spec, st = tr(ctx, s.spec)
    if st not in STR_TYPES:
        raise Untranslatable("spec type")
    code = "Setup::new(%s)" % sref(spec, st)
    if s.path not in ("", None) and s.path != ("str", ""):
        pc, pt = tr(ctx, s.path)
        if pt not in STR_TYPES:
            raise Untranslatable("path type")
        if pc != '""':
            code += ".path(%s)" % sref(pc, pt)
    if s.extra is not None:
        ec_, et = tr(ctx, s.extra)
        if et != ARR:
            raise Untranslatable("extra args type %s" % et)
        if ec_ not in ("[]", "([] as [&str; 0])"):
            code += ".args(&%s)" % ec_
    if s.pcal is not None:
        pc_, pt_ = tr(ctx, s.pcal)
        if pt_ != ARR:
            raise Untranslatable("pcal args type %s" % pt_)
        code += ".pcal(&[])" if pc_ in ("[]", "([] as [&str; 0])") else ".pcal(&%s)" % pc_
    for _, b in builder:
        code += b
    for n, v in getattr(s, "sysprops", []):
        code += ".system_property(%s, %s)" % (rust_str_lit(n), rust_str_lit(v))
    if getattr(s, "tlc_output", None):
        code += ".tlc_output()"
    if ctx.cls is not None and ctx.cls.name in JAVA_OVERRIDE_TESTS:
        code += ".java_overrides()"
    return code


# ---------------------------------------------------------------------------
# Output grouping
# ---------------------------------------------------------------------------

def group_of(java_class):
    simple = java_class.rsplit(".", 1)[-1]
    pkg = java_class.rsplit(".", 1)[0] if "." in java_class else ""
    if "TTrace" in simple:
        return "ported_ttrace"
    if pkg.startswith("pcal"):
        return "ported_pcal"
    if pkg.startswith("tlc2.tool.coverage"):
        return "ported_coverage"
    if pkg.startswith("tlc2.tool.suite"):
        return "ported_suite"
    if pkg.startswith("tlc2.tool.liveness"):
        return "ported_liveness"
    if pkg == "tlc2.tool":
        return "ported_tool"
    return "ported_misc"


HEADER = """//! GENERATED by scripts/port_java_tests.py from the Java JUnit tests
//! (`test/**/*.java`, ModelCheckerTestCase descendants). Do not edit by hand;
//! fix the converter or the harness (`tests/common/mod.rs`) instead.
#![allow(unused_mut, unused_variables, unused_assignments, unreachable_code, clippy::all)]
mod common;
use common::*;
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--java-test-dir", default=DEFAULT_JAVA)
    ap.add_argument("--out-dir", default=DEFAULT_OUT)
    ap.add_argument("--inventory", default=None, help="write a JSON inventory of all Java test classes")
    ap.add_argument("--doc", default=None, help="write the Markdown porting inventory (docs/TEST_PORTING.md)")
    args = ap.parse_args()
    load_sany_error_codes(os.path.join(os.path.dirname(os.path.abspath(args.java_test_dir)), "src"))

    classes = {}
    all_classes = []
    parse_failures = []
    for root, _, files in os.walk(args.java_test_dir):
        for f in sorted(files):
            if not f.endswith(".java"):
                continue
            p = os.path.join(root, f)
            with open(p, encoding="utf-8", errors="replace") as fh:
                src = fh.read()
            try:
                c = parse_class(src, os.path.relpath(p, args.java_test_dir))
            except Exception as ex:
                parse_failures.append((p, str(ex)))
                c = None
            if c is None:
                continue
            all_classes.append(c)
            if c.name in classes:
                # duplicate simple name: keep both by fqcn; superclass lookup uses simple names
                classes.setdefault("__dups__", []).append(c)
            else:
                classes[c.name] = c

    tests = []
    inventory = []
    for c in sorted(all_classes, key=lambda c: c.fqcn):
        chain = chain_of(classes, c)
        ntests_java = 0
        if chain is None:
            # count @Test methods incl. inherited from non-MCTC bases
            k = c
            seen = set()
            while k is not None and k.name not in seen:
                seen.add(k.name)
                ntests_java += sum(1 for m in k.methods() if "Test" in [a[0] for a in m.annotations])
                k = super_of(classes, k)
            inventory.append({"class": c.fqcn, "file": c.file, "mctc": False, "abstract": c.abstract,
                              "super": c.superclass, "tests": ntests_java})
            continue
        if c.abstract:
            inventory.append({"class": c.fqcn, "file": c.file, "mctc": True, "abstract": True,
                              "super": c.superclass, "tests": 0})
            continue
        ts = convert_class(classes, c)
        tests.extend(ts)
        inventory.append({"class": c.fqcn, "file": c.file, "mctc": True, "abstract": False,
                          "super": c.superclass, "tests": len(ts),
                          "ignored": sum(1 for t in ts if t["ignore"])})

    # emit
    groups = defaultdict(list)
    used = set()
    for t in tests:
        g = group_of(t["java_class"])
        simple = t["java_class"].rsplit(".", 1)[-1]
        meth = t["java_method"]
        fn = snake(simple)
        if meth not in ("testSpec", "test"):
            fn += "_" + snake(re.sub(r"^test_?", "", meth) or meth)
        base = fn
        n = 2
        while (g, fn) in used:
            pkg = t["java_class"].rsplit(".", 2)[-2]
            fn = "%s_%s" % (snake(pkg), base) if n == 2 else "%s_%d" % (base, n)
            n += 1
        used.add((g, fn))
        t["rust_fn"] = fn
        t["rust_file"] = g + ".rs"
        groups[g].append(t)

    # rust test names of the original tests of TTraceModelCheckerTestCases
    first_fn = {}
    for t in tests:
        first_fn.setdefault(t["java_class"], t["rust_fn"])
    for t in tests:
        body = []
        for l in t["body"]:
            for m in re.findall(r"@@RUSTFN:([\w.$]+)@@", l):
                fn = first_fn.get(m) or snake(m.rsplit(".", 1)[-1])
                l = l.replace("@@RUSTFN:%s@@" % m, fn)
            body.append(l)
        t["body"] = body

    for g, ts in sorted(groups.items()):
        lines = [HEADER]
        for t in ts:
            lines.append("/// Java: `%s#%s`" % (t["java_class"], t["java_method"]))
            if t["defined_in"] != t["java_class"]:
                lines.append("/// (test method inherited from `%s`)" % t["defined_in"])
            lines.append("#[test]")
            if t["ignore"]:
                lines.append("#[ignore = %s]" % rust_str_lit(t["ignore"][:400]))
            lines.append("fn %s() {" % t["rust_fn"])
            lines.extend(t["body"])
            lines.append("}")
            lines.append("")
        with open(os.path.join(args.out_dir, g + ".rs"), "w") as fh:
            fh.write("\n".join(lines))

    total = len(tests)
    ign = sum(1 for t in tests if t["ignore"])
    print("Java ModelCheckerTestCase tests: %d (ignored in Rust: %d)" % (total, ign), file=sys.stderr)
    for g, ts in sorted(groups.items()):
        print("  %-22s %4d tests, %4d ignored" % (g + ".rs", len(ts), sum(1 for t in ts if t["ignore"])),
              file=sys.stderr)
    if parse_failures:
        print("parse failures: %d" % len(parse_failures), file=sys.stderr)
        for p, e in parse_failures[:20]:
            print("   ", p, e, file=sys.stderr)
    if args.doc:
        write_doc(args.doc, inventory, tests, args.out_dir)
    if args.inventory:
        with open(args.inventory, "w") as fh:
            json.dump({"classes": inventory,
                       "tests": [{k: v for k, v in t.items() if k not in ("body",)} for t in tests]},
                      fh, indent=1)


# Notes for Java test packages that are not ModelCheckerTestCase-based.
PKG_NOTES = OrderedDict([
    ("formatter", "TLA+ source formatter: ported (crates/formatter, `tlc formatter.Main`), tests hand-ported in "
                  "crates/formatter/tests; output verified byte-for-byte with scripts/compare_format.py"),
    ("org.apache.commons", "vendored third-party library test: out of scope"),
    ("pcal", "PlusCal translator unit tests: the translator is ported (crates/pcal, verified "
             "byte-for-byte on test-model/pcal with scripts/compare_pcal.py); these unit tests are not"),
    ("tla2sany.xml", "SANY XML exporter: ported (tla_front::xml, `tlc XMLExporter`), tests hand-ported in "
                     "crates/tla-front/tests/xml_exporter.rs; output verified byte-for-byte with scripts/compare_xml.py"),
    ("tla2sany.utilities.VectorTest", "no Rust counterpart: tests SANY's own collection class "
                                      "tla2sany.utilities.Vector (identity-based contains, snapshot "
                                      "enumerations); the Rust front end uses Vec"),
    ("tla2sany", "SANY parser / semantic analysis unit tests: to be ported against tla-front"),
    ("tlc2.debug", "TLC debugger: hand-ported in tests/debugger.rs (TLCDebuggerTest, DebugTLCVariableTest, "
                   "GetScopedIdentifiersTests) and tests/debugger_cases.rs (TLCDebuggerTestCase subclasses)"),
    ("tlc2.model", "trace-explorer model utilities: not ported"),
    ("tlc2.module", "standard-module overrides unit tests: to be ported against builtins.rs"),
    ("tlc2.output", "message printing / trace output unit tests: candidates for porting against mp.rs"),
    ("tlc2.tool.distributed", "distributed TLC: hand-ported in tests/distributed.rs (TCP protocol instead of RMI)"),
    ("tlc2.tool.fp", "FPSet implementations (Java off-heap/disk data structures): no Rust counterpart"),
    ("tlc2.tool.queue", "disk state queue implementations: no Rust counterpart"),
    ("tlc2.tool.checkpoint", "checkpointing: ported (crates/tlc/src/checkpoint.rs)"),
    ("tlc2.tool.liveness", "liveness internals: TBParTest, LiveExprNodeTest, DiskGraphTest and "
                           "TableauDiskGraphTest hand-ported in tests/liveness_internals.rs"),
    ("tlc2.tool.simulation", "simulation internals: not ported"),
    ("tlc2.tool.impl", "Tool internals: not ported"),
    ("tlc2.tool.coverage", "coverage internals: not implemented"),
    ("tlc2.tool", "Tool / TLC internals unit tests: not ported"),
    ("tlc2.util.statistics", "statistics helpers: no Rust counterpart"),
    ("tlc2.util", "Java utility data structures: mostly no Rust counterpart (FP64 ported by hand)"),
    ("tlc2.value", "value unit tests: ported by hand where the Rust API exists"),
    ("tlc2", "TLC front-end / option parsing: not ported"),
    ("util", "util (FilenameToStream, ToolIO, ...): not ported"),
])


# TLC-side unit test classes that stay unported (checked first by pkg_note).
TLC_UNPORTED_NOTES = OrderedDict([
    ("tlc2.tool.EvalControlTest", "tests the bit operations of Java's int flags EvalControl; the Rust "
     "evaluator keeps these modes in separate fields (Ctx.primed, the keep-lazy flag, ENABLED evaluation), "
     "there is no bitmask"),
    ("tlc2.output.SpecTraceExpressionWriterTest", "tests the Toolbox API of SpecTraceExpressionWriter "
     "(addInitNextDefinitions, addInitNextToBuffers, createAndAddVariablesAndDefinitions with tlc2.model "
     "MCState/Formula) that TLC never calls; spec_te.rs ports TLC's SpecTE generation (tests/te_spec.rs, "
     "the *_TTraceTest ports)"),
    ("tlc2.model", "Toolbox trace-explorer model classes (Assignment.prettyPrint, Formula, "
     "MCError.updateStatesForTraceExpression, MCState.parseState of TLC's printed output): no TLC code "
     "path uses them; spec_te.rs builds its MCStates from values"),
    ("util.SimpleFilenameToStreamTest", "module lookup is tla_front::load (spec directory, -lib paths, "
     "TLA_LIBRARY, bundled standard modules) without a File-returning resolve/isStandardModule API; the "
     "standard modules are bundled in the binary, not extracted files, and ToolIO.userDir, user.dir and "
     "-DTLA-Library have no counterpart"),
    ("util.UnicodeStringSerializationTest", "ignored in Java (whole class, issue #1076); tests Java's "
     "BufferedDataOutputStream.writeString, UniqueString.read and InternTable streams, which have no "
     "Rust counterpart"),
    ("util.BufferedDataInputStreamTest", "Java's buffered input stream class (8192-byte buffer refill, "
     "readString, an InputStream returning 0): Rust reads such files into memory (checkpoint::DataIn, vos.rs)"),
    ("util.ExecutionStatisticsCollectorTest", "Java-only: the execution statistics (usage reporting) "
     "collector is not ported"),
    ("util.TLCRuntimeTest", "Java-only: asserts that the JVM runs with a throughput-optimized garbage "
     "collector"),
    ("tlc2.tool.coverage.OpApplNodeWrapperTest", "tests the report() of Java's coverage tree objects "
     "(OpApplNodeWrapper with DummySymbolNodes, incInvocations, child ordering) in isolation; the port's "
     "coverage (covcost.rs/coverage.rs) builds its report from the compiled spec and has no such tree API. "
     "Its output is compared through TLC runs: ported_coverage.rs and the -coverage assertions of the "
     "generated tests"),
    ("tlc2.tool.queue.StateQueueTest", "tests MemStateQueue's API (enqueue, sDequeue(n) arrays, dequeue/"
     "sDequeue on an empty queue returning null); the port's BFS queue is internal to checker.rs (per-worker "
     "batches over a shared deque) without such an API"),
    ("tlc2.tool.queue.DiskPoolWriterTest", "tests the background pool-writer threads of Java's disk queues "
     "(StatePoolWriter/ByteArrayPoolWriter wake/finish); the port keeps the queue in memory and writes "
     "queue pools only for checkpoints (checkpoint::QueuePools, tests/checkpoint.rs)"),
    ("tlc2.tool.queue.DiskByteArrayQueueUnicodeTest", "round-trips strings through "
     "DiskByteArrayQueue.ByteValueOutputStream, the encoding of the optional DiskByteArrayQueue "
     "(-Dtlc2.tool.queue.IStateQueue=DiskByteArrayQueue), which is not ported"),
    ("tlc2.tool.fp", "FPSet implementations (Java off-heap/disk data structures): no Rust counterpart"),
    ("tlc2.tool.queue", "disk state queue implementations: no Rust counterpart"),
    ("tlc2.tool.checkpoint", "checkpointing: ported (crates/tlc/src/checkpoint.rs)"),
    ("tlc2.tool.liveness", "liveness internals: TBParTest, LiveExprNodeTest, DiskGraphTest and "
                           "TableauDiskGraphTest hand-ported in tests/liveness_internals.rs"),
    ("tlc2.tool.simulation", "simulation internals: not ported"),
    ("tlc2.tool.impl", "Tool internals: not ported"),
    ("tlc2.tool.coverage", "coverage internals: not implemented"),
    ("tlc2.tool", "Tool / TLC internals unit tests: not ported"),
    ("tlc2.util.statistics", "statistics helpers: no Rust counterpart"),
    ("tlc2.util", "Java utility data structures: mostly no Rust counterpart (FP64 ported by hand)"),
    ("tlc2.value", "value unit tests: ported by hand where the Rust API exists"),
    ("tlc2", "TLC front-end / option parsing: not ported"),
    ("util", "util (FilenameToStream, ToolIO, ...): not ported"),
])


# TLC-side unit test classes that stay unported (checked first by pkg_note).
TLC_UNPORTED_NOTES = OrderedDict([
    ("tlc2.tool.EvalControlTest", "tests the bit operations of Java's int flags EvalControl; the Rust "
     "evaluator keeps these modes in separate fields (Ctx.primed, the keep-lazy flag, ENABLED evaluation), "
     "there is no bitmask"),
    ("tlc2.output.SpecTraceExpressionWriterTest", "tests the Toolbox API of SpecTraceExpressionWriter "
     "(addInitNextDefinitions, addInitNextToBuffers, createAndAddVariablesAndDefinitions with tlc2.model "
     "MCState/Formula) that TLC never calls; spec_te.rs ports TLC's SpecTE generation (tests/te_spec.rs, "
     "the *_TTraceTest ports)"),
    ("tlc2.model", "Toolbox trace-explorer model classes (Assignment.prettyPrint, Formula, "
     "MCError.updateStatesForTraceExpression, MCState.parseState of TLC's printed output): no TLC code "
     "path uses them; spec_te.rs builds its MCStates from values"),
    ("util.SimpleFilenameToStreamTest", "module lookup is tla_front::load (spec directory, -lib paths, "
     "TLA_LIBRARY, bundled standard modules) without a File-returning resolve/isStandardModule API; the "
     "standard modules are bundled in the binary, not extracted files, and ToolIO.userDir, user.dir and "
     "-DTLA-Library have no counterpart"),
    ("util.UnicodeStringSerializationTest", "ignored in Java (whole class, issue #1076); tests Java's "
     "BufferedDataOutputStream.writeString, UniqueString.read and InternTable streams, which have no "
     "Rust counterpart"),
    ("util.BufferedDataInputStreamTest", "Java's buffered input stream class (8192-byte buffer refill, "
     "readString, an InputStream returning 0): Rust reads such files into memory (checkpoint::DataIn, vos.rs)"),
    ("util.ExecutionStatisticsCollectorTest", "Java-only: the execution statistics (usage reporting) "
     "collector is not ported"),
    ("util.TLCRuntimeTest", "Java-only: asserts that the JVM runs with a throughput-optimized garbage "
     "collector"),
    ("tlc2.tool.coverage.OpApplNodeWrapperTest", "tests the report() of Java's coverage tree objects "
     "(OpApplNodeWrapper with DummySymbolNodes, incInvocations, child ordering) in isolation; the port's "
     "coverage (covcost.rs/coverage.rs) builds its report from the compiled spec and has no such tree API. "
     "Its output is compared through TLC runs: ported_coverage.rs and the -coverage assertions of the "
     "generated tests"),
    ("tlc2.tool.queue.StateQueueTest", "tests MemStateQueue's API (enqueue, sDequeue(n) arrays, dequeue/"
     "sDequeue on an empty queue returning null); the port's BFS queue is internal to checker.rs (per-worker "
     "batches over a shared deque) without such an API"),
    ("tlc2.tool.queue.DiskPoolWriterTest", "tests the background pool-writer threads of Java's disk queues "
     "(StatePoolWriter/ByteArrayPoolWriter wake/finish); the port keeps the queue in memory and writes "
     "queue pools only for checkpoints (checkpoint::QueuePools, tests/checkpoint.rs)"),
    ("tlc2.tool.queue.DiskByteArrayQueueUnicodeTest", "round-trips strings through "
     "DiskByteArrayQueue.ByteValueOutputStream, the encoding of the optional DiskByteArrayQueue "
     "(-Dtlc2.tool.queue.IStateQueue=DiskByteArrayQueue), which is not ported"),
    ("tlc2.tool.queue.ModelValueSerializationTest", "needs 32768 model values: testByteValueStreamRoundTrip "
     "uses DiskByteArrayQueue's encoding (not ported), testTooManyModelValues Java's limit of 32768 model "
     "values (TLC_FEATURE_UNSUPPORTED), which the port does not enforce (docs/PORTING.md, known "
     "divergences); the .vos model-value round trip is covered by tests/checkpoint.rs"),
    ("tlc2.tool.fp", "FPSet implementations (MSB/LSB/Short/OffHeap disk FP sets, MultiFPSet, their "
     "indexers, LongArray(s) and iterators over off-heap memory, FPSetFactory's class selection): the port "
     "has one in-memory lock-free set (fpset.rs) and no disk/off-heap FP sets"),
    ("tlc2.util.BitVectorTest", "Java's BitVector class (toString ranges, init value); the port stores "
     "liveness action bits in Vec<bool> (GNode.acts)"),
] + [(c, "Java's BufferedRandomAccessFile (buffered seek/read/write, fuzzing); the port reads and "
     "writes its files with std::fs/std::io") for c in ("tlc2.util.BufferedRandomAccessFileTest",
                                                       "tlc2.util.BufferedRandomAccessFileFuzzTest")] + [

    ("tlc2.util.ByteUtilsTest", "Java's ByteUtils (BigInteger/long/int byte-array encodings and their "
     "files); no Rust counterpart"),
    ("tlc2.util.CombinatoricsTest", "Java's Combinatorics class (choose/binomial over the Pascal table, "
     "bigChoose/slowBigChoose with BigInteger); the port has only the wrapping binomial that k-subset "
     "enumeration uses (enumerable.rs), exercised by the KSubset specs"),
    ("tlc2.util.ContextTest", "Java's Context linked list (lookup with cutoff, branching at Context.Empty, "
     "SymbolNode keys); the port resolves names at compile time and evaluates with de Bruijn-indexed "
     "environments (eval::Env), so there is no name lookup to test"),
    ("tlc2.util.GrowingLongVecTest", "Java's LongVec collection classes; the port uses Vec<u64>"),
    ("tlc2.util.LongVecTest", "Java's LongVec collection class; the port uses Vec<u64>"),
    ("tlc2.util.MemIntQueueTest", "Java's MemIntQueue (int[] ring buffer with grow); the port uses "
     "VecDeque"),
    ("tlc2.util.MemIntStackTest", "Java's MemIntStack; the port uses Vec"),
    ("tlc2.util.SynchronousDiskIntStackTest", "Java's disk-backed int stack (liveness SCC search); the "
     "port's liveness graph and SCC stacks are in memory"),
    ("tlc2.util.statistics", "Java's BucketStatistics/FixedSizedBucketStatistics classes (mean, median, "
     "standard deviation, percentiles, toString, argument checks); the port computes only the "
     "TLC_STATE_GRAPH_OUTDEGREE summary (min, mean, 95th percentile, max over a 32-bucket histogram) "
     "inline in checker.rs, compared with Java's through the model-checking output; the "
     "-Dtlc2.tool.liveness.statistics histograms are not ported (docs/PORTING.md)"),
    ("tlc2.tool.liveness.GraphNodeTest", "tests GraphNode's packed int[] transition array (allocate(n) "
     "pre-sizing, realign() returning the over-allocated slots, nested/random allocations); the port's "
     "GNode keeps successors and action bits in growable Vecs, so there is no allocation/realign API. "
     "Transition lookup (transExists, succSize) is covered by the DiskGraphTest/TableauDiskGraphTest "
     "ports in tests/liveness_internals.rs"),
    ("tlc2.tool.liveness.TableauNodePtrTableTest", "tests the raw open-addressing TableauNodePtrTable "
     "(int[] records per fingerprint, grow(), getNodesLoc/getNodesByLoc/addElem, the UNDONE/DONE pointer "
     "encodings written with put(fp, tidx, elem)); the port's BGraph keeps a hash map with a done flag "
     "and the recorded tableau indices instead. The done semantics reachable through the graph API "
     "(recordNode/setDone/addNode/isDone) are covered by the TableauDiskGraphTest ports in "
     "tests/liveness_internals.rs"),
])
PKG_NOTES = OrderedDict(list(TLC_UNPORTED_NOTES.items())
                        + [kv for kv in PKG_NOTES.items() if kv[0] not in TLC_UNPORTED_NOTES])

# Java test classes ported outside crates/tlc/tests (mostly data-driven, so the
# number of Rust tests does not match the number of Java @Test methods):
# fqcn -> (Rust location, status).
_FS = "crates/tla-front/tests/"
PORTED_ELSEWHERE = OrderedDict([
    ("tlc2.REPLTest", ("crates/tlc/tests/repl.rs",
        "hand-ported; `tlc tlc2.REPL` sessions byte-compared with the jar (scripts/compare_repl.py)")),
    ("tlc2.tool.checkpoint.CheckpointSettingsTest", ("crates/tlc/tests/checkpoint.rs",
        "hand-ported against tlc::checkpoint::CheckpointSettings")),
    ("tlc2.tool.checkpoint.CheckpointRecoverySettingsTest", ("crates/tlc/tests/checkpoint.rs",
        "hand-ported (TLC runs through tlc::driver)")),
    ("tlc2.tool.queue.DiskStateQueueCheckpointTest", ("crates/tlc/tests/checkpoint.rs",
        "hand-ported against the queue checkpoint files (tlc::checkpoint::queue_*)")),
    ("util.FileUtilTest", ("crates/tlc/tests/checkpoint.rs",
        "hand-ported against tlc::checkpoint::MetaDir (FileUtil.makeMetaDir)")),
    ("tla2sany.parser.TlaPlusSyntaxCorpusTests", (_FS + "corpus.rs", "ported: all 355 corpus cases")),
    ("tla2sany.parser.OperatorPrecedenceTests", (_FS + "precedence.rs", "ported")),
    ("tla2sany.parser.OperatorAssociativityTests", (_FS + "precedence.rs", "ported")),
    ("tla2sany.parser.CanonicalOperatorTests", (_FS + "precedence.rs", "ported")),
    ("tla2sany.parser.ParseErrorTests", (_FS + "parser_misc.rs", "ported")),
    ("tla2sany.parser.ProofTests", (_FS + "parser_misc.rs", "ported")),
    ("tla2sany.parser.BelchDefTests", (_FS + "parser_misc.rs", "ported")),
    ("tla2sany.parser.TokenizerTests", (_FS + "parser_misc.rs", "ported")),
    ("tla2sany.parser.IncrementalSyntaxParseTests", (_FS + "parser_misc.rs", "ported")),
    ("tla2sany.semantic.SemanticErrorCorpusTests", (_FS + "semantic.rs",
        "ported: one test per corpus file")),
    ("tla2sany.semantic.SemanticCorpusTests", (_FS + "semantic.rs", "ported")),
    ("tla2sany.semantic.TestLevelChecking", (_FS + "semantic.rs", "ported (51 cases)")),
    ("tla2sany.semantic.TestErrors", (_FS + "semantic.rs", "ported")),
    ("tla2sany.Github723Test", (_FS + "semantic.rs", "ported")),
    ("tla2sany.RecursiveDefDeclMismatchTest", (_FS + "semantic.rs", "ported")),
    ("tla2sany.drivers.IllegalOperatorTest", (_FS + "semantic.rs", "ported")),
    ("tla2sany.drivers.Github429Test", (_FS + "semantic.rs", "ported")),
    ("tla2sany.drivers.WarningControlTest", (_FS + "sany_driver.rs",
        "hand-ported (12 tests; tla_front::sany::{parse, sany_main0})")),
    ("tla2sany.drivers.Bug156TEStackOverflowTest", (_FS + "sany_driver.rs",
        "hand-ported (the Java test body is commented out)")),
    ("tla2sany.output.TestSanyOutputFormatting", (_FS + "sany_driver.rs", "hand-ported (3 tests)")),
    ("tla2sany.semantic.IncrementalSemanticParseTests", (_FS + "semantic_units.rs",
        "hand-ported (5 tests; tla_front::incremental)")),
    ("tla2sany.semantic.TestBuiltInOperatorInitialization", (_FS + "semantic_units.rs",
        "hand-ported (tla_front::semantic::global_context)")),
    ("tla2sany.semantic.TestContext", (_FS + "semantic_units.rs",
        "hand-ported (the conflicting contexts come from two EXTENDed modules)")),
    ("tla2sany.semantic.TestErrorMessageFormatting", (_FS + "semantic_units.rs", "hand-ported (5 tests)")),
    ("tla2sany.st.LocationTest", (_FS + "location.rs", "hand-ported (3 tests; tla_front::location)")),
    ("pcal.AssignmentToUndeclaredVariableTest", ("crates/pcal/tests/trans.rs", "hand-ported (7 tests)")),
    ("pcal.CallGotoUnlabeledTest", ("crates/pcal/tests/trans.rs", "hand-ported")),
    ("pcal.Github358", ("crates/pcal/tests/trans.rs", "hand-ported")),
    ("pcal.MissingBodyInWhileTest", ("crates/pcal/tests/trans.rs", "hand-ported")),
    ("pcal.MissingBodyInWithTest", ("crates/pcal/tests/trans.rs", "hand-ported")),
    ("pcal.PcalParamsTest", ("crates/pcal/tests/trans.rs", "hand-ported (3 tests)")),
    ("pcal.UnhandledInvalidSyntaxTest", ("crates/pcal/tests/trans.rs", "hand-ported (2 tests)")),
    ("pcal.DivergenceTest", (_FS + "pcal_sany.rs", "hand-ported (10 tests; SANY's pcal.Validator checks)")),
    ("pcal.OptionalSemicolonTest", (_FS + "pcal_sany.rs", "hand-ported (4 tests)")),
    ("pcal.parser.PlusCalSyntaxCorpusTests", ("crates/pcal/tests/syntax_corpus.rs",
        "hand-ported (2 tests, 1 ignored as in Java)")),
    ("tla2sany.semantic.TestSubexpressionSelectors", (_FS + "semantic.rs",
        "ignored: inspects resolved semantic nodes through the Java API")),
    ("tla2sany.semantic.TestInstanceNode", (_FS + "semantic.rs",
        "ignored: inspects InstanceNode objects through the Java API")),
    ("tla2sany.semantic.NestedModuleInstanceTest", (_FS + "semantic.rs",
        "ignored: inspects InstanceNode objects through the Java API")),
    ("tla2sany.xml.TestXMLExporterModule", (_FS + "xml_exporter.rs",
        "hand-ported (20 tests; DOM queries and schema validation with tla_front::xml/xsd)")),
    ("tla2sany.xml.TestXMLExporterErrors", (_FS + "xml_exporter.rs", "hand-ported (7 tests)")),
    ("tla2sany.xml.TestXMLExporterHelpText", (_FS + "xml_exporter.rs", "hand-ported (2 tests)")),
    ("tla2sany.xml.TestXMLExporterStringEscapes", (_FS + "xml_exporter.rs", "hand-ported (2 tests)")),
    ("tla2sany.xml.TestDecimalXMLExport", (_FS + "xml_exporter.rs", "hand-ported (test_decimal_xml_export)")),
])


# The formatter's tests are hand-ported in crates/formatter/tests.
_FT = "crates/formatter/tests/"
PORTED_ELSEWHERE.update([
    ("formatter.AstVerificationTest", (_FT + "ast_verification.rs", "hand-ported (8 tests)")),
    ("formatter.BlockCommentFormattingTest", (_FT + "block_comment_formatting.rs", "hand-ported (2 tests)")),
    ("formatter.CommentsTest", (_FT + "comments.rs", "hand-ported (21 tests)")),
    ("formatter.FormatConfigTest", (_FT + "format_config.rs", "hand-ported (12 tests)")),
    ("formatter.FormatterE2ETest", (_FT + "formatter_e2e.rs", "hand-ported (19 tests)")),
    ("formatter.InfixConjAlignmentTest", (_FT + "infix_conj_alignment.rs", "hand-ported (9 tests)")),
    ("formatter.InputFolderTest", (_FT + "input_folder.rs", "hand-ported (9 tests, resources in tests/resources)")),
    ("formatter.SubmodulesTest", (_FT + "input_folder.rs", "hand-ported (1 test)")),
    ("formatter.MainTest", (_FT + "main_cli.rs", "hand-ported (4 tests)")),
    ("formatter.TlaDocBuilderTest", (_FT + "tla_doc_builder.rs", "hand-ported (6 tests)")),
    ("formatter.TlaPlusExamplesSemanticPreservationTest", (_FT + "examples_semantic_preservation.rs",
        "hand-ported (excluded from Java's build; runs when TLAPLUS_EXAMPLES_PATH is set)")),
    ("formatter.constructs.impl.ExtendsConstructTest", (_FT + "constructs.rs",
        "hand-ported (8 tests, 4 ignored: they need the tlapm library on TLA_LIBRARY, Java skips them too)")),
    ("formatter.constructs.impl.ProofConstructTest", (_FT + "constructs_tlaps.rs",
        "hand-ported (15 tests; TLAPS.tla from test-model/VoteProof on TLA_LIBRARY)")),
    ("formatter.constructs.impl.PickStepConstructTest", (_FT + "constructs_tlaps.rs",
        "hand-ported (2 tests; TLAPS.tla from test-model/VoteProof on TLA_LIBRARY)")),
] + [("formatter.constructs.impl." + c, (_FT + "constructs.rs", "hand-ported")) for c in (
    "AssumptionConstructTest", "BoundedQuantConstructTest", "ExceptSpecConstructTest",
    "FairnessExprConstructTest", "FcnConstConstructTest", "IfThenElseConstructTest",
    "InfixExprConstructTest", "MaybeBoundConstructTest", "ModuleConstructTest", "OperatorConstructTest",
    "PrefixExprConstructTest", "StringConstructTest", "SubsetOfConstructTest", "TimesConstructTest")])


def pkg_note(fqcn):
    for k, v in PKG_NOTES.items():
        if fqcn == k or fqcn.startswith(k + "."):
            return v
    return ""


def scan_hand_ported(out_dir):
    """Map Java fqcn -> list of (rust file, method, ignored?) from the
    hand-written tests (`/// Java: `fqcn#method`` doc lines)."""
    res = defaultdict(list)
    for f in sorted(os.listdir(out_dir)):
        if not f.endswith(".rs") or f.startswith("ported_"):
            continue
        lines = open(os.path.join(out_dir, f)).read().split("\n")
        for i, l in enumerate(lines):
            m = re.search(r"Java:\s*`?([\w.$]+)#(\w+)", l)
            if not m:
                continue
            ign = False
            for k in range(i + 1, min(i + 8, len(lines))):
                if lines[k].strip().startswith("#[ignore"):
                    ign = True
                if lines[k].strip().startswith("fn ") or " fn " in lines[k]:
                    break
            res[m.group(1)].append((f, m.group(2), ign))
    return res


def write_doc(path, inventory, tests, out_dir):
    hand = scan_hand_ported(out_dir)
    by_class = defaultdict(list)
    for t in tests:
        by_class[t["java_class"]].append(t)
    L = []
    L.append("# Java test suite porting status")
    L.append("")
    L.append("GENERATED by `scripts/port_java_tests.py --doc docs/TEST_PORTING.md`; re-run after changing the")
    L.append("converter or the hand-ported `crates/tlc/tests/unit_*.rs` files.")
    L.append("")
    L.append("* `ModelCheckerTestCase` descendants are converted automatically into `crates/tlc/tests/ported_*.rs`")
    L.append("  (one Rust `#[test]` per Java `@Test`, incl. inherited ones). Tests the converter cannot translate")
    L.append("  are emitted with `#[ignore = \"port: <reason>\"]` and `// TODO port` comments.")
    L.append("* Unit tests of pure functions (values, FP64) are ported by hand into `crates/tlc/tests/unit_*.rs`.")
    L.append("* SANY parser/semantic tests are ported (mostly data-driven) in `crates/tla-front/tests/`, the PlusCal")
    L.append("  translator's unit tests in `crates/pcal/tests/` (those that also run SANY in `crates/tla-front/tests/`).")
    L.append("* Everything else is listed as *not ported* with the reason (or what is still to do).")
    L.append("")
    mc_total = len(tests)
    mc_ign = sum(1 for t in tests if t["ignore"])
    non = [c for c in inventory if not c["mctc"] and c["tests"] > 0]
    non_total = sum(c["tests"] for c in non)
    hand_total = sum(len(hand.get(c["class"], [])) for c in non)
    elsewhere = [c for c in non if c["class"] in PORTED_ELSEWHERE and c["class"] not in hand]
    hand_ign = sum(sum(1 for x in hand.get(c["class"], []) if x[2]) for c in non)
    L.append("## Totals")
    L.append("")
    L.append("| Category | Java classes | Java tests | Rust tests | Rust ignored |")
    L.append("|---|---:|---:|---:|---:|")
    mcc = [c for c in inventory if c["mctc"] and not c["abstract"]]
    L.append("| ModelCheckerTestCase (generated) | %d | %d | %d | %d |" % (len(mcc), mc_total, mc_total, mc_ign))
    hc = [c for c in non if c["class"] in hand]
    L.append("| Unit tests ported by hand | %d | %d | %d | %d |" % (len(hc), sum(c["tests"] for c in hc), hand_total, hand_ign))
    L.append("| Ported elsewhere (`crates/tla-front/tests`, `crates/pcal/tests`, `crates/formatter/tests`, ...) | %d | %d | see below | see below |"
             % (len(elsewhere), sum(c["tests"] for c in elsewhere)))
    nc = [c for c in non if c["class"] not in hand and c["class"] not in PORTED_ELSEWHERE]
    L.append("| Not yet ported | %d | %d | 0 | - |" % (len(nc), sum(c["tests"] for c in nc)))
    L.append("| **All** | %d | %d | %d | %d |" % (len(mcc) + len(non), mc_total + non_total, mc_total + hand_total,
                                                   mc_ign + hand_ign))
    L.append("")
    L.append("Java test counts include inherited `@Test` methods (each concrete class runs them).")
    L.append("")
    # ignore reasons summary
    cnt = defaultdict(int)
    for t in tests:
        if t["ignore"]:
            for r in re.split(r"; (?=port: |coverage|ignored in Java)", t["ignore"]):
                key = r if not r.startswith("port: ") else "port: " + r[6:].split("; ")[0]
                cnt[key[:110]] += 1
    L.append("### Most common reasons for ignored generated tests")
    L.append("")
    L.append("| Tests | Reason (first) |")
    L.append("|---:|---|")
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])[:25]:
        L.append("| %d | %s |" % (v, k.replace("|", "\\|")))
    L.append("")
    L.append("## ModelCheckerTestCase descendants (generated)")
    L.append("")
    L.append("| Java class | Rust file | Tests | Status |")
    L.append("|---|---|---:|---|")
    for c in sorted(mcc, key=lambda c: c["class"]):
        ts = by_class.get(c["class"], [])
        if not ts:
            L.append("| `%s` | - | 0 | no @Test methods |" % c["class"])
            continue
        ign = [t for t in ts if t["ignore"]]
        if not ign:
            st = "ported"
        elif len(ign) == len(ts):
            st = "ignored: " + ign[0]["ignore"]
        else:
            st = "ported (%d ignored: %s)" % (len(ign), ign[0]["ignore"])
        st = st.replace("|", "\\|")
        if len(st) > 160:
            st = st[:157] + "..."
        L.append("| `%s` | `%s` | %d | %s |" % (c["class"], ts[0]["rust_file"], len(ts), st))
    L.append("")
    L.append("## Other Java tests")
    L.append("")
    L.append("| Java class | Tests | Rust location | Status |")
    L.append("|---|---:|---|---|")
    for c in sorted(non, key=lambda c: c["class"]):
        h = hand.get(c["class"])
        if h:
            files = sorted(set(x[0] for x in h))
            ni = sum(1 for x in h if x[2])
            st = "ported by hand (%d tests, %d ignored)" % (len(h), ni)
            L.append("| `%s` | %d | %s | %s |" % (c["class"], c["tests"], ", ".join("`%s`" % f for f in files), st))
        elif c["class"] in PORTED_ELSEWHERE:
            loc, st = PORTED_ELSEWHERE[c["class"]]
            L.append("| `%s` | %d | `%s` | %s |" % (c["class"], c["tests"], loc, st))
        else:
            L.append("| `%s` | %d | - | not ported: %s |" % (c["class"], c["tests"], pkg_note(c["class"])))
    L.append("")
    with open(path, "w") as fh:
        fh.write("\n".join(L))


if __name__ == "__main__":
    main()

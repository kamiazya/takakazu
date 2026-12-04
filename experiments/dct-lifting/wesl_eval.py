#!/usr/bin/env python3
"""Read the emitted WESL functions as text and evaluate them on the vectors.

Usage: wesl_eval.py MODULE.wesl VECTORS.txt

The module must consist of comments and functions of the form that the generator prints:

    fn NAME(P0: u32, ..., P7: u32) -> array<u32, 8> {
        let V = EXPR;
        ...
        return array<u32, 8>(EXPR, ..., EXPR);
    }

where an EXPR is built from names, literals `Nu`, parentheses and the operators `+`, `^` and
`>>`, with every mixture of operators parenthesized (as WGSL requires). Each EXPR is evaluated
as written on u32 values: `+` modulo 2^32, `^`, and `>>` by an amount below 32. Anything else
in the module is an error, so that the script cannot skip text it does not understand.

Every line `f x0 .. x7 c0 .. c7` (signed) and `w w0 .. w7 c0 .. c7` (unsigned) of the vectors
must hold: lift53_fwd returns c on x, and lift53_inv returns x on c. Prints one line,
`wesl text: N blocks, M mismatches`; exit code 1 when M > 0, 2 on text it cannot read.

This is an independent reading of the printed text, not a WGSL implementation.
"""
import re
import sys

MASK = 0xFFFFFFFF


class U32:
    """A u32 value with the three operators of the emitted expressions."""

    def __init__(self, v):
        self.v = v & MASK

    def __add__(self, o):
        return U32(self.v + o.v)

    def __xor__(self, o):
        return U32(self.v ^ o.v)

    def __rshift__(self, o):
        if o.v >= 32:
            raise ValueError("shift amount of 32 or more")
        return U32(self.v >> o.v)


EXPR = re.compile(r"^(?:[A-Za-z_][A-Za-z0-9_]*|[0-9]+u|[()+^ ]|>>)+$")


def evaluate(text, env):
    if not EXPR.match(text):
        sys.exit(f"wesl_eval: cannot read the expression: {text}")
    # Python gives + a higher precedence than >> and ^; WGSL requires parentheses where these
    # operators meet, so a text that naga accepts has one reading.
    code = re.sub(r"\b([0-9]+)u\b", r"U32(\1)", text)
    return eval(code, {"__builtins__": {}, "U32": U32}, env)  # the text matched EXPR


def top_level_split(text):
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        depth += ch == "("
        depth -= ch == ")"
        if ch == "," and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    parts.append(text[start:].strip())
    return parts


def parse(module):
    fns, cur = {}, None
    for line in module.splitlines():
        s = line.strip()
        if not s or s.startswith("//"):
            continue
        m = re.match(r"^fn ([a-z0-9_]+)\((.*)\) -> array<u32, 8> \{$", s)
        if m and cur is None:
            params = [p.strip() for p in m.group(2).split(",")]
            if not all(re.match(r"^[a-z0-9_]+: u32$", p) for p in params):
                sys.exit(f"wesl_eval: cannot read the parameters: {s}")
            cur = {"params": [p.split(":")[0] for p in params], "lets": [], "ret": None}
            fns[m.group(1)] = cur
            continue
        m = re.match(r"^let ([a-z0-9_]+) = (.*);$", s)
        if m and cur is not None and cur["ret"] is None:
            cur["lets"].append((m.group(1), m.group(2)))
            continue
        m = re.match(r"^return array<u32, 8>\((.*)\);$", s)
        if m and cur is not None and cur["ret"] is None:
            cur["ret"] = top_level_split(m.group(1))
            continue
        if s == "}" and cur is not None and cur["ret"] is not None:
            cur = None
            continue
        sys.exit(f"wesl_eval: cannot read the line: {s}")
    if cur is not None:
        sys.exit("wesl_eval: a function is not closed")
    return fns


def call(fn, args):
    if len(args) != len(fn["params"]) or len(fn["ret"]) != 8:
        sys.exit("wesl_eval: wrong number of parameters or results")
    env = {n: U32(a) for n, a in zip(fn["params"], args)}
    for name, expr in fn["lets"]:
        env[name] = evaluate(expr, env)
    return [evaluate(e, env).v for e in fn["ret"]]


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: wesl_eval.py MODULE.wesl VECTORS.txt")
    fns = parse(open(sys.argv[1]).read())
    if sorted(fns) != ["lift53_fwd", "lift53_inv"]:
        sys.exit(f"wesl_eval: expected lift53_fwd and lift53_inv, found {sorted(fns)}")
    blocks = bad = 0
    for line in open(sys.argv[2]):
        t = line.split()
        if not t or t[0] not in ("f", "w"):
            continue
        blocks += 1
        x = [int(v) & MASK for v in t[1:9]]
        c = [int(v) & MASK for v in t[9:17]]
        if call(fns["lift53_fwd"], x) != c or call(fns["lift53_inv"], c) != x:
            bad += 1
    print(f"wesl text: {blocks} blocks, {bad} mismatches")
    if blocks == 0:
        sys.exit("wesl_eval: no block in the vectors")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

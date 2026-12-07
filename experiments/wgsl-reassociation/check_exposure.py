#!/usr/bin/env python3
"""Independent oracle for the exposure checker (PREREGISTRATION.md, section 6).

Usage: check_exposure.py EXPOSURE CONTROLS

EXPOSURE holds the lines of `lake exe generate exposure`, CONTROLS those of
`lake exe generate controls`. For each function the oracle reads only the printed WGSL text
(the field `wgsl`): it tokenizes the `let x: f32 = ...;` and `return ...;` lines, builds the
tree with WGSL's precedence (`*` and `/` above `+` and `-`, left associative; `<` and `<<`
below), flattens `+` and `*` through parentheses, and computes, from the definitions of the
pre-registration (not from the Lean code):

* the maximal chains (operator and number of terms) and `exposed` (a chain of 3 or more);
* the same with every `let` variable replaced by its initializer in parentheses
  (`exposed_inlined`, and the distinct chains). The replacement shares the initializer's tree,
  and the walk is memoized on the identity of a node, so it does not copy.

It compares them with the generator's fields (`exposed`, `exposed_inlined`, `chains` as a
multiset, `chains_inlined_distinct` as a set). Then the controls: the expected verdicts of
C1, C2, C4 and C6 (expressions) and C8 (a function) on their printed text, and a mutated
oracle that also treats `-` as a chain operator, which must disagree with the generator on C4.
Exit code 0 when everything agrees, 1 otherwise; the summary lines are what check.sh records.
"""
import json
import re
import sys

TOKEN = re.compile(r"\s*(?:(\d+\.\d*|\d+u|\d+)|([A-Za-z_][A-Za-z0-9_]*)|(<<|->|[-+*/<>(){}:;,=]))")


def tokenize(s):
    out, pos = [], 0
    s = s.rstrip()
    while pos < len(s):
        m = TOKEN.match(s, pos)
        if not m or m.end() == pos:
            raise ValueError(f"cannot tokenize at {s[pos:pos + 20]!r}")
        out.append(m.group(1) or m.group(2) or m.group(3))
        pos = m.end()
    return out


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        tok = self.peek()
        if want is not None and tok != want:
            raise ValueError(f"expected {want!r}, got {tok!r}")
        self.i += 1
        return tok

    def expr(self):
        left = self.additive()
        if self.peek() in ("<", "<<"):
            op = self.take()
            left = ("bin", op, left, self.additive())
        return left

    def additive(self):
        left = self.multiplicative()
        while self.peek() in ("+", "-"):
            op = self.take()
            left = ("bin", op, left, self.multiplicative())
        return left

    def multiplicative(self):
        left = self.primary()
        while self.peek() in ("*", "/"):
            op = self.take()
            left = ("bin", op, left, self.primary())
        return left

    def primary(self):
        tok = self.take()
        if tok == "(":
            inner = self.expr()
            self.take(")")
            return ("paren", inner)
        if tok == "bitcast":
            self.take("<"); self.take("f32"); self.take(">")
            tok = "bitcast<f32>"
        if self.peek() == "(" and not tok[0].isdigit():
            self.take("(")
            args = [self.expr()]
            while self.peek() == ",":
                self.take(",")
                args.append(self.expr())
            self.take(")")
            return ("call", tok, args)
        return ("leaf", tok)


def parse_expr(s):
    p = Parser(tokenize(s))
    e = p.expr()
    if p.peek() is not None:
        raise ValueError(f"trailing tokens in {s!r}")
    return e


def parse_function(text):
    """The `let` initializers (name, tree) and the result tree of a printed function."""
    lines = text.split("\n")
    if not lines[0].startswith("fn ") or lines[-1] != "}":
        raise ValueError("not a function")
    lets, result = [], None
    for line in lines[1:-1]:
        line = line.strip()
        m = re.fullmatch(r"let ([A-Za-z_][A-Za-z0-9_]*): f32 = (.*);", line)
        if m:
            lets.append((m.group(1), parse_expr(m.group(2))))
            continue
        m = re.fullmatch(r"return (.*);", line)
        if m and result is None:
            result = parse_expr(m.group(1))
            continue
        raise ValueError(f"unexpected line {line!r}")
    if result is None:
        raise ValueError("no return")
    return lets, result


class Chains:
    """Chains of a tree, memoized on node identity; `ops` are the chain operators."""

    def __init__(self, ops):
        self.ops, self.lens, self.sets = ops, {}, {}

    def length(self, node, op):
        key = (id(node), op)
        if key not in self.lens:
            if node[0] == "paren":
                n = self.length(node[1], op)
            elif node[0] == "bin" and node[1] == op:
                n = self.length(node[2], op) + self.length(node[3], op)
            else:
                n = 1
            self.lens[key] = n
        return self.lens[key]

    def listed(self, node, parent=None):
        """The maximal chains as a list (with repetitions), by a plain walk."""
        kind = node[0]
        if kind == "paren":
            return self.listed(node[1], parent)
        if kind == "bin":
            here = [(node[1], self.length(node, node[1]))] \
                if node[1] in self.ops and parent != node[1] else []
            return here + self.listed(node[2], node[1]) + self.listed(node[3], node[1])
        if kind == "call":
            return [c for a in node[2] for c in self.listed(a, None)]
        return []

    def distinct(self, node, parent=None):
        """The maximal chains as a set, memoized (for shared trees)."""
        key = (id(node), parent)
        if key not in self.sets:
            kind, out = node[0], set()
            if kind == "paren":
                out = set(self.distinct(node[1], parent))
            elif kind == "bin":
                if node[1] in self.ops and parent != node[1]:
                    out.add((node[1], self.length(node, node[1])))
                out |= self.distinct(node[2], node[1]) | self.distinct(node[3], node[1])
            elif kind == "call":
                for a in node[2]:
                    out |= self.distinct(a, None)
            self.sets[key] = frozenset(out)
        return self.sets[key]


def inline(node, env):
    """Replace each variable bound in env by its (shared) tree in parentheses."""
    kind = node[0]
    if kind == "leaf":
        return ("paren", env[node[1]]) if node[1] in env else node
    if kind == "paren":
        return ("paren", inline(node[1], env))
    if kind == "bin":
        return ("bin", node[1], inline(node[2], env), inline(node[3], env))
    return ("call", node[1], [inline(a, env) for a in node[2]])


def analyse(text, ops=("+", "*")):
    lets, result = parse_function(text)
    c = Chains(ops)
    direct = [ch for _, e in lets for ch in c.listed(e)] + c.listed(result)
    env, trees = {}, []
    for name, e in lets:
        t = inline(e, env)
        env = dict(env)
        env[name] = t
        trees.append(t)
    trees.append(inline(result, env))
    inlined = set().union(*(c.distinct(t) for t in trees))
    return {"exposed": any(n >= 3 for _, n in direct), "chains": sorted(direct),
            "exposed_inlined": any(n >= 3 for _, n in inlined), "inlined": inlined}


def text_chains(xs):
    return [(x[0], int(x[1:])) for x in xs]


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    funs = [json.loads(line) for line in open(argv[0], encoding="utf-8") if line.strip()]
    rows = []
    for f in funs:
        a, lean_inl = analyse(f["wgsl"]), text_chains(f["chains_inlined_distinct"])
        same = (a["exposed"] == f["exposed"] and a["exposed_inlined"] == f["exposed_inlined"]
                and a["chains"] == sorted(text_chains(f["chains"]))
                and a["inlined"] == set(lean_inl) and len(lean_inl) == len(set(lean_inl)))
        rows.append({"experiment": f["experiment"], "function": f["function"], "agree": same,
                     "generator": [f["exposed"], f["exposed_inlined"]],
                     "oracle": [a["exposed"], a["exposed_inlined"]]})
    agree = sum(r["agree"] for r in rows)
    ok = agree == len(funs)
    ne, ni = sum(f["exposed"] for f in funs), sum(f["exposed_inlined"] for f in funs)
    print(json.dumps({"verdicts": "[exposed, exposed with the lets inlined]", "functions": rows,
                      "exposed_counts": [ne, ni], "unexposed_counts": [len(funs) - ne,
                      len(funs) - ni]}, indent=1))
    print(f"functions {len(funs)} agree {agree} exposed {ne} exposed_inlined {ni}", file=sys.stderr)
    expected = {"C1": True, "C2": True, "C4a": False, "C4b": False, "C6": True}
    ctl = {c["control"]: c for c in
           (json.loads(line) for line in open(argv[1], encoding="utf-8") if line.strip())}
    hits = 0
    for name, want in expected.items():
        text = "fn c() -> f32 {\n    return " + ctl[name]["expr"] + ";\n}"
        hits += analyse(text)["exposed"] == want == ctl[name]["exposed"]
    a8 = analyse(ctl["C8"]["wgsl"])
    hits += (a8["exposed"], a8["exposed_inlined"]) == (False, True) == \
        (ctl["C8"]["exposed"], ctl["C8"]["exposed_inlined"])
    mutant = analyse("fn c() -> f32 {\n    return " + ctl["C4b"]["expr"] + ";\n}",
                     ops=("+", "*", "-"))["exposed"]
    disagrees = mutant != ctl["C4b"]["exposed"]
    print(f"controls {hits} of {len(expected) + 1} as expected; "
          f"mutant oracle disagrees on C4: {'yes' if disagrees else 'no'}", file=sys.stderr)
    ok = ok and hits == len(expected) + 1 and disagrees
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

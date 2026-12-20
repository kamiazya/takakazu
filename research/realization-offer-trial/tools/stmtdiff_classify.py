#!/usr/bin/env python3
"""Classify the differences between two outputs of tool E (P1, P32(b), P32(e)).

Usage:
  python3 -I tools/stmtdiff_classify.py p1 A B
  python3 -I tools/stmtdiff_classify.py p32b A B        (A: C6a; B: C6b-fix or C6c)
  python3 -I tools/stmtdiff_classify.py p32e A B        (A: C6b-fix; B: C6c)

A and B are outputs of oracle/stmtdiff/StmtDiff.lean: `<name>\t<type>` and
`<name>\tvalue\t<value>`. A constant differs when its type line or its value line is in one
output only; it is `added` (only in B), `removed` (only in A), `type` or `value` (in both). The
differing constants are attributed to an expected entry E when the name is E or starts with
`E.` (an auxiliary constant of E). Prints every differing constant with its kind and its
attribution, then PASS or FAIL by the rule of the prediction (PREREGISTRATION.md):

- p1: the differences are exactly the listed ones (expected/P1.txt): every differing constant is
  listed or generated for `Selection.Candidate`, and every listed non-generated entry differs.
- p32b: restricted to the constants present in A, the differences are exactly those of
  expected/P32b.txt; the constants only in B are reported as additions.
- p32e: restricted to the constants present in both, every difference is attributed to a
  declaration of the table of what the integration fix changes (expected/P32e.txt).
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
GEN_PREFIX = "Evidentc.Realization.Selection.Candidate."
GEN_LAST = {"mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "injEq", "inj",
            "sizeOf_spec", "_sizeOf_inst", "_sizeOf_1", "ctorIdx", "mk.injEq", "mk.inj",
            "mk.sizeOf_spec", "mk.noConfusion", "ext", "ext_iff", "mk._flat_ctor"}


def parse(path):
    types, values = {}, {}
    for line in Path(path).read_text().splitlines():
        parts = line.split("\t")
        if len(parts) >= 3 and parts[1] == "value":
            values[parts[0]] = "\t".join(parts[2:])
        elif len(parts) >= 2:
            types[parts[0]] = "\t".join(parts[1:])
    return types, values


def diffs(a, b):
    ta, va = a
    tb, vb = b
    out = {}
    for n in set(ta) | set(tb):
        if n not in tb:
            out[n] = "removed"
        elif n not in ta:
            out[n] = "added"
        elif ta[n] != tb[n]:
            out[n] = "type"
    for n in set(va) | set(vb):
        if n in va and n in vb and va[n] != vb[n]:
            out[n] = out.get(n, "") + ("+" if n in out else "") + "value"
    return out


def generated(n):
    if "reprCandidate" in n or "instReprCandidate" in n:
        return True
    if n.startswith(GEN_PREFIX):
        rest = n[len(GEN_PREFIX):]
        return rest in GEN_LAST or rest.split(".")[-1] in GEN_LAST
    return False


def expected(name):
    entries = []
    for line in (HERE / "expected" / name).read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            entries.append(line)
    return entries


def attribute(n, entries):
    for e in entries:
        full = e if e.startswith("Evidentc.") else "Evidentc.Realization." + e
        if n == full or n.startswith(full + ".") or n == e or n.endswith("." + e) \
                or (".".join(n.split(".")[:-1]).endswith("." + e) and n.split(".")[-1].startswith(("match_", "_proof", "eq_"))):
            return e
    return None


def main(argv):
    if len(argv) != 3 or argv[0] not in ("p1", "p32b", "p32e"):
        print(__doc__, file=sys.stderr)
        return 2
    mode, a, b = argv[0], parse(argv[1]), parse(argv[2])
    d = diffs(a, b)
    ok = True
    if mode == "p1":
        entries = expected("P1.txt")
        hit = set()
        for n in sorted(d):
            e = attribute(n, entries)
            if e is not None:
                hit.add(e)
                print(f"P1 listed: {n} ({d[n]}) -> {e}")
            elif generated(n):
                print(f"P1 generated for Selection.Candidate: {n} ({d[n]})")
            else:
                print(f"P1 NOT LISTED: {n} ({d[n]})")
                ok = False
        for e in entries:
            if e not in hit:
                print(f"P1 LISTED BUT NOT DIFFERING: {e}")
                ok = False
        # The entry `Selection.Candidate`: the structure, read with its generated declarations.
        struct = any(generated(n) for n in d)
        print(f"P1 Selection.Candidate (the structure): {'differs' if struct else 'NOT DIFFERING'}"
              " through its generated declarations")
        ok &= struct
    elif mode == "p32b":
        entries = expected("P32b.txt")
        present = set(a[0]) | set(a[1])
        hit = set()
        for n in sorted(d):
            if n not in present:
                print(f"P32(b) addition (left out of the comparison): {n} ({d[n]})")
                continue
            e = attribute(n, entries)
            if e is None:
                print(f"P32(b) NOT EXPECTED: {n} ({d[n]})")
                ok = False
            else:
                hit.add(e)
                print(f"P32(b) expected: {n} ({d[n]}) -> {e}")
        for e in entries:
            if e not in hit:
                print(f"P32(b) EXPECTED BUT NOT DIFFERING: {e}")
                ok = False
    else:
        entries = expected("P32e.txt")
        both = (set(a[0]) | set(a[1])) & (set(b[0]) | set(b[1]))
        for n in sorted(d):
            if n not in both:
                print(f"P32(e) only at one of the two: {n} ({d[n]})")
                continue
            e = attribute(n, entries)
            print(f"P32(e) {'in the table' if e else 'NOT IN THE TABLE'}: {n} ({d[n]})"
                  + (f" -> {e}" if e else ""))
            ok &= e is not None
    print(f"{mode}: {len(d)} differing constants; {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

#!/usr/bin/env python3
"""Classify the differences between two outputs of tool E (PREREGISTRATION.md, trial 5).

Usage:
  python3 -I tools/classify.py selftest           the classifier's self-test, cases (i) to (v)
  python3 -I tools/classify.py p1 A B             P1: A at main, B at E (Select, SelectControls)
  python3 -I tools/classify.py p1b A B            P1b(b): A at C1, B at E
  python3 -I tools/classify.py aux A B            U1(b), U2(b): only auxiliary constants differ
  python3 -I tools/classify.py u3 A B             U3(b): the two sets of lines are equal apart
                                                  from auxiliary constants
  python3 -I tools/classify.py only A B           the constants of B not in A (U3(b): what
                                                  `Metrics` declares), and which are auxiliary
  python3 -I tools/classify.py list A B           U4: every differing constant (descriptive)

A and B are outputs of tool E: `<name>\\t<type>` and `<name>\\tvalue\\t<value>`. A constant
differs when its type line or its value line is in one output only: `added` (only in B),
`removed` (only in A), `type`, `value` or `type+value` (in both).

The rules of P1 (PREREGISTRATION.md, "The classifier of P1, fixed now"), applied to each
differing constant:

1. Strip a prefix `_private.<module>.0.` from the name for matching.
2. **listed** if the name is `Evidentc.Realization.<entry>` for an entry of expected/P1.txt, or
   begins with that followed by a dot.
3. Otherwise **generated for `Selection.Candidate`** if it matches a pattern of
   expected/P1-generated.txt, with `S` = `Evidentc.Realization.Selection.Candidate`, `<n>` a
   decimal natural number, `<field>` one of name, subject, values, claims, own, and `<ns>` a
   prefix of `Evidentc.Realization.Selection` of at least `Evidentc.Realization`. The patterns
   that start with `<constant>` are the equation lemmas of rule 4 (the file says they are
   attributed to the constant they are about), not patterns of rule 3.
4. Otherwise an **equation lemma** if its last component is `eq_<n>`, `eq_def` or `eq_unfold`
   and its stem is listed or generated; it is attributed to that stem.
5. Anything else is **not listed**.

P1 holds when no constant is "not listed", every entry of P1.txt differs (its own constant or
one attributed to it by rule 2 or 4), and at least one generated constant differs.

P1b(b) holds when every differing constant is `Evidentc.Realization.Candidate.profile_eq`,
added, or an equation lemma of `Evidentc.Realization.Selection.Candidate.profile` (rule 4), and
`Candidate.profile_eq` is added. No exception for auxiliary constants in P1 or P1b.

Auxiliary (U1 to U3 only): the last component of the name, after rule 1, begins with `proof_`,
`match_`, `_proof_`, `_sparseCasesOn_` or `_auxLemma`, or is `eq_<n>`, `eq_def` or `eq_unfold`.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
PREFIX = "Evidentc.Realization."
S = "Evidentc.Realization.Selection.Candidate"
FIELDS = ["name", "subject", "values", "claims", "own"]
PRIVATE = re.compile(r"^_private\.[^ ]+?\.0\.")
EQ = re.compile(r"^(eq_[0-9]+|eq_def|eq_unfold)$")
AUX = re.compile(r"^(proof_|match_|_proof_|_sparseCasesOn_|_auxLemma)")


def parse_text(text):
    types, values = {}, {}
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) >= 3 and parts[1] == "value":
            values[parts[0]] = "\t".join(parts[2:])
        elif len(parts) >= 2:
            types[parts[0]] = "\t".join(parts[1:])
    return types, values


def parse(path):
    return parse_text(Path(path).read_text())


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
        if va.get(n) != vb.get(n):
            out[n] = (out[n] + "+value") if n in out else "value"
    return out


def strip_private(n):
    return PRIVATE.sub("", n, count=1)


def entries(name="P1.txt"):
    out = []
    for line in (HERE / "expected" / name).read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            out.append(line)
    return out


def generated_patterns():
    pats = []
    for line in (HERE / "expected" / "P1-generated.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        pat = line.split("\t", 1)[0].strip()
        if pat.startswith("<constant>"):
            continue  # rule 4
        rx = re.escape(pat)
        rx = rx.replace(re.escape("<n>"), "[0-9]+")
        rx = rx.replace(re.escape("<field>"), "(?:" + "|".join(FIELDS) + ")")
        rx = rx.replace(re.escape("<ns>"), r"Evidentc\.Realization(?:\.Selection)?")
        if pat.startswith("S."):
            rx = re.escape(S) + rx[1:]
        pats.append((pat, re.compile("^" + rx + "$")))
    return pats


GEN = None


def listed(n, ents):
    for e in ents:
        full = PREFIX + e
        if n == full or n.startswith(full + "."):
            return e
    return None


def generated(n):
    global GEN
    if GEN is None:
        GEN = generated_patterns()
    for pat, rx in GEN:
        if rx.match(n):
            return pat
    return None


def classify(name, ents):
    """(kind, attribution): kind is listed, generated, eqlemma, or not listed."""
    n = strip_private(name)
    e = listed(n, ents)
    if e is not None:
        return "listed", e
    g = generated(n)
    if g is not None:
        return "generated", g
    if "." in n:
        stem, last = n.rsplit(".", 1)
        if EQ.match(last):
            e = listed(stem, ents)
            if e is not None:
                return "eqlemma", e
            g = generated(stem)
            if g is not None:
                return "eqlemma-generated", g
    return "not listed", None


def auxiliary(name):
    last = strip_private(name).rsplit(".", 1)[-1]
    return bool(AUX.match(last) or EQ.match(last))


def p1(a, b, out=print):
    ents = entries()
    d = diffs(a, b)
    ok, hit, gen = True, set(), False
    for n in sorted(d):
        kind, att = classify(n, ents)
        if kind in ("listed", "eqlemma"):
            hit.add(att)
            out(f"P1 {kind}: {n} ({d[n]}) -> {att}")
        elif kind in ("generated", "eqlemma-generated"):
            gen = True
            out(f"P1 {kind} for Selection.Candidate: {n} ({d[n]}) -> {att}")
        else:
            ok = False
            out(f"P1 NOT LISTED: {n} ({d[n]})")
    for e in ents:
        if e not in hit:
            ok = False
            out(f"P1 LISTED BUT NOT DIFFERING: {e}")
    out(f"P1 Selection.Candidate (the structure): "
        f"{'differs through a generated constant' if gen else 'NO GENERATED CONSTANT DIFFERS'}")
    ok &= gen
    out(f"p1: {len(d)} differing constants; {'PASS' if ok else 'FAIL'}")
    return ok, d


def p1b(a, b, out=print):
    d = diffs(a, b)
    ok, added = True, False
    for n in sorted(d):
        m = strip_private(n)
        if m == "Evidentc.Realization.Candidate.profile_eq" and d[n] == "added":
            added = True
            out(f"P1b(b) expected: {n} ({d[n]})")
            continue
        if "." in m:
            stem, last = m.rsplit(".", 1)
            if EQ.match(last) and stem == S + ".profile":
                out(f"P1b(b) equation lemma of Selection.Candidate.profile: {n} ({d[n]})")
                continue
        ok = False
        out(f"P1b(b) NOT EXPECTED: {n} ({d[n]})")
    if not added:
        ok = False
        out("P1b(b) Candidate.profile_eq IS NOT ADDED")
    out(f"p1b: {len(d)} differing constants; {'PASS' if ok else 'FAIL'}")
    return ok


def aux(a, b, out=print, label="aux"):
    d = diffs(a, b)
    ok = True
    for n in sorted(d):
        if auxiliary(n):
            out(f"{label} auxiliary: {n} ({d[n]})")
        else:
            ok = False
            out(f"{label} NOT AUXILIARY: {n} ({d[n]})")
    prof = S + ".profile"
    va, vb = a[1].get(prof), b[1].get(prof)
    if va is None or va != vb:
        ok = False
        out(f"{label} the value line of Selection.Candidate.profile differs or is absent")
    else:
        out(f"{label} the value line of Selection.Candidate.profile is the same: {va}")
    out(f"{label}: {len(d)} differing constants, "
        f"{sum(1 for n in d if not auxiliary(n))} not auxiliary; {'PASS' if ok else 'FAIL'}")
    return ok


def only(a, b, out=print):
    names = sorted((set(b[0]) | set(b[1])) - (set(a[0]) | set(a[1])))
    plain = [n for n in names if not auxiliary(n)]
    for n in names:
        out(f"only in B: {n}{' (auxiliary)' if auxiliary(n) else ''}\t{b[0].get(n, '')}")
    out(f"only in B: {len(names)} constants, {len(plain)} not auxiliary: {' '.join(plain)}")
    return plain


def selftest():
    a_text = "\n".join([
        f"{S}.name\tString",
        "Evidentc.Realization.selectWith_profile\tX",
        f"{S}.profile\tvalue\tv",
    ]) + "\n"
    a = parse_text(a_text)
    ents = entries()
    results = []
    # (i) two equal inputs give no difference.
    results.append(("(i) equal inputs: no difference", diffs(a, parse_text(a_text)) == {}))
    # (ii) a changed type line of a listed constant is "listed".
    b = parse_text(a_text + "Evidentc.Realization.Candidate.facts_claims_perm\tT\n")
    a2 = parse_text(a_text + "Evidentc.Realization.Candidate.facts_claims_perm\tT'\n")
    d = diffs(a2, b)
    results.append(("(ii) a changed type line of a listed constant is listed",
                    d == {"Evidentc.Realization.Candidate.facts_claims_perm": "type"}
                    and classify("Evidentc.Realization.Candidate.facts_claims_perm", ents)[0] == "listed"))
    # (iii) a changed line of ...Selection.Candidate.mk._flat_ctor is "generated".
    a3 = parse_text(a_text + f"{S}.mk._flat_ctor\tA\n")
    b3 = parse_text(a_text + f"{S}.mk._flat_ctor\tB\n")
    d = diffs(a3, b3)
    results.append(("(iii) a changed line of Selection.Candidate.mk._flat_ctor is generated",
                    d == {f"{S}.mk._flat_ctor": "type"}
                    and classify(f"{S}.mk._flat_ctor", ents)[0] == "generated"))
    # (iv) a changed line of ...Selection.Candidate.name is "not listed".
    b4 = parse_text(a_text.replace(f"{S}.name\tString", f"{S}.name\tNat"))
    d = diffs(a, b4)
    results.append(("(iv) a changed line of Selection.Candidate.name is not listed",
                    d == {f"{S}.name": "type"} and classify(f"{S}.name", ents)[0] == "not listed"))
    # (v) an added ...Selection.Candidate.profile.eq_1 is attributed to Selection.Candidate.profile.
    b5 = parse_text(a_text + f"{S}.profile.eq_1\tE\n")
    d = diffs(a, b5)
    k = classify(f"{S}.profile.eq_1", ents)
    results.append(("(v) an added Selection.Candidate.profile.eq_1 is attributed to Selection.Candidate.profile",
                    d == {f"{S}.profile.eq_1": "added"} and k[1] == "Selection.Candidate.profile"))
    ok = True
    for label, r in results:
        print(f"{'ok  ' if r else 'FAIL'} {label}")
        ok &= r
    print(f"classifier self-test: {'PASS' if ok else 'FAIL'}")
    return ok


def main(argv):
    if argv == ["selftest"]:
        return 0 if selftest() else 1
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    mode, a, b = argv[0], parse(argv[1]), parse(argv[2])
    if mode == "p1":
        return 0 if p1(a, b)[0] else 1
    if mode == "p1b":
        return 0 if p1b(a, b) else 1
    if mode == "aux":
        return 0 if aux(a, b) else 1
    if mode == "u3":
        d = diffs(a, b)
        bad = [n for n in sorted(d) if not auxiliary(n)]
        for n in sorted(d):
            print(f"u3 {'auxiliary' if auxiliary(n) else 'NOT AUXILIARY'}: {n} ({d[n]})")
        print(f"u3: {len(d)} differing constants, {len(bad)} not auxiliary; {'PASS' if not bad else 'FAIL'}")
        return 1 if bad else 0
    if mode == "only":
        only(a, b)
        return 0
    if mode == "list":
        d = diffs(a, b)
        for n in sorted(d):
            ta, tb = a[0].get(n), b[0].get(n)
            print(f"differs: {n} ({d[n]})")
            if ta is not None:
                print(f"    A: {ta}")
            if tb is not None:
                print(f"    B: {tb}")
        print(f"list: {len(d)} differing constants")
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

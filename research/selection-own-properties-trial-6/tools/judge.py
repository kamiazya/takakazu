#!/usr/bin/env python3
"""Trial 6's judgements (PREREGISTRATION.md, "The counting rule", "Verdict").

Usage:
  python3 -I tools/judge.py registered LABEL AXIOMS ERRSET NAME...
      each trial theorem OfferTrial.NAME elaborates, on propext, Classical.choice, Quot.sound
      at most (AXIOMS: the trial's `#print axioms` report; ERRSET: ES on the trial's build)
  python3 -I tools/judge.py p1b A B
      P1b′: tool E at E (A) and at E′ (B) differ exactly by the five theorems, added
  python3 -I tools/judge.py preds TRIAL_BUILD_LOG PACKAGE_DIR
      the predictions with a failing guard or theorem in a build of the trial package (trial
      5's rule, for a mutant library that builds)
  python3 -I tools/judge.py pairs OUT
      every pair (critical and held out) by conditions 1 to 5, the trial 5 path of L6/P3
      (recorded, never alone), the expected classes (descriptive) and the table
      "Correspondence"; OUT is check.sh's `out/`
  python3 -I tools/judge.py b2 TRIAL_BUILD_LOG PACKAGE_DIR
      B2: `pass` when no B2 guard fails, each module holding them (T5S, T6) is shown built or
      has an error located by the same pattern as the guards, and the B2 guards number 15 and 2;
      `fail` when a B2 guard fails; `incomplete` otherwise

`pairs` reads: OUT/status/<name> (`pass`, `fail` or `incomplete`; written by check.sh: toole,
classifier, es, ep_remote, t6spec_blob, b2), OUT/identity.txt (tools/identity.py), OUT/Ep/meta.txt
(mains/T6Meta.lean), OUT/Ep/trial-axioms.txt and OUT/Ep/trial-errset.txt, and for each mutation k
OUT/<k>/applied, OUT/<k>/built (`yes`/`no`), OUT/<k>/errset.txt (ES --quote on the library's
build) and OUT/<k>/failed-preds.txt (when it built).

Outcome of a pair, in this order:
1. INCOMPLETE when the mutation was not run, when ES attributes an error to the mutated
   definition itself, when E′ is not shown on the remote branch, or when the specification's blob
   differs; condition 2 is not judged then, and in the last two cases conditions 3 and 5 neither.
2. NOT CAUGHT when the library builds and no guard or theorem of the prediction fails against it
   (condition 1), when the negative control of selectivity fails, when no negation theorem is
   registered for the pair, when a negation theorem or a selectivity theorem (or its "value
   differs" theorem) does not elaborate on the three axioms, or, with ES fit, when a theorem the
   row names is not in the error set (conditions 2, 3 and 5: "not caught, stricter than
   Incomplete"). These apply whether the library builds or not.
3. INCOMPLETE when condition 4 fails (IS of a theorem named, the wrapper's identity check), an
   instrument self-test fails (tool E, the classifier, ES, IS), or B2 does not pass (every
   negation theorem is then Incomplete, so condition 3 is not judged).
4. Otherwise CAUGHT.
"""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
R = "Evidentc.Realization."
T = {
    "T3x": R + "Candidate.excluded_of_own_unsatisfied",
    "T3m": R + "Candidate.assurance_met_of_satisfied",
    "T4a": R + "Candidate.unmet_own_first",
    "T4b": R + "Candidate.unmet_profile_last",
    "T8": R + "Candidate.own_met_of_exclusions_nil",
}
PROFILE = R + "Selection.Candidate.profile"
SEL = {
    "T3x": ["Sel_T3x", "Sel_T3x_differs"],
    "T3m": ["Sel_T3m_M6", "Sel_T3m_M6_differs", "Sel_T3m_M7", "Sel_T3m_M7_differs"],
    "T4a": ["Sel_T4a", "Sel_T4a_differs"],
    "T4b": ["Sel_T4b", "Sel_T4b_differs"],
    "T8": ["Sel_T8", "Sel_T8_differs"],
}
NEGCTL = ["StmtEq_product", "NStmtEq_X1", "NStmtEq_M6", "NStmtEq_M7"]
WRAPPER = {"L6": "M6", "L7": "M7", "L8": "M8", "K1": "K1", "K2": "K2", "K3": "K3"}
# (mutation, prediction, theorems named, negation theorems, critical)
PAIRS = [
    ("L6", "P3", ["T3x"], ["N6_P3x"], True),
    ("L6", "P4", ["T4a"], ["N6_P4"], True),
    ("L6", "P8", ["T8"], ["N6_P8"], True),
    ("L7", "P4", ["T4a", "T4b"], ["N7_P4a", "N7_P4b"], True),
    ("L8", "P3(c)", ["T3x", "T3m"], ["N8_P3c_about", "N8_P3c_bare"], True),
    ("L8", "P8", ["T8"], ["N8_P8"], True),
    ("K1", "P4", ["T4a"], ["NK1_T4a"], False),
    ("K2", "P3(c)", ["T3x"], ["NK2_T3x"], False),
    ("K2", "P8", ["T8"], ["NK2_T8"], False),
    ("K2", "P4", ["T4a"], ["NK2_T4a"], False),
    ("K3", "P3", ["T3x"], [], False),
    ("K3", "P4", ["T4a", "T4b"], [], False),
    ("K3", "P8", ["T8"], [], False),
]
# The expected class of each new theorem under each mutation (descriptive), with the negation
# theorem that shows an F.
EXPECTED = {
    "L6": {"T3x": ("F", "N6_P3x"), "T3m": ("B", None), "T4a": ("F", "N6_P4"), "T4b": ("B", None),
           "T8": ("F", "N6_P8")},
    "L7": {"T3x": ("B", None), "T3m": ("B", None), "T4a": ("F", "N7_P4a"), "T4b": ("F", "N7_P4b"),
           "T8": ("B", None)},
    "L8": {"T3x": ("F", "N8_P3c_about"), "T3m": ("F", "N8_P3c_bare"), "T4a": ("F", "N8_T4a"),
           "T4b": ("B", None), "T8": ("F", "N8_P8")},
    "K1": {"T3x": ("B or —", None), "T3m": ("B or —", None), "T4a": ("F", "NK1_T4a"),
           "T4b": ("B or —", None), "T8": ("B or —", None)},
    "K2": {"T3x": ("F", "NK2_T3x"), "T3m": ("B or —", None), "T4a": ("F", "NK2_T4a"),
           "T4b": ("B or —", None), "T8": ("F", "NK2_T8")},
    "K3": {j: ("B or — (hand-computed, unverified)", None) for j in T},
}
NCOR = [("NCOR_L6", True), ("NCOR_L7", True), ("NCOR_L8", True), ("NCOR_K1", False),
        ("NCOR_K2", False), ("NCOR_K3", False)]


def axioms_of(report):
    p = Path(report)
    if not p.exists():
        return {}
    joined = re.sub(r"\n(?!')", " ", p.read_text().strip())
    out = {}
    for chunk in joined.split("\n"):
        m = re.match(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                     chunk.strip())
        if m:
            out[m.group(1)] = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    return out


def errset_names(path):
    p = Path(path)
    if not p.exists():
        return None
    names = []
    for line in p.read_text().splitlines():
        m = re.match(r"error set: (\S+) \(", line)
        if m:
            names.append(m.group(1))
    return names


class Theorems:
    def __init__(self, axioms, errset):
        self.ax = axioms_of(axioms)
        self.err = set(errset_names(errset) or [])

    def ok(self, n):
        full = "OfferTrial." + n
        a = self.ax.get(full)
        return a is not None and a <= ALLOWED and full not in self.err


def registered(label, axioms, errset, names):
    th = Theorems(axioms, errset)
    ok = True
    for n in names:
        if th.ok(n):
            print(f"PASS {label}: {n} elaborates, on the three axioms at most")
        else:
            ok = False
            print(f"FAIL {label}: {n} does not elaborate on the three axioms")
    return ok


def parse_tool_e(path):
    types, values = {}, {}
    for line in Path(path).read_text().splitlines():
        parts = line.split("\t")
        if len(parts) >= 3 and parts[1] == "value":
            values[parts[0]] = "\t".join(parts[2:])
        elif len(parts) >= 2:
            types[parts[0]] = "\t".join(parts[1:])
    return types, values


def p1b(a, b):
    (ta, va), (tb, vb) = parse_tool_e(a), parse_tool_e(b)
    d = {}
    for n in set(ta) | set(tb):
        if n not in tb:
            d[n] = "removed"
        elif n not in ta:
            d[n] = "added"
        elif ta[n] != tb[n]:
            d[n] = "type"
    for n in set(va) | set(vb):
        if va.get(n) != vb.get(n):
            d[n] = (d[n] + "+value") if n in d else "value"
    want = {v: "added" for v in T.values()}
    for n in sorted(d):
        print(f"P1b′ {'expected' if want.get(n) == d[n] else 'NOT EXPECTED'}: {n} ({d[n]})")
    for n in sorted(set(want) - set(d)):
        print(f"P1b′ NOT ADDED: {n}")
    ok = d == want
    print(f"p1b′: {len(d)} differing constants; {'PASS' if ok else 'FAIL'}")
    return ok


def preds(log, root):
    out = set()
    for line in Path(log).read_text(errors="replace").splitlines():
        m = re.search(r"error: (?:\./)*(OfferTrial/[^\s:]+\.lean):(\d+):", line)
        if not m:
            continue
        lines = (Path(root) / m.group(1)).read_text().splitlines()
        for i in range(int(m.group(2)) - 1, -1, -1):
            g = re.match(r"-- guard (\S+)", lines[i])
            t = re.match(r"theorem (P\d+)", lines[i])
            if g:
                out.add(g.group(1).split(".")[0])
                break
            if t:
                out.add(t.group(1))
                break
            if lines[i].startswith(("theorem ", "def ")):
                out.add("other")
                break
    for p in sorted(out):
        print(p)


# The B2 guards: 15 in trial 5's T5S.lean (every case of P3, P4 and P8) and 2 in T6.lean (K1 and
# "T4a under L8").
B2_EXPECTED = {"T5S": 15, "T6": 2}
ERRLOC = r"error: (?:\./)*(OfferTrial/[^\s:]+\.lean):(\d+):"


def b2(log, root):
    text = Path(log).read_text(errors="replace")
    failed, located = set(), set()
    for line in text.splitlines():
        m = re.search(ERRLOC, line)
        if not m:
            continue
        located.add(Path(m.group(1)).stem)
        lines = (Path(root) / m.group(1)).read_text().splitlines()
        for i in range(int(m.group(2)) - 1, -1, -1):
            g = re.match(r"-- guard (\S+)", lines[i])
            if g or lines[i].startswith(("theorem ", "def ", "/-")):
                if g and g.group(1).startswith("B2."):
                    failed.add(g.group(1))
                break
    seen = all(re.search(rf"Built OfferTrial\.{m}\b", text) or m in located for m in B2_EXPECTED)
    counts = {}
    for m in B2_EXPECTED:
        f = Path(root) / "OfferTrial" / f"{m}.lean"
        src = f.read_text().splitlines() if f.exists() else []
        counts[m] = sum(1 for l in src if re.match(r"-- guard B2\.", l))
        print(f"B2 guards in {m}.lean: {counts[m]} (expected {B2_EXPECTED[m]})")
    for g in sorted(failed):
        print(f"B2 guard fails: {g}")
    if not seen:
        print("B2: a module holding B2 guards was neither built nor reported with a located error")
    if failed:
        result = "fail"
    elif seen and counts == B2_EXPECTED:
        result = "pass"
    else:
        result = "incomplete"
    print(result)
    return result


def status(out, name):
    p = out / "status" / name
    return p.read_text().strip() if p.exists() else "missing"


def pairs(out):
    out = Path(out)
    th = Theorems(out / "Ep" / "trial-axioms.txt", out / "Ep" / "trial-errset.txt")
    meta = (out / "Ep" / "meta.txt").read_text() if (out / "Ep" / "meta.txt").exists() else ""
    ident = (out / "identity.txt").read_text() if (out / "identity.txt").exists() else ""
    instruments = {k: status(out, k) for k in ("toole", "classifier", "es")}
    instruments["is"] = "pass" if re.search(r"^PASS IS negative controls", meta, re.M) else "fail"
    es_fit = instruments["es"] == "pass"
    global_inc = [f"instrument {k}: {v}" for k, v in instruments.items() if v != "pass"]
    # Rows resting on E′ or on the specification are Incomplete; conditions 2, 3 and 5 are not
    # judged then.
    base_block = []
    for k, why in (("ep_remote", "E′ on the remote branch"), ("t6spec_blob", "the specification's blob")):
        if status(out, k) != "pass":
            base_block.append(f"{why}: {status(out, k)}")
    b2 = status(out, "b2")
    negctl = [n for n in NEGCTL if not th.ok(n)]
    print("== the negative control of selectivity: "
          + ("passes" if not negctl else f"FAILS ({', '.join(negctl)} do not elaborate)"))
    print(f"== B2: {b2}" + ("" if b2 == "pass" else " (every negation theorem is Incomplete)"))
    counts = {"CAUGHT": 0, "NOT CAUGHT": 0, "INCOMPLETE": 0}
    for k, pred, names, negs, critical in PAIRS:
        kd = out / k
        applied = (kd / "applied").exists()
        built = (kd / "built").read_text().strip() if (kd / "built").exists() else "missing"
        errs = errset_names(kd / "errset.txt") if applied else None
        notc, inc = [], list(global_inc)
        # Blocking: the outcome is Incomplete, and condition 2 is not judged.
        block = list(base_block)
        if not applied or built == "missing" or errs is None:
            block.append(f"{k} was not run")
            errs = errs or []
        if PROFILE in errs:
            block.append(f"ES attributes an error to {PROFILE} itself (the mutated definition)")
        if not re.search(rf"^PASS identity check of profile{WRAPPER[k]}:", ident, re.M):
            inc.append(f"the identity check of profile{WRAPPER[k]} (condition 4)")
        for j in names:
            if not re.search(rf"^PASS IS {j}:", meta, re.M):
                inc.append(f"IS of {j} (condition 4)")
        # Condition 1.
        if built == "yes":
            failed = (kd / "failed-preds.txt").read_text().split() if (kd / "failed-preds.txt").exists() else []
            base = pred.split("(")[0]
            if base not in failed:
                notc.append(f"the library builds and no guard or theorem of {pred} fails against it (condition 1)")
        # Conditions 3 and 5 and the overriding rule, whether the library builds or not; not
        # judged when E′ or the specification is not shown.
        if not base_block:
            if negctl:
                notc.append("the negative control of selectivity fails (condition 5)")
            if not negs:
                notc.append("no negation theorem is registered for the pair (condition 3; the "
                            "overriding rule: a theorem not shown false does not catch)")
            if b2 != "pass":
                if negs:
                    inc.append(f"B2 {b2}: the negation theorems {', '.join(negs)} are Incomplete (condition 3)")
            else:
                for n in negs:
                    if not th.ok(n):
                        notc.append(f"{n} does not elaborate on the three axioms (condition 3)")
            for j in names:
                for s_ in SEL[j]:
                    if not th.ok(s_):
                        notc.append(f"{s_} does not elaborate on the three axioms (condition 5)")
        # Condition 2.
        if es_fit and not block:
            for j in names:
                if T[j] not in errs:
                    notc.append(f"{T[j]} is not in {k}'s error set (condition 2)")
        if block:
            outcome = "INCOMPLETE"
            inc = block + inc
        elif notc:
            outcome = "NOT CAUGHT"
        elif inc:
            outcome = "INCOMPLETE"
        else:
            outcome = "CAUGHT"
        counts[outcome] += 1
        tag = "critical" if critical else "held out, descriptive"
        line = f"({k}, {pred}) [{tag}]: {outcome}"
        if critical:
            prefix = {"CAUGHT": "PASS", "NOT CAUGHT": "FAIL", "INCOMPLETE": "INCOMPLETE"}[outcome]
        else:
            prefix = "HELD-OUT"
        print(f"{prefix} pair {line}")
        for r in notc:
            print(f"    {'not caught' if not block else 'noted, not judged before the Incomplete'}: {r}")
        for r in inc:
            print(f"    incomplete: {r}")
        print(f"    theorems named: {', '.join(T[j] for j in names)}; in the error set: "
              f"{', '.join(j for j in names if T[j] in errs) or 'none'}; negation theorems: "
              f"{', '.join(f'{n} ' + ('ok' if th.ok(n) else 'NO') for n in negs) or 'none'}")
    print(f"pairs: {counts}")
    # The trial 5 path of L6/P3, recorded in addition, never alone.
    e6 = errset_names(out / "L6" / "errset.txt") or []
    old = R + "Candidate.excluded_of_no_own_claim_about"
    print(f"RECORD (L6, P3), trial 5's path (never alone): {old} in L6's error set: "
          f"{'yes' if old in e6 else 'no'}; N6_P3 elaborates on the three axioms: "
          f"{'yes' if th.ok('N6_P3') else 'no'}")
    print("== expected class of each new theorem under each mutation (descriptive)")
    for k, row in EXPECTED.items():
        errs = errset_names(out / k / "errset.txt") or []
        cells = []
        for j, (cls, neg) in row.items():
            shown = f"; {neg} {'elaborates' if th.ok(neg) else 'DOES NOT ELABORATE'}" if neg else ""
            cells.append(f"{j}: expected {cls}, {'in' if T[j] in errs else 'not in'} the error set{shown}")
        print(f"class {k}: " + " | ".join(cells))
        for n in ("Candidate.profile_eq", "Candidate.excluded_of_no_claim_about",
                  "Candidate.excluded_of_no_own_claim_about", "selectWith_chosen_supported",
                  "Candidate.facts_claims_perm"):
            print(f"class {k}: older theorem {n}: {'in' if R + n in errs else 'not in'} the error set")
        print(f"class {k}: the whole error set: {', '.join(errs) or 'none'}")
    print("== Correspondence (class C; counted apart; makes no pair caught)")
    print(f"Correspondence COR at E′: {'holds' if th.ok('COR') else 'DOES NOT HOLD'}")
    n_ok = 0
    for n, crit in NCOR:
        ok = th.ok(n)
        n_ok += ok
        print(f"Correspondence {n} ({'part (b)' if crit else 'descriptive'}): "
              f"{'elaborates' if ok else 'DOES NOT ELABORATE'}")
    print(f"Correspondence: {n_ok} of {len(NCOR)} NCOR theorems elaborate")
    return 0


def main(argv):
    if len(argv) >= 4 and argv[0] == "registered":
        return 0 if registered(argv[1], argv[2], argv[3], argv[4:]) else 1
    if len(argv) == 3 and argv[0] == "p1b":
        return 0 if p1b(argv[1], argv[2]) else 1
    if len(argv) == 3 and argv[0] == "preds":
        preds(argv[1], argv[2])
        return 0
    if len(argv) == 3 and argv[0] == "b2":
        b2(argv[1], argv[2])
        return 0
    if len(argv) == 2 and argv[0] == "pairs":
        return pairs(argv[1])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

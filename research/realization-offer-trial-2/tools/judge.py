#!/usr/bin/env python3
"""Judge the W controls and the library mutations L6, L7, L8 by the registered rules
(PREREGISTRATION.md, "Library mutations at E", "Scratch controls", Amendments 1 and 2), and
print rule F's classification (post hoc, never counted).

Usage:
  python3 -I tools/judge.py w W_OUTPUT
  python3 -I tools/judge.py l L<k> BUILT ERRSET_FILE N6_STATUS [TRIAL_ERRSET_FILE]
  python3 -I tools/judge.py rule-f ERRSET_L6 ERRSET_L7 ERRSET_L8 AXIOMS_REPORT
  python3 -I tools/judge.py preds TRIAL_BUILD_LOG PACKAGE_DIR

W_OUTPUT: the output of `mains/T5W.lean`, lines `<profile> <value> holds|FAILS`.
BUILT: `yes` when the mutated library built, `no` otherwise. ERRSET_FILE: the output of trial 4's
`tools/errset.py` on the mutant's library build. N6_STATUS: `ok` when N6-P3 elaborated at E with
axioms among propext, Classical.choice, Quot.sound (from `check.sh comb E`), anything else
otherwise. TRIAL_ERRSET_FILE (only when BUILT is yes): the predictions whose guards or theorems
failed against the mutant, one per line.
"""
import re
import sys
from pathlib import Path

# The W controls: (name, profile of mains/T5W.lean, predictions served, values of those
# predictions, values the preregistration expects to differ (descriptive)).
P3B = ["P3.b"]
P3C = ["P3.c.about", "P3.c.bare"]
P4 = ["P4.ttt", "P4.ftt", "P4.tft", "P4.ttf", "P4.fft", "P4.ftf", "P4.tff", "P4.fff"]
P8 = ["P8.a", "P8.b", "P8.c"]
W = [
    ("W6", "M6", {"P3": P3B + P3C, "P4": P4}, ["P3.b", "P3.c.about", "P4.ftt", "P4.fft", "P4.ftf", "P4.fff"]),
    ("W7", "M7", {"P4": P4}, ["P4.fft", "P4.ftf", "P4.fff"]),
    ("W8", "M8", {"P3(c)": P3C}, ["P3.c.about", "P3.c.bare"]),
    ("W6-P8", "M6", {"P8": P8}, ["P8.a", "P8.b"]),  # the P8 table (deviation D4)
    ("W8-P8", "M8", {"P8": P8}, ["P8.b"]),
]

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_w(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        parts = line.split(" ")
        if len(parts) == 3 and parts[2] in ("holds", "FAILS"):
            out[(parts[0], parts[1])] = parts[2] == "holds"
    return out


def w(path):
    res = read_w(path)
    ok = True
    names = sorted({v for (_, v) in res})
    bad = [v for v in names if not res.get(("product", v), False)]
    if bad or not names:
        ok = False
        print(f"FAIL product: a registered value does not hold under the product's profile: {bad}")
    else:
        print(f"PASS product: all {len(names)} registered values hold under the product's profile")
    for name, prof, served, expect in W:
        failing_all = [v for v in names if not res.get((prof, v), True)]
        print(f"{name} ({prof}): values that fail under it (all {len(names)} evaluated): {failing_all}")
        caught_any = False
        for pred, values in served.items():
            fails = [v for v in values if not res.get((prof, v), True)]
            caught = bool(fails)
            caught_any |= caught
            print(f"{name} for {pred}: {'caught' if caught else 'NOT CAUGHT'} (failing: {fails})")
        served_values = [v for vs in served.values() for v in vs]
        got = [v for v in served_values if not res.get((prof, v), True)]
        same = sorted(got) == sorted(expect)
        print(f"{name}: expected difference set {sorted(expect)}; "
              f"{'the same' if same else 'a different set (finding): ' + str(sorted(got))}")
        if caught_any:
            print(f"PASS {name} caught")
        else:
            print(f"FAIL {name} not caught")
            ok = False
    return ok


# The pairs of the L table, with the negation theorem registered (Amendment 1).
L = {
    "L6": [("P3", "Candidate.excluded_of_no_own_claim_about"), ("P4", None), ("P8", None)],
    "L7": [("P4", None)],
    "L8": [("P3(c)", None)],
}


def errset_names(path):
    names = []
    for line in Path(path).read_text().splitlines():
        m = re.match(r"error set: (\S+) \(", line)
        if m:
            names.append(m.group(1))
    return names


def l(k, built, errset, n6, trial_failed):
    for pred, neg in L[k]:
        if built == "yes":
            caught = pred.split("(")[0] in trial_failed or pred in trial_failed
            print(f"{'PASS' if caught else 'FAIL'} {k} for {pred}: the library builds; "
                  f"{'caught' if caught else 'NOT CAUGHT'}: a guard or theorem of {pred} "
                  f"{'fails' if caught else 'does not fail'} against it")
            continue
        if neg is None:
            print(f"FAIL {k} for {pred}: the library does not build and no negation theorem is "
                  f"registered for the pair: not built, NOT CAUGHT")
            continue
        has = neg in errset
        if has and n6 == "ok":
            print(f"PASS {k} for {pred}: not built; {neg} is in the error set and N6-P3 elaborates "
                  f"on the three axioms: caught (Amendment 1 item 1, Amendment 2 item 2(a))")
        else:
            why = []
            if not has:
                why.append(f"{neg} is not in the error set")
            if n6 != "ok":
                why.append("N6-P3 does not elaborate on the three axioms")
            print(f"FAIL {k} for {pred}: not built; {'; '.join(why)}: NOT CAUGHT (Amendment 2 item 2)")


# Rule F's table (PREREGISTRATION.md, "Rule F"), with the F2 theorem that shows each F.
RULE_F = {
    ("L6", "Candidate.profile_eq"): ("F", "F2_6"),
    ("L6", "Candidate.excluded_of_no_own_claim_about"): ("F", "N6_P3 (registered evidence, Amendment 1)"),
    ("L6", "Candidate.excluded_of_no_claim_about"): ("B", None),
    ("L6", "selectWith_chosen_supported"): ("B", None),
    ("L7", "Candidate.profile_eq"): ("F", "F2_7"),
    ("L7", "Candidate.excluded_of_no_claim_about"): ("B", None),
    ("L7", "Candidate.excluded_of_no_own_claim_about"): ("B", None),
    ("L7", "selectWith_chosen_supported"): ("B", None),
    ("L8", "Candidate.profile_eq"): ("F", "F2_8"),
    ("L8", "Candidate.excluded_of_no_own_claim_about"): ("B", None),
}


def axioms_of(report):
    text = Path(report).read_text()
    joined = re.sub(r"\n(?!')", " ", text.strip())
    out = {}
    for chunk in joined.split("\n"):
        m = re.match(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", chunk.strip())
        if m:
            out[m.group(1)] = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
    return out


def rule_f(files, report):
    ax = axioms_of(report)
    print("RULE F (post hoc; built after the error sets of L7 and L8 were known; enters no verdict)")
    for k, f in zip(["L6", "L7", "L8"], files):
        if not Path(f).exists():
            print(f"rule F {k}: no error set (the mutation was not run)")
            continue
        for n in errset_names(f):
            cls, thm = RULE_F.get((k, n), ("unclassified (not in rule F's table)", None))
            line = f"rule F {k}: {n}: class {cls}"
            if thm:
                key = "OfferTrial." + thm.split(" ")[0]
                a = ax.get(key)
                line += (f"; shown by {thm}: " + ("elaborates, axioms " + str(a)
                         if a is not None and set(a) <= ALLOWED else "DOES NOT ELABORATE on the three axioms"))
            print(line)
        listed = [n for (kk, n) in RULE_F if kk == k]
        missing = [n for n in listed if n not in errset_names(f)]
        if missing:
            print(f"rule F {k}: in the table but not in the error set: {missing}")
    print("rule F: F2 for Candidate.profile_eq holds trivially (it restates the definition); "
          "it discriminates no property.")


def preds(log, root):
    """The predictions whose guards or theorems report an error in a build log of the trial's
    package: the id of the nearest `-- guard <id>` above the error (the part before the first
    dot), or the prefix `P<n>` of the enclosing theorem's name."""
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


def main(argv):
    if len(argv) == 3 and argv[0] == "preds":
        preds(argv[1], argv[2])
        return 0
    if len(argv) == 2 and argv[0] == "w":
        return 0 if w(argv[1]) else 0
    if len(argv) in (5, 6) and argv[0] == "l" and argv[1] in L:
        errset = errset_names(argv[3]) if Path(argv[3]).exists() else []
        failed = Path(argv[5]).read_text().split() if len(argv) == 6 and Path(argv[5]).exists() else []
        l(argv[1], argv[2], errset, argv[4], failed)
        return 0
    if len(argv) == 5 and argv[0] == "rule-f":
        rule_f(argv[1:4], argv[4])
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

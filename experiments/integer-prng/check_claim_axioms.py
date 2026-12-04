#!/usr/bin/env python3
"""Check the proven claims of a manifest against the axioms of their theorems.

For every claim of status `proven`, every theorem named in its evidence must have an axiom
report (a `#print axioms` line of Axioms.lean), and the evidence must name the axiom
`Lean.ofReduceBool` exactly when one of those theorems depends on it. A proven claim whose
evidence names no theorem fails.

Usage: check_claim_axioms.py AXIOMS_OUTPUT MANIFEST_JSON
Exit code 0 when every proven claim passes, 1 otherwise.
"""
import json
import re
import sys

REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$")
THEOREM = re.compile(r"\b(?:IntegerPrng|Evidentc|EvidentStd)\.[A-Za-z0-9_.?']*[A-Za-z0-9_?']")
TRUSTED = "Lean.ofReduceBool"


def main(axioms_path, manifest_path):
    axioms = {}
    with open(axioms_path, encoding="utf-8") as f:
        for line in f:
            m = REPORT.match(line.rstrip("\n"))
            if m:
                axioms[m.group(1)] = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
    with open(manifest_path, encoding="utf-8") as f:
        claims = [c for c in json.load(f)["claims"] if c["status"] == "proven"]
    failures = []
    for c in claims:
        evidence = c["evidence"]
        theorems = [t for t in THEOREM.findall(evidence) if t != TRUSTED]
        if not theorems:
            failures.append(f"{c['claim']}: the evidence names no theorem")
        missing = [t for t in theorems if t not in axioms]
        for t in missing:
            failures.append(f"{c['claim']}: no axiom report for {t} (add it to Axioms.lean)")
        trusting = [t for t in theorems if TRUSTED in axioms.get(t, [])]
        if trusting and TRUSTED not in evidence:
            failures.append(f"{c['claim']}: {', '.join(trusting)} depends on {TRUSTED}, which the evidence does not state")
        if not trusting and not missing and TRUSTED in evidence:
            failures.append(f"{c['claim']}: the evidence states {TRUSTED}, on which none of its theorems depends")
    for msg in failures:
        print(f"FAIL: {msg}")
    print(f"proven claims checked against their axioms: {len(claims)}, failures: {len(failures)}")
    return 1 if failures or not claims else 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))

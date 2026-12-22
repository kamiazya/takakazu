#!/usr/bin/env bash
# Builds the research package, runs the compiled measurements, checks the claims against their
# records, checks the axioms of every theorem, and runs the negative control of the axiom check.
# Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../..

# No proof by native evaluation anywhere in the package.
if grep -rn --include='*.lean' -E 'native_decide|bv_decide' . --exclude-dir=.lake; then
  echo "native evaluation found" >&2; exit 1
fi
# No sorry outside the negative control.
if grep -rn --include='*.lean' -w 'sorry' . --exclude-dir=.lake | grep -v '^./NegAxiom.lean:'; then
  echo "sorry found" >&2; exit 1
fi
# No axiom declared.
if grep -rn --include='*.lean' -E '^\s*axiom ' . --exclude-dir=.lake; then
  echo "axiom declared" >&2; exit 1
fi

lake build RealizationEvidence measure
lake exe measure
lake build RealizationEvidenceCheck

axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I "$root/scripts/check-axioms.py" check --count 98 <<<"$axioms"
# Every theorem of the package is listed.
listed=$(grep -c '^#print axioms' Axioms.lean)
declared=$(grep -h '^theorem ' RealizationEvidence/*.lean | wc -l)
[ "$listed" -eq "$declared" ] || { echo "Axioms.lean lists $listed of $declared theorems" >&2; exit 1; }

# Control H: a sorry-based promotion must be rejected.
neg=$(lake env lean NegAxiom.lean 2>/dev/null | grep "depends on axioms" || true)
echo "$neg"
grep -q sorryAx <<<"$neg" || { echo "control H: no sorryAx report" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$neg"; then
  echo "control H: check-axioms accepted a sorry" >&2; exit 1
fi
echo "control H: rejected, as required"

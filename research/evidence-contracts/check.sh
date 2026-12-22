#!/usr/bin/env bash
# Builds the research package (the copied files and the modules of this study), which runs
# every control and mutant as a theorem; checks that the copies equal their source, that the
# product is unchanged, the axioms of every theorem, and the negative control of the axiom check.
# Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../..

# No proof by native evaluation anywhere in the package.
if grep -rn --include='*.lean' -E 'native_decide|bv_decide' . --exclude-dir=.lake; then
  echo "native evaluation found" >&2; exit 1
fi
# No sorry outside the negative control.
if grep -rn --include='*.lean' -w 'sorry' . --exclude-dir=.lake | grep -v -e '^./NegAxiom.lean:' -e '^./p2/NegAxiom.lean:'; then
  echo "sorry found" >&2; exit 1
fi
# No axiom declared.
if grep -rn --include='*.lean' -E '^\s*axiom ' . --exclude-dir=.lake; then
  echo "axiom declared" >&2; exit 1
fi

# C2: the copied files equal their source in research/realization-evidence/ (commit 8884eb3),
# byte for byte.
if git -C "$root" cat-file -e 8884eb3 2>/dev/null; then
  for f in RealizationEvidence/*.lean; do
    want=$(git -C "$root" show "8884eb3:research/realization-evidence/$f" | sha256sum | cut -d' ' -f1)
    have=$(sha256sum "$f" | cut -d' ' -f1)
    [ "$want" = "$have" ] || { echo "copy differs from its source: $f" >&2; exit 1; }
  done
  echo "C2: $(ls RealizationEvidence/*.lean | wc -l) copied files equal their source"
else
  echo "C2: commit 8884eb3 not available; copies not compared" >&2; exit 1
fi

# C1: the product is the pinned one.
if ! git -C "$root" diff --quiet fee578ce -- std Evidentc Evidentc.lean lakefile.toml \
    lake-manifest.json lean-toolchain scripts experiments docs; then
  echo "the product differs from fee578ce" >&2; exit 1
fi
echo "C1: product unchanged against fee578ce"

lake build RealizationEvidence EvidenceContracts

axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I "$root/scripts/check-axioms.py" check --count 197 <<<"$axioms"
# Every theorem of the package is listed, by name, before the definitions section.
listed=$(sed '/^-- Proof-carrying definitions/q' Axioms.lean | grep '^#print axioms' |
  awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' EvidenceContracts/*.lean |
  awk '{print "EvidenceContracts." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's theorem list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}

# Control H: a sorry-based proof of a false contract must be rejected.
neg=$(lake env lean NegAxiom.lean 2>/dev/null | grep "depends on axioms" || true)
echo "$neg"
grep -q sorryAx <<<"$neg" || { echo "control H: no sorryAx report" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$neg"; then
  echo "control H: check-axioms accepted a sorry" >&2; exit 1
fi
echo "control H: rejected, as required"
echo "all checks passed"

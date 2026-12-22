#!/usr/bin/env bash
# P1-a's checks, modelled on check.sh (P0), which is left unchanged: no native evaluation, sorry
# or axiom in P1-a's files; the product is unchanged; P1-a builds; every theorem of P1-a depends
# on the standard axioms only and is listed; the negative control of the axiom check (control H)
# still rejects a sorry; and Q12's registered grep, on P1-a's path.
# Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../..
files=(EvidenceContracts/P1a/*.lean P1Axioms.lean)

# No proof by native evaluation, no sorry, no axiom declared, in P1-a's files.
if grep -n -E 'native_decide|bv_decide' "${files[@]}"; then
  echo "native evaluation found" >&2; exit 1
fi
if grep -n -w 'sorry' "${files[@]}"; then
  echo "sorry found" >&2; exit 1
fi
if grep -n -E '^\s*axiom ' "${files[@]}"; then
  echo "axiom declared" >&2; exit 1
fi
echo "bans: none of native_decide, bv_decide, sorry or axiom in ${#files[@]} files"

# The product is the pinned one.
if ! git -C "$root" diff --quiet fee578ce -- std Evidentc Evidentc.lean lakefile.toml \
    lake-manifest.json lean-toolchain scripts experiments docs; then
  echo "the product differs from fee578ce" >&2; exit 1
fi
echo "C1: product unchanged against fee578ce"

lake build EvidenceContracts.P1a.All

axioms=$(lake env lean P1Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count 147 <<<"$axioms"
# Every theorem of P1-a is listed, by name.
listed=$(grep '^#print axioms' P1Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' EvidenceContracts/P1a/*.lean |
  awk '{print "EvidenceContracts.P1." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "P1Axioms.lean's theorem list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
echo "theorem list: $(wc -l <<<"$declared") declared, all listed"

# Control H (P0's file, unchanged): a sorry-based proof must be rejected.
neg=$(lake env lean NegAxiom.lean 2>/dev/null | grep "depends on axioms" || true)
grep -q sorryAx <<<"$neg" || { echo "control H: no sorryAx report" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$neg"; then
  echo "control H: check-axioms accepted a sorry" >&2; exit 1
fi
echo "control H: rejected, as required"

# Q12 (PREREG-P1-AMEND N6), on P1-a's path: printed for the report, not judged here. The
# expected hits are theorem statements and `status_eq`.
echo "Q12 grep:"
grep -nE 'Status\.ble|\.ble |\.status *(==|=|≤|<|!=)' EvidenceContracts/P1a/*.lean |
  grep -v Mutants || echo "(no hit)"
echo "all checks passed"

#!/usr/bin/env bash
# P2 of the evidence-contracts study: builds EvidenceGen (every property, mutant and #guard runs
# at elaboration), checks the source bans, that the product and the parent research package are
# the pinned ones, that no product module was compiled by this build, the axioms of every theorem
# and proof-carrying definition, the axiom negative control, and the accuracy-hypotheses audit
# with its teeth. Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..

# C3: source bans in every Lean file of p2/.
if grep -rnw --include='*.lean' -E 'native_decide|bv_decide' . --exclude-dir=.lake; then
  echo "native evaluation found" >&2; exit 1
fi
if grep -rnw --include='*.lean' -E 'implemented_by|extern|unsafe|partial' . --exclude-dir=.lake; then
  echo "implemented_by/extern/unsafe/partial found" >&2; exit 1
fi
if grep -rnw --include='*.lean' 'sorry' . --exclude-dir=.lake | grep -v '^./NegAxiom.lean:'; then
  echo "sorry found" >&2; exit 1
fi
if grep -rnw --include='*.lean' 'axiom' . --exclude-dir=.lake; then
  echo "axiom declared" >&2; exit 1
fi
if grep -rnw --include='*.lean' 'set_option' . --exclude-dir=.lake; then
  echo "set_option found" >&2; exit 1
fi
echo "C3: no native evaluation, implemented_by, extern, unsafe, partial, set_option, sorry (outside NegAxiom.lean) or axiom"

# C1: the product is the pinned one (everything outside research/).
if ! git -C "$root" diff --quiet fee578ce -- . ':(exclude)research'; then
  echo "the product differs from fee578ce" >&2; exit 1
fi
echo "C1: everything outside research/ unchanged against fee578ce"

# C2: the parent research package is the one P2 was registered against (369d6829).
# The axes study (P1-a) adds its own files beside the package (EvidenceContracts/P1a/, P1Axioms.lean). They are
# not part of the package P2 was registered against, so C2 leaves them out; P1-a's own check covers them.
top=$(git -C "$root" ls-files ':(glob)research/evidence-contracts/*.lean' \
    ':(exclude)research/evidence-contracts/P1Axioms.lean' | sort | tr '\n' ' ')
want="research/evidence-contracts/Axioms.lean research/evidence-contracts/EvidenceContracts.lean research/evidence-contracts/NegAxiom.lean research/evidence-contracts/RealizationEvidence.lean "
[ "$top" = "$want" ] || { echo "C2 malformed: the glob lists $top" >&2; exit 1; }
if ! git -C "$root" diff --quiet 369d6829 -- research/evidence-contracts/EvidenceContracts \
    research/evidence-contracts/RealizationEvidence \
    ':(glob)research/evidence-contracts/*.lean' research/evidence-contracts/lakefile.toml \
    research/evidence-contracts/lake-manifest.json research/evidence-contracts/lean-toolchain \
    ':(exclude)research/evidence-contracts/EvidenceContracts/P1a' \
    ':(exclude)research/evidence-contracts/P1Axioms.lean'; then
  echo "the parent package differs from 369d6829" >&2; exit 1
fi
echo "C2: parent package unchanged against 369d6829"

# S7: no product module is compiled by this build.
oleans() {
  for d in "$root/.lake/build/lib" "$root/std/.lake/build/lib"; do
    find "$d" -name '*.olean' -print0 2>/dev/null | sort -z | xargs -0 -r sha256sum | sha256sum
  done
}
before=$(oleans)
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log" | tail -n 3
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "build failed" >&2; exit 1; }
if grep -E 'Built (Evidentc|Evident)([. ]|$)' "$log"; then
  echo "S7: the build compiled a product module; stop" >&2; exit 1
fi
after=$(oleans)
[ "$before" = "$after" ] || { echo "S7: product oleans changed; stop" >&2; exit 1; }
echo "S7: no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence)\.' "$log"; then
  echo "note: parent research modules were rebuilt (allowed, reported)"
fi
echo "C5: $(cat EvidenceGen/*.lean | grep -c '^#guard') #guard lines elaborated"

# C4: axioms.
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I "$root/scripts/check-axioms.py" check --count 107 <<<"$axioms"
listed=$(sed '/^-- Proof-carrying definitions/q' Axioms.lean | grep '^#print axioms' |
  awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' EvidenceGen/*.lean | awk '{print "EvidenceGen." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's theorem list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
echo "C4: $(echo "$declared" | wc -l) theorems listed, each within the standard axioms"
# The definitions section names only definitions that the sources declare.
for d in $(sed -n '/^-- Proof-carrying definitions/,$p' Axioms.lean | grep '^#print axioms' |
    awk '{print $3}' | sed 's/^EvidenceGen\.//'); do
  grep -qE "^(def|structure) $d( |$)" EvidenceGen/*.lean ||
    { echo "Axioms.lean lists $d, which no source declares as a definition" >&2; exit 1; }
done
echo "C4: every listed definition is declared"

# Control H: a sorry-based proof must be rejected, for its sorry.
neg=$(lake env lean NegAxiom.lean 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_computes' depends on axioms: \[(.*, )?sorryAx(, .*)?\]$" <<<"$neg" ||
  { echo "control H: no sorryAx report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$neg" >/dev/null 2>&1; then
  echo "control H: the sorry proof was accepted" >&2; exit 1
fi
echo "control H: the sorry proof is reported with sorryAx and rejected"

# P2-2 audit (amendment N9; a substring heuristic over each statement) and its teeth.
audit=$(bash scripts/accuracy-hypotheses.sh)
echo "$audit"
grep -qx "accuracy-hypotheses: 7 theorems mention an accuracy, 0 without a proven hypothesis" \
  <<<"$audit" || { echo "audit: not the 7 registered accuracy theorems" >&2; exit 1; }
set +e
teeth=$(bash scripts/accuracy-hypotheses.sh --teeth 2>&1)
teeth_rc=$?
set -e
[ "$teeth_rc" -ne 0 ] && grep -qx "EvidenceGen.teeth_meets: NONE" <<<"$teeth" ||
  { echo "audit teeth: the unproven accuracy theorem was not reported as NONE" >&2; exit 1; }
echo "audit teeth: the accuracy theorem without a proven hypothesis is reported as NONE"
echo "P2 check: all passed"

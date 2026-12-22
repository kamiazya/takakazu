#!/usr/bin/env bash
# S2Set (PREREG-S2SET.md as amended by PREREG-S2SET-AMEND.md): checks the source bans of s2set/,
# that the product and the parent study are the pinned ones, builds S2Set (every property, control
# and mutant is a theorem, checked at elaboration), that no product module was compiled, the axioms
# of every theorem and definition, that Axioms.lean lists exactly the declarations, the axiom
# negative control on a temporary file outside the tree, and then runs the parent study's three
# checks once each, unchanged. Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts

# Bans in every Lean file of s2set/ (comments and docstrings included): no native evaluation, no
# line-leading axiom, and the word for an unfinished proof nowhere, so that the parent check's
# greps over the whole study stay clean.
if grep -rn --include='*.lean' -E 'native_decide|bv_decide' . --exclude-dir=.lake; then
  echo "native evaluation found" >&2; exit 1
fi
if grep -rn --include='*.lean' -E '^\s*axiom ' . --exclude-dir=.lake; then
  echo "axiom declared" >&2; exit 1
fi
if grep -rnw --include='*.lean' 'sorry' . --exclude-dir=.lake; then
  echo "sorry found" >&2; exit 1
fi
nlean=$(find . -name '*.lean' -not -path './.lake/*' | wc -l)
echo "bans: no native_decide, bv_decide, line-leading axiom or sorry in $nlean Lean files"

# C1: the product (everything outside research/) is the pinned one.
if ! git -C "$root" diff --quiet fee578ce -- . ':(exclude)research'; then
  echo "the product differs from fee578ce" >&2; exit 1
fi
echo "C1: everything outside research/ unchanged against fee578ce"

# C2: what this study's result depends on is unchanged: the parent package's Lean inputs (its modules
# and Lake files) against 42f82929, the registration's base, and the two registration files against
# 698a3a9f, the amended registration. Documents of other studies, and other studies' own packages, may
# change later without touching this result, so they are not compared.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain")
if ! git -C "$root" diff --quiet 42f82929 -- "${inputs[@]}"; then
  echo "the parent package's Lean inputs differ from 42f82929" >&2; exit 1
fi
if ! git -C "$root" diff --quiet 698a3a9f -- "$study/PREREG-S2SET.md" "$study/PREREG-S2SET-AMEND.md"; then
  echo "the registration differs from 698a3a9f" >&2; exit 1
fi
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" "$study/s2set" || true)
[ -z "$extra" ] || { echo "untracked files among this study's inputs: $extra" >&2; exit 1; }
echo "C2: parent Lean inputs unchanged against 42f82929; registration unchanged against 698a3a9f"

# Build, and no product module compiled by it.
oleans() {
  for d in "$root/.lake/build/lib" "$root/std/.lake/build/lib"; do
    find "$d" -name '*.olean' -print0 2>/dev/null | sort -z | xargs -0 -r sha256sum | sha256sum
  done
}
before=$(oleans)
log=$(mktemp)
neg_dir=$(mktemp -d)
trap 'rm -f "$log"; rm -rf "$neg_dir"' EXIT
lake build 2>&1 | tee "$log" | tail -n 3
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "build failed" >&2; exit 1; }
if grep -E 'Built (Evidentc|Evident)([. ]|$)' "$log"; then
  echo "the build compiled a product module; stop" >&2; exit 1
fi
after=$(oleans)
[ "$before" = "$after" ] || { echo "product oleans changed; stop" >&2; exit 1; }
echo "build: S2Set built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence)\.' "$log"; then
  echo "note: parent research modules were rebuilt (allowed, reported)"
fi

# Axioms of every theorem and definition, and the lists against the declarations.
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
python3 -I "$root/scripts/check-axioms.py" check --count 169 <<<"$axioms"
listed_thm=$(sed '/^-- Definitions/q' Axioms.lean | grep '^#print axioms' | awk '{print $3}' | sort)
declared_thm=$(grep -h '^theorem ' S2Set/*.lean | awk '{print "EvidenceContracts.S2Set." $2}' | sort)
[ "$listed_thm" = "$declared_thm" ] || {
  echo "Axioms.lean's theorem list differs from the theorems declared:" >&2
  diff <(echo "$listed_thm") <(echo "$declared_thm") >&2 || true
  exit 1
}
listed_def=$(sed -n '/^-- Definitions/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}' |
  sort)
declared_def=$(grep -hE '^(def|abbrev) ' S2Set/*.lean | awk '{print "EvidenceContracts.S2Set." $2}' |
  sort)
[ "$listed_def" = "$declared_def" ] || {
  echo "Axioms.lean's definition list differs from the definitions declared:" >&2
  diff <(echo "$listed_def") <(echo "$declared_def") >&2 || true
  exit 1
}
if grep -hE '^(private|protected|noncomputable|instance|lemma) ' S2Set/*.lean; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
echo "axioms: $(wc -l <<<"$declared_thm") theorems and $(wc -l <<<"$declared_def") definitions listed, each within the standard axioms"

# Negative control: a forged proof of a false contract, on a temporary file outside the tree.
# The exact report line is required, so a file that failed to import cannot pass.
neg="$neg_dir/Neg.lean"
cat >"$neg" <<'EOF'
import S2Set
open EvidenceContracts.S2Set Evident.Computation
theorem forged_exact : (cBoth Accuracy.exact).Holds := by
  sorry
#print axioms forged_exact
EOF
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_exact' depends on axioms: \[(.*, )?sorryAx(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no sorryAx report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "negative control: the forged proof is reported with sorryAx and rejected"

# The parent study's checks, each once, unchanged.
for c in ../check.sh ../p1a-check.sh ../p2/check.sh; do
  out=$(bash "$c" 2>&1) || { echo "$out" | tail -n 20 >&2; echo "$c failed" >&2; exit 1; }
  summary=$(grep '^check-axioms:' <<<"$out" | head -n 1 || true)
  if [ "$c" = ../check.sh ]; then
    grep -q '^check-axioms: 197 reports accepted' <<<"$summary" ||
      { echo "the parent check did not accept its 197 reports" >&2; exit 1; }
  fi
  echo "$c: $summary; $(tail -n 1 <<<"$out")"
done
echo "S2Set check: all passed"

#!/usr/bin/env bash
# Weakest (PREREG-WEAKEST.md as amended by PREREG-WEAKEST-AMEND.md, its re-review response
# included): checks the source bans of weakest/, that the product, the registration and the parent
# study are the pinned ones, builds Weakest (every cell, class, property, mutant kill and truth
# theorem is checked at elaboration), that no product module was compiled, the axioms of every
# theorem, that the registered names are exactly the 207 of the amendment's §7 and that Axioms.lean
# lists exactly the theorems declared, the axiom negative control on a temporary file outside the
# tree, and then runs the parent study's four checks once each, unchanged. Exits nonzero on any
# failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts
# The word for an unfinished proof, and the axiom it adds, are assembled here so that no file of
# this study spells them.
kw="sor""ry"
kwax="${kw}Ax"

# 1. Bans in every Lean file of weakest/ (comments and docstrings included).
if grep -rn --include='*.lean' -E 'native_decide|bv_decide' . --exclude-dir=.lake; then
  echo "native evaluation found" >&2; exit 1
fi
if grep -rn --include='*.lean' -E '^\s*axiom ' . --exclude-dir=.lake; then
  echo "axiom declared" >&2; exit 1
fi
if grep -rnw --include='*.lean' "$kw" . --exclude-dir=.lake; then
  echo "the keyword of an unfinished proof found" >&2; exit 1
fi
nlean=$(find . -name '*.lean' -not -path './.lake/*' | wc -l)
echo "1. bans: no native_decide, bv_decide, line-leading axiom or the unfinished-proof keyword in $nlean Lean files"

# 2. The product (everything outside research/) is the pinned one.
if ! git -C "$root" diff --quiet fee578ce -- . ':(exclude)research'; then
  echo "the product differs from fee578ce" >&2; exit 1
fi
echo "2. C1: everything outside research/ unchanged against fee578ce"

# 3. What this study's result depends on is unchanged: the parent package's Lean inputs (its modules
# and Lake files) and PREREG-WEAKEST.md against 0437b5e9, the registration, and the amendment against
# 7838a594, the commit that adds its re-review response. Documents of other studies, and other
# studies' own packages, may change later without touching this result, so they are not compared.
# Also compared: the parent's two checks, which step 8 runs and the registration says are not
# edited, and the transcription source of the E6 and E7 fixtures.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain"
  "$study/check.sh" "$study/p1a-check.sh" "$study/p1/builds/Y/Examples.lean.txt")
if ! git -C "$root" diff --quiet 0437b5e9 -- "${inputs[@]}" "$study/PREREG-WEAKEST.md"; then
  echo "the registration or the parent package's Lean inputs differ from 0437b5e9" >&2; exit 1
fi
if ! git -C "$root" diff --quiet 7838a594 -- "$study/PREREG-WEAKEST-AMEND.md"; then
  echo "the amendment differs from 7838a594" >&2; exit 1
fi
echo "3. registration and parent Lean inputs unchanged against 0437b5e9; amendment unchanged against 7838a594"

# 4. No untracked file among this study's inputs.
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" "$study/weakest" || true)
[ -z "$extra" ] || { echo "untracked files among this study's inputs: $extra" >&2; exit 1; }
echo "4. no untracked file among this study's inputs"

# 5. Build, compiling no product module, with the product's .olean hashes unchanged.
oleans() {
  for d in "$root/.lake/build/lib" "$root/std/.lake/build/lib"; do
    find "$d" -name '*.olean' -print0 2>/dev/null | sort -z | xargs -0 -r sha256sum | sha256sum
  done
}
before=$(oleans)
log=$(mktemp)
neg_dir=$(mktemp -d)
trap 'rm -f "$log"; rm -rf "$neg_dir"' EXIT
lake build 2>&1 | tee "$log" | tail -n 1
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "build failed" >&2; exit 1; }
if grep -E 'Built (Evidentc|Evident)([. ]|$)' "$log"; then
  echo "the build compiled a product module; stop" >&2; exit 1
fi
after=$(oleans)
[ "$before" = "$after" ] || { echo "product oleans changed; stop" >&2; exit 1; }
echo "5. build: Weakest built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence)\.' "$log"; then
  echo "note: parent research modules were rebuilt (allowed, reported)"
fi

# 6. Axioms of every theorem; the registered names; the list against the declarations.
axioms=$(lake env lean Axioms.lean)
echo "$axioms" | tail -n 3
total=$(grep -c '^#print axioms' Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count "$total" <<<"$axioms" | tail -n 1
ns=EvidenceContracts.Weakest
registered=$( {
  for c in KREF KREF2 NLBL NREFENV KREF3 KCONV NREFO NREFN E6 E7 Q7D KF1 KFUN KSRa KSRw NNAR1 \
      NNAR2 NENV NILL NMAX; do
    for r in W0 W1 W2 W2o W5; do echo "cell_${c}_${r}"; done
  done
  echo cell_NMAX_W3r
  for r in W0 W1 W2 W2o W5; do echo "C4_$r"; done
  for p in C1 C2 C3 B; do for r in W0 W1 W2 W2o W5; do echo "${p}_$r"; done; done
  echo Bplus_W0 Bplus_W1 Bplus_W2_fails Bplus_W2o Bplus_W5
  echo A_W0_fails A_W1 A_W2 A_W2o A_W5_fails
  echo sA_W0_fails sA_W1_fails sA_W2 sA_W2o_fails sA_W5_fails
  echo D_W1 D_W2 D_W2o D_W5 E_W1 E_W2 E_W2o E_W5
  echo chain_W0_W5 chain_W5_W1 chain_W1_W2o chain_W2o_W2
  echo strict_W0_W5 strict_W5_W1 strict_W1_W2o strict_W2o_W2
  echo W0_normal W1_restored_eq_W0 W2_restored_ne_W0 W2o_restored_ne_W0 wit_names_of_serves
  echo W3_iff_W1 W3r_imp_W1 strongA_incompatible_Bplus
  for c in E6 E7 Q7D KF1 KFUN KSRw NNAR2 KREF KREF2 NLBL NREFENV NREFO KREF3 KCONV; do
    echo "class_$c"
  done
  echo truth_E7 truth_Q7D truth_NENV truth_NNAR truth_NREFN genuine_NREFO false_NLBL
  echo false_NREFENV truth_NMAX
  echo kill_MC1 kill_MC2 kill_MC3 kill_Menv kill_MB1 kill_MB2 kill_W2k kill_MBplus kill_Moverlap
  echo kill_Menvrow kill_MA1 kill_MA2 kill_MA3 kill_MD
  echo inst_A inst_B inst_Bplus inst_D inst_E
} | tr ' ' '\n' | sed '/^$/d' | awk -v ns="$ns" '{print ns "." $1}' | sort)
nreg=$(wc -l <<<"$registered")
[ "$nreg" -eq 207 ] || { echo "the registered list has $nreg names, not 207" >&2; exit 1; }
[ "$(uniq -d <<<"$registered")" = "" ] || { echo "a registered name is repeated" >&2; exit 1; }
listed_reg=$(sed -n '/^-- Registered/,/^-- Helpers/p' Axioms.lean | grep '^#print axioms' |
  awk '{print $3}' | sort)
[ "$listed_reg" = "$registered" ] || {
  echo "Axioms.lean's registered section differs from the registered names:" >&2
  diff <(echo "$listed_reg") <(echo "$registered") >&2 || true
  exit 1
}
listed=$(grep '^#print axioms' Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' Weakest/*.lean | awk -v ns="$ns" '{print ns "." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
if grep -hE '^(private|protected|noncomputable|instance|lemma) ' Weakest/*.lean; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
missing=$(comm -23 <(echo "$registered") <(echo "$declared"))
[ -z "$missing" ] || { echo "registered names not declared: $missing" >&2; exit 1; }
nhelp=$(sed -n '/^-- Helpers/,/^-- Post hoc/p' Axioms.lean | grep -c '^#print axioms')
posthoc=$(sed -n '/^-- Post hoc/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}')
echo "6. axioms: $total theorems within the standard axioms; the 207 registered names all declared;"
echo "   $nhelp helper lemmas and $(wc -l <<<"$posthoc") post-hoc theorems beyond them:" $posthoc

# 7. Negative control: a forged proof of a refused admission, on a temporary file outside the
# tree. The exact report line is required, so a file that failed to import cannot pass.
neg="$neg_dir/Neg.lean"
printf '%s\n' 'import Weakest' 'open EvidenceContracts EvidenceContracts.Weakest' \
  'theorem forged_weakest : W2o (toDs [krefE, krefR]) krefReq .tested := by' "  $kw" \
  '#print axioms forged_weakest' >"$neg"
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_weakest' depends on axioms: \[(.*, )?$kwax(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no $kwax report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "7. negative control: the forged proof is reported with $kwax and rejected"

# 8. The parent study's checks, each once, as committed (`check.sh` and `p1a-check.sh` are held
# unchanged against 0437b5e9 by step 3; `s2set/check.sh` is its narrowed version of f6af8196). Every
# one is run and reported; any failure fails this check.
failed=0
for c in ../check.sh ../p1a-check.sh ../p2/check.sh ../s2set/check.sh; do
  if out=$(bash "$c" 2>&1); then
    summary=$(grep '^check-axioms:' <<<"$out" | head -n 1 || true)
    echo "8. $c: passed; $summary; $(tail -n 1 <<<"$out")"
  else
    failed=1
    echo "8. $c: FAILED; its last lines:" >&2
    tail -n 5 <<<"$out" >&2
  fi
done
[ "$failed" -eq 0 ] || { echo "Weakest check: a parent check failed" >&2; exit 1; }
echo "Weakest check: all passed"

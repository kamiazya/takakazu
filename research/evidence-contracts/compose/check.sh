#!/usr/bin/env bash
# Compose (PREREG-COMPOSE.md as amended by PREREG-COMPOSE-AMEND.md, its re-review response
# included): checks the source bans of compose/, that the product, the registration, the amendment
# and the parent, Weakest and Location packages are the pinned ones, that no file among them or in
# compose/ is untracked, builds Compose (every cell, truth, property, mutant kill and vacuity
# theorem is checked at elaboration), that no product module was compiled, the axioms of every
# theorem, that the registered names are exactly the 133 of the amendment's §15 (with the re-review
# response's kind_no_promotion) and that Axioms.lean lists exactly the theorems declared, the axiom
# negative control on a temporary file outside the tree, and then runs ../location/check.sh once
# (which runs ../weakest/check.sh and the parent study's four checks). Exits nonzero on any
# failure. Step 4 records its failure and the later steps still run, so that one run reports every
# step; the script then exits nonzero. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts
failed=""
# The word for an unfinished proof, and the axiom it adds, are assembled here so that no file of
# this study spells them.
kw="sor""ry"
kwax="${kw}Ax"

# 1. Bans in every Lean file of compose/ (comments and docstrings included).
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
echo "2. everything outside research/ unchanged against fee578ce"

# 3. What this study's result depends on is unchanged: the parent package's Lean inputs, the
# parent checks step 8 runs (through ../location/check.sh and ../weakest/check.sh), the Weakest
# and Location packages (modules, Lake files, Axioms.lean, check), against f62a7b44 (registered,
# PREREG §10 step 3) and against 27345373, the commit that adds the registration; PREREG-COMPOSE.md
# against 27345373; the amendment against 54e6a122, the commit that adds its re-review response.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain"
  "$study/check.sh" "$study/p1a-check.sh" "$study/p2/check.sh" "$study/s2set/check.sh"
  "$study/weakest/Weakest" ":(glob)$study/weakest/*.lean" "$study/weakest/lakefile.toml"
  "$study/weakest/lake-manifest.json" "$study/weakest/lean-toolchain" "$study/weakest/check.sh"
  "$study/location/Location" ":(glob)$study/location/*.lean" "$study/location/lakefile.toml"
  "$study/location/lake-manifest.json" "$study/location/lean-toolchain"
  "$study/location/check.sh")
for pin in f62a7b44 27345373; do
  if ! git -C "$root" diff --quiet "$pin" -- "${inputs[@]}"; then
    echo "the parent, Weakest or Location inputs differ from $pin" >&2; exit 1
  fi
done
if ! git -C "$root" diff --quiet 27345373 -- "$study/PREREG-COMPOSE.md"; then
  echo "the registration differs from 27345373" >&2; exit 1
fi
if ! git -C "$root" diff --quiet 54e6a122 -- "$study/PREREG-COMPOSE-AMEND.md"; then
  echo "the amendment differs from 54e6a122" >&2; exit 1
fi
echo "3. parent, Weakest and Location inputs and checks unchanged against f62a7b44 and 27345373;"
echo "   registration unchanged against 27345373; amendment unchanged against 54e6a122"

# 4. No untracked file among the inputs this study depends on, the registration files, or in
# compose/ itself. A failure here is recorded, reported, and makes the script exit nonzero after
# the remaining steps.
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" \
  "$study/PREREG-COMPOSE.md" "$study/PREREG-COMPOSE-AMEND.md" "$study/compose" || true)
if [ -z "$extra" ]; then
  echo "4. no untracked file among this study's inputs, the registration files or in compose/"
else
  echo "4. FAILED: untracked files among this study's inputs or in compose/ ($(wc -l <<<"$extra")):"
  sed 's/^/   /' <<<"$extra"
  failed="step 4 (untracked files)"
fi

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
echo "5. build: Compose built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence|Weakest|Location)\.' "$log"; then
  echo "note: parent, Weakest or Location research modules were rebuilt (allowed, reported)"
fi

# 6. Axioms of every theorem; the registered names; the list against the declarations.
axioms=$(lake env lean Axioms.lean)
echo "$axioms" | tail -n 3
total=$(grep -c '^#print axioms' Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count "$total" <<<"$axioms" | tail -n 1
ns=EvidenceContracts.Compose
registered=$( {
  echo comp_sound comp_sound_mono cover_of_bound pull_sound plan_comp_sound
  echo no_bound_without_sensitivity issuePP_sound
  echo compok_attained step_not_lip1 step_lip100 range_pull_fixture scopex_pull_empty mono_fixture
  for c in COMPOK STEP RANGE LIPRANGE SCOPEX NONMONO MONO SCOPECOND; do
    echo "cell1_$c" "truth1_$c"
  done
  echo kill_Mnaive kill_MLdecl kill_Mimage kill_MlipImage kill_MnaiveRange kill_Mendpoint kill_Mwide
  echo measComp_sound_under
  echo sep_needed cond_needed runcover_needed cancel_not_observed sampled_not_bound inst_measComp
  for c in FUSE STAGECOND RUNCOVER CANCEL SAMPF; do echo "truth2_$c"; done
  echo kill_MsepDrop kill_Mcond kill_MrunImage kill_Mobs kill_MsmpAsObs
  for kf in P O S E; do for kg in P O S E; do echo "cell3_${kf}_$kg"; done; done
  for s in proven declared measured absent; do echo "cell3_sens_$s"; done
  echo observed_never_derived kind_no_promotion scope_inter_sound
  echo prodStatus_table prod_range_intermediate prod_range_pulled truth3_parts
  echo kill_MobsKeep kill_MkindMax
  for c in FREFIN FREFOUT GREFIN GREFOUT; do
    for r in Blind OverlapX Transport; do echo "cell4_${c}_$r"; done
    echo "truth4_$c"
  done
  echo truth4_WHOLE cell4_WHOLE_f cell4_WHOLE_g whole_ref_not_attributable
  for w in W0 W5 W1 W2o W2; do echo "cell4enc_WHOLE_$w"; done
  echo transport_blocks_reaching chain_Transport_Blind whole_ref_some_premise prod_part_refuted
  echo kill_MpartIgnored kill_Mnumeric kill_MblameParts
  echo rel_comp_sound plan_rel_sound stageScope_inter planIssue_sound
  echo plan_records_true plan_bound_table plan_allowed_table plan_loose_GC range_depends_upstream
  echo cell5_issue_table choice_fixture truth5_CHOICE truth5_OWNLOC
  echo kill_MownLoc kill_MrelSome kill_MrelPick
  echo inst_plan inst_transport inst_scope
} | tr ' ' '\n' | sed '/^$/d' | awk -v ns="$ns" '{print ns "." $1}' | sort)
nreg=$(wc -l <<<"$registered")
[ "$nreg" -eq 133 ] || { echo "the registered list has $nreg names, not 133" >&2; exit 1; }
[ "$(uniq -d <<<"$registered")" = "" ] || { echo "a registered name is repeated" >&2; exit 1; }
nkill=$(grep -c "^$ns\.kill_" <<<"$registered")
[ "$nkill" -eq 20 ] || { echo "the registered list has $nkill kill theorems, not 20" >&2; exit 1; }
listed_reg=$(sed -n '/^-- Registered$/,/^-- Helpers$/p' Axioms.lean |
  grep '^#print axioms' | awk '{print $3}' | sort)
[ "$listed_reg" = "$registered" ] || {
  echo "Axioms.lean's registered section differs from the registered names:" >&2
  diff <(echo "$listed_reg") <(echo "$registered") >&2 || true
  exit 1
}
listed=$(grep '^#print axioms' Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' Compose/*.lean | awk -v ns="$ns" '{print ns "." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
if grep -hE '^\s*(private|protected|noncomputable|instance|lemma|theorem) ' Compose/*.lean |
    grep -vE '^theorem '; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
missing=$(comm -23 <(echo "$registered") <(echo "$declared"))
[ -z "$missing" ] || { echo "registered names not declared: $missing" >&2; exit 1; }
nhelp=$(sed -n '/^-- Helpers$/,/^-- Post hoc$/p' Axioms.lean | grep -c '^#print axioms')
posthoc=$(sed -n '/^-- Post hoc$/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}')
echo "6. axioms: $total theorems within the standard axioms; the 133 registered names (20 mutant"
echo "   kills) all declared; $nhelp helper lemmas and $(wc -l <<<"$posthoc") post-hoc theorems"
echo "   beyond them:" $posthoc

# 7. Negative control: a forged proof of a false bound (COMPOK's maximum is 4, not 2), on a
# temporary file outside the tree. The exact report line is required, so a file that failed to
# import cannot pass.
neg="$neg_dir/Neg.lean"
printf '%s\n' 'import Compose' 'open EvidenceContracts EvidenceContracts.Compose' \
  'theorem forged_compose : BoundOn (fun x => cgI .gpu (cfI .gpu x)) (fun x => cmg (cmf x)) R16 2 := by' \
  "  $kw" '#print axioms forged_compose' >"$neg"
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_compose' depends on axioms: \[(.*, )?$kwax(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no $kwax report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "7. negative control: the forged proof is reported with $kwax and rejected"

# 8. Location's check, once, as committed (held unchanged by step 3); it runs Weakest's check,
# which runs the parent study's four checks.
if out=$(bash ../location/check.sh 2>&1); then
  echo "8. ../location/check.sh: passed"
  grep -E '^(6\.|8\.)' <<<"$out" | sed 's/^/   /'
  echo "   $(tail -n 1 <<<"$out")"
else
  echo "8. ../location/check.sh: FAILED; its last lines:" >&2
  tail -n 8 <<<"$out" >&2
  echo "Compose check: Location's check failed" >&2; exit 1
fi
if [ -n "$failed" ]; then
  echo "Compose check: FAILED at $failed; every other step passed" >&2; exit 1
fi
echo "Compose check: all passed"

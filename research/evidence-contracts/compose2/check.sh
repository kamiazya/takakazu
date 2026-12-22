#!/usr/bin/env bash
# Compose2 (PREREG-COMPOSE2.md, its "Review response" section included): checks the source bans
# of compose2/, that the product is the pinned one, that compose/ and every input its check pins
# are unchanged against 79262564, that the registration is pinned, that no file among them or in
# compose2/ is untracked, builds Compose2 (every cell, fixture, mutant kill, rival table and
# vacuity theorem is checked at elaboration), that no product module was compiled, the axioms of
# every theorem, that the registered names are exactly the 81 of the registration with its review
# response and that Axioms.lean lists exactly the theorems declared, the non-equivalence guard on
# every kill theorem, the axiom negative control on a temporary file outside the tree, and then
# runs ../compose/check.sh once (which runs ../location/check.sh and everything below it). Exits
# nonzero on any failure. Step 4 records its failure and the later steps still run, so that one
# run reports every step; the script then exits nonzero. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts
failed=""
# The word for an unfinished proof, and the axiom it adds, are assembled here so that no file of
# this study spells them.
kw="sor""ry"
kwax="${kw}Ax"

# 1. Bans in every Lean file of compose2/ (comments and docstrings included).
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

# 3. What this study's result depends on is unchanged against 79262564, the commit at which COMPOSE
# is complete: every file of compose/, the inputs compose/check.sh pins (the parent package's Lean
# inputs and checks, the Weakest and Location packages), COMPOSE's registration, amendment and
# results file. PREREG-COMPOSE2.md against 22c8c788, the commit that adds its review response; the
# text of d8f2263c, the commit that adds the registration, is a prefix of it.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain"
  "$study/check.sh" "$study/p1a-check.sh" "$study/p2/check.sh" "$study/s2set/check.sh"
  "$study/weakest/Weakest" ":(glob)$study/weakest/*.lean" "$study/weakest/lakefile.toml"
  "$study/weakest/lake-manifest.json" "$study/weakest/lean-toolchain" "$study/weakest/check.sh"
  "$study/location/Location" ":(glob)$study/location/*.lean" "$study/location/lakefile.toml"
  "$study/location/lake-manifest.json" "$study/location/lean-toolchain"
  "$study/location/check.sh" "$study/compose")
compose_docs=("$study/PREREG-COMPOSE.md" "$study/PREREG-COMPOSE-AMEND.md" "$study/README-COMPOSE.md")
if ! git -C "$root" diff --quiet 79262564 -- "${inputs[@]}" "${compose_docs[@]}"; then
  echo "compose/, its inputs or its documents differ from 79262564" >&2; exit 1
fi
if ! git -C "$root" diff --quiet 22c8c788 -- "$study/PREREG-COMPOSE2.md"; then
  echo "the registration differs from 22c8c788" >&2; exit 1
fi
reg_now=$(cat "$root/$study/PREREG-COMPOSE2.md")
reg_first=$(git -C "$root" show "d8f2263c:$study/PREREG-COMPOSE2.md")
[ "${reg_now:0:${#reg_first}}" = "$reg_first" ] ||
  { echo "the registration's text at d8f2263c is not a prefix of the pinned file" >&2; exit 1; }
echo "3. compose/, the inputs its check pins, PREREG-COMPOSE.md, PREREG-COMPOSE-AMEND.md and"
echo "   README-COMPOSE.md unchanged against 79262564; PREREG-COMPOSE2.md unchanged against"
echo "   22c8c788, and its d8f2263c text a prefix of it"

# 4. No untracked file among the inputs this study depends on, the registration files, or in
# compose2/ itself. A failure here is recorded, reported, and makes the script exit nonzero after
# the remaining steps.
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" "${compose_docs[@]}" \
  "$study/PREREG-COMPOSE2.md" "$study/compose2" || true)
if [ -z "$extra" ]; then
  echo "4. no untracked file among this study's inputs, the registration files or in compose2/"
else
  echo "4. FAILED: untracked files among this study's inputs or in compose2/ ($(wc -l <<<"$extra")):"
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
echo "5. build: Compose2 built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence|Weakest|Location|Compose)\.' "$log"; then
  echo "note: parent, Weakest, Location or Compose research modules were rebuilt (allowed, reported)"
fi

# 6. Axioms of every theorem; the registered names; the list against the declarations; the
# non-equivalence guard.
axioms=$(lake env lean Axioms.lean)
echo "$axioms" | tail -n 3
total=$(grep -c '^#print axioms' Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count "$total" <<<"$axioms" | tail -n 1
ns=EvidenceContracts.Compose2
mutants="Mnaive MLdecl Mimage MlipImage MnaiveRange Mendpoint Mwide MsepDrop Mcond MrunImage Mobs
  MobsKeep MkindMax MsmpAsExh MexhAsSmp MestAsExh MsensAny MadmitAny"
registered=$( {
  echo issue2_eq issue2_agrees_bound issue2_reading_table issue2_sound_by_kind
  for kf in P O S E; do for kg in P O S E; do echo "cell2_${kf}_$kg"; done; done
  for c in COMPOK STEP RANGE LIPRANGE SCOPEX NONMONO MONO SCOPECOND; do echo "fix2_$c"; done
  for s in proven declared measured absent; do echo "sens2_$s"; done
  for c in STAGECOND FUSE RUNCOVER CANCEL SAMPF; do echo "fix2_$c"; done
  echo fix2_CANCELS truth_CANCELS
  echo msmp2_differs msmp2_agrees_off_sampled msmpAsObs_equiv_issue
  echo issuePP2_sound measComp2_sound_under observed_never_derived2 kind_no_promotion2
  echo scope_inter_sound2 whole_ref_some_premise2 admitQ2_eq_on_bound admit_nothing_refused
  echo cell4_carry
  for m in $mutants; do echo "kill2_$m"; done
  echo rival_lower_table rival_lower_CANCELS rival_refused_table rival_refused_fixtures
  echo rival_untag_table rival_untag_sens rivals_tier23 tier4_table
  echo rexhAsSmp_tier1 rexhAsSmp_loses_tier4
  echo inst_sep_attained inst_fuse_conditional
} | tr ' ' '\n' | sed '/^$/d' | awk -v ns="$ns" '{print ns "." $1}' | sort)
nreg=$(wc -l <<<"$registered")
[ "$nreg" -eq 81 ] || { echo "the registered list has $nreg names, not 81" >&2; exit 1; }
[ "$(uniq -d <<<"$registered")" = "" ] || { echo "a registered name is repeated" >&2; exit 1; }
nkill=$(grep -c "^$ns\.kill2_" <<<"$registered")
[ "$nkill" -eq 18 ] || { echo "the registered list has $nkill kill theorems, not 18" >&2; exit 1; }
listed_reg=$(sed -n '/^-- Registered$/,/^-- Helpers$/p' Axioms.lean |
  grep '^#print axioms' | awk '{print $3}' | sort)
[ "$listed_reg" = "$registered" ] || {
  echo "Axioms.lean's registered section differs from the registered names:" >&2
  diff <(echo "$listed_reg") <(echo "$registered") >&2 || true
  exit 1
}
listed=$(grep '^#print axioms' Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' Compose2/*.lean | awk -v ns="$ns" '{print ns "." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
if grep -hE '^\s*(private|protected|noncomputable|instance|lemma|theorem) ' Compose2/*.lean |
    grep -vE '^theorem '; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
missing=$(comm -23 <(echo "$registered") <(echo "$declared"))
[ -z "$missing" ] || { echo "registered names not declared: $missing" >&2; exit 1; }
# Non-equivalence guard: the statement of each kill theorem (from its `theorem` line to the line
# that closes it with `:= by`) names `issue2` or `admitQ2`, and the mutant it kills.
for m in $mutants; do
  stmt=$(awk -v t="kill2_$m" '$1 == "theorem" && $2 == t {on = 1} on {print} on && /:= by/ {exit}' \
    Compose2/*.lean)
  [ -n "$stmt" ] || { echo "kill2_$m: no statement found" >&2; exit 1; }
  grep -qwE 'issue2|admitQ2' <<<"$stmt" ||
    { echo "kill2_$m: the statement names neither issue2 nor admitQ2" >&2; exit 1; }
  grep -qw -- "${m}2" <<<"$stmt" ||
    { echo "kill2_$m: the statement does not name the mutant ${m}2" >&2; exit 1; }
done
nhelp=$(sed -n '/^-- Helpers$/,/^-- Post hoc$/p' Axioms.lean | grep -c '^#print axioms')
posthoc=$(sed -n '/^-- Post hoc$/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}')
echo "6. axioms: $total theorems within the standard axioms; the 81 registered names (18 mutant"
echo "   kills) all declared; each kill statement names the rule and its mutant; $nhelp helper"
echo "   lemmas and $(wc -l <<<"$posthoc") post-hoc theorems beyond them:" $posthoc

# 7. Negative control: a forged proof of a false statement (SAMPF's `issue2` claim, read as a bound,
# is false), on a temporary file outside the tree. The exact report line is required, so a file
# that failed to import cannot pass.
neg="$neg_dir/Neg.lean"
printf '%s\n' 'import Compose2' \
  'open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose EvidenceContracts.Compose2' \
  'theorem forged_compose2 : (issue2 cmf cmg pfSF pgP snP).map (holdsB (comp cfI cgI) cM) = some true := by' \
  "  $kw" '#print axioms forged_compose2' >"$neg"
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_compose2' depends on axioms: \[(.*, )?$kwax(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no $kwax report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "7. negative control: the forged proof is reported with $kwax and rejected"

# 8. COMPOSE's check, once, as committed (held unchanged by step 3); it runs Location's check,
# which runs Weakest's and the parent study's four checks.
if out=$(bash ../compose/check.sh 2>&1); then
  echo "8. ../compose/check.sh: passed"
  grep -E '^(6\.|8\.)' <<<"$out" | sed 's/^/   /'
  echo "   $(tail -n 1 <<<"$out")"
else
  echo "8. ../compose/check.sh: FAILED; its last lines:" >&2
  tail -n 8 <<<"$out" >&2
  echo "Compose2 check: COMPOSE's check failed" >&2; exit 1
fi
if [ -n "$failed" ]; then
  echo "Compose2 check: FAILED at $failed; every other step passed" >&2; exit 1
fi
echo "Compose2 check: all passed"

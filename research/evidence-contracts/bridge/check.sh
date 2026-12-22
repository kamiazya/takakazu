#!/usr/bin/env bash
# Bridge (PREREG-BRIDGE.md, its "Review response" section included): checks the source bans of
# bridge/, that the product is the pinned one, that compose2/, compose/, location/, weakest/, the
# parent package's inputs and the earlier studies' registrations and results are unchanged against
# 1bb40919, that the registration is pinned, that no file among them or in bridge/ is untracked,
# builds Bridge (every cell, fixture, mutant kill, rival table and vacuity theorem is checked at
# elaboration), that no product module was compiled, the axioms of every theorem, that the
# registered names are exactly the 115 of the registration with its review response and that
# Axioms.lean lists exactly the theorems declared, the guard on every kill theorem, the axiom
# negative control on a temporary file outside the tree, and then runs ../compose2/check.sh once
# (which runs ../compose/check.sh and everything below it). Exits nonzero on any failure. Step 4
# records its failure and the later steps still run, so that one run reports every step; the
# script then exits nonzero. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts
failed=""
# The word for an unfinished proof, and the axiom it adds, are assembled here so that no file of
# this study spells them.
kw="sor""ry"
kwax="${kw}Ax"

# 1. Bans in every Lean file of bridge/ (comments and docstrings included).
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

# 3. What this study's result depends on is unchanged against 1bb40919, the commit at which
# COMPOSE2 is complete: every file of compose2/, compose/, location/ and weakest/, the parent
# package's Lean inputs and checks, and the registrations, amendments and results of LOCATION,
# COMPOSE and COMPOSE2. PREREG-BRIDGE.md against 1ca8eda4, the commit that completes its review
# response; the text of f306b366, the commit that adds the registration, is a prefix of it.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain"
  "$study/check.sh" "$study/p1a-check.sh" "$study/p2/check.sh" "$study/s2set/check.sh"
  "$study/weakest" "$study/location" "$study/compose" "$study/compose2")
docs=("$study/PREREG-LOCATION.md" "$study/PREREG-LOCATION-AMEND.md" "$study/README-LOCATION.md"
  "$study/PREREG-COMPOSE.md" "$study/PREREG-COMPOSE-AMEND.md" "$study/README-COMPOSE.md"
  "$study/PREREG-COMPOSE2.md" "$study/README-COMPOSE2.md")
if ! git -C "$root" diff --quiet 1bb40919 -- "${inputs[@]}" "${docs[@]}"; then
  echo "an input of this study or an earlier study's document differs from 1bb40919" >&2; exit 1
fi
if ! git -C "$root" diff --quiet 1ca8eda4 -- "$study/PREREG-BRIDGE.md"; then
  echo "the registration differs from 1ca8eda4" >&2; exit 1
fi
reg_now=$(cat "$root/$study/PREREG-BRIDGE.md")
reg_first=$(git -C "$root" show "f306b366:$study/PREREG-BRIDGE.md")
[ "${reg_now:0:${#reg_first}}" = "$reg_first" ] ||
  { echo "the registration's text at f306b366 is not a prefix of the pinned file" >&2; exit 1; }
grep -q '^## Review response (registered before any build)$' "$root/$study/PREREG-BRIDGE.md" ||
  { echo "the pinned registration has no review response section" >&2; exit 1; }
echo "3. compose2/, compose/, location/, weakest/, the parent's inputs and the LOCATION, COMPOSE"
echo "   and COMPOSE2 documents unchanged against 1bb40919; PREREG-BRIDGE.md unchanged against"
echo "   1ca8eda4, and its f306b366 text a prefix of it"

# 4. No untracked file among the inputs this study depends on, the registration, or in bridge/
# itself. A failure here is recorded, reported, and makes the script exit nonzero after the
# remaining steps.
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" "${docs[@]}" \
  "$study/PREREG-BRIDGE.md" "$study/bridge" || true)
if [ -z "$extra" ]; then
  echo "4. no untracked file among this study's inputs, the registration files or in bridge/"
else
  echo "4. FAILED: untracked files among this study's inputs or in bridge/ ($(wc -l <<<"$extra")):"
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
echo "5. build: Bridge built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence|Weakest|Location|Compose|Compose2)\.' "$log"; then
  echo "note: parent, Weakest, Location, Compose or Compose2 research modules were rebuilt (allowed, reported)"
fi

# 6. Axioms of every theorem; the registered names; the list against the declarations; the guard
# on every kill theorem.
axioms=$(lake env lean Axioms.lean)
echo "$axioms" | tail -n 3
total=$(grep -c '^#print axioms' Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count "$total" <<<"$axioms" | tail -n 1
ns=EvidenceContracts.Bridge
mutants="MdeclD MsumAsStages MnormAsByte MsemAsByte MnoIdent MtransferRaw MoneSide MadmitNoCond
  MreqSummary MknownNoneSkip"
registered=$( {
  echo issueB_cond_inter issueB_cond_sub bridge_eq_compose pieces_gate missing_refused
  echo proofAll_pieces toPart_bound_L1 toPart_bound_L2 toPart_bound_L3 bridge_sound
  echo L0_unsound_any_summary2 condsOf_chain_L1_L2 condsOf_chain_L2_L3 L2_all_iff_L1
  echo cx_missing cx_summary cx_norm
  for f in BOTHGPU SILENTG MISSG PARTIAL NORMG TRANSF; do
    for l in L0 L1 L2 L3; do echo "cellB_${f}_$l"; done
    echo "truthB_$f"
  done
  echo transfer_fixture2
  echo refute_elsewhere_uninformative known2_blocks_agreeing known2_skip_disagree
  echo chain_known1_known2 chain_known2_tblind summaryOnly_twin_ref admitQB_needs_req_stages
  echo admitQB_in_cond admitQB_sound
  for c in RIN RNONDEP ROUT ROUTAG GROUT RSUMF RSUMT; do
    for r in TBlind Known1 Known2 KnownCond; do echo "cellR_${c}_$r"; done
    echo "truthR_$c"
  done
  echo req_summary_refused knownCond_not_monotone
  echo rival_decl_table rival_union_table rivals_tier2 tier3_missing tier4_admits
  echo adm_chain_L1_L2 adm_chain_L2_L3 strict_adm
  for m in $mutants; do echo "killB_$m"; done
  echo inst_transfer inst_L2_wider inst_refute_elsewhere
} | tr ' ' '\n' | sed '/^$/d' | awk -v ns="$ns" '{print ns "." $1}' | sort)
nreg=$(wc -l <<<"$registered")
[ "$nreg" -eq 115 ] || { echo "the registered list has $nreg names, not 115" >&2; exit 1; }
[ "$(uniq -d <<<"$registered")" = "" ] || { echo "a registered name is repeated" >&2; exit 1; }
nkill=$(grep -c "^$ns\.killB_" <<<"$registered")
[ "$nkill" -eq 10 ] || { echo "the registered list has $nkill kill theorems, not 10" >&2; exit 1; }
listed_reg=$(sed -n '/^-- Registered$/,/^-- Helpers$/p' Axioms.lean |
  grep '^#print axioms' | awk '{print $3}' | sort)
[ "$listed_reg" = "$registered" ] || {
  echo "Axioms.lean's registered section differs from the registered names:" >&2
  diff <(echo "$listed_reg") <(echo "$registered") >&2 || true
  exit 1
}
listed=$(grep '^#print axioms' Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' Bridge/*.lean | awk -v ns="$ns" '{print ns "." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
if grep -hE '^\s*(private|protected|noncomputable|instance|lemma|theorem) ' Bridge/*.lean |
    grep -vE '^theorem '; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
missing=$(comm -23 <(echo "$registered") <(echo "$declared"))
[ -z "$missing" ] || { echo "registered names not declared: $missing" >&2; exit 1; }
# Guard on each kill theorem: its statement (from its `theorem` line to the line that closes it
# with `:= by`) names `issueB` or `admitQB` and the mutant it kills, and states the mutant's
# failure on the control (`tierB … = false` or a false request, `reqTrueB … = false`).
for m in $mutants; do
  stmt=$(awk -v t="killB_$m" '$1 == "theorem" && $2 == t {on = 1} on {print} on && /:= by/ {exit}' \
    Bridge/*.lean)
  [ -n "$stmt" ] || { echo "killB_$m: no statement found" >&2; exit 1; }
  grep -qwE 'issueB|admitQB' <<<"$stmt" ||
    { echo "killB_$m: the statement names neither issueB nor admitQB" >&2; exit 1; }
  grep -qw -- "$m" <<<"$stmt" ||
    { echo "killB_$m: the statement does not name the mutant $m" >&2; exit 1; }
  grep -qE '(tierB|reqTrueB) .*= false' <<<"$(tr '\n' ' ' <<<"$stmt")" ||
    { echo "killB_$m: the statement does not state the mutant's failure" >&2; exit 1; }
done
nhelp=$(sed -n '/^-- Helpers$/,/^-- Post hoc$/p' Axioms.lean | grep -c '^#print axioms')
posthoc=$(sed -n '/^-- Post hoc$/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}')
echo "6. axioms: $total theorems within the standard axioms; the 115 registered names (10 mutant"
echo "   kills) all declared; each kill statement names the rule, its mutant and the mutant's"
echo "   failure; $nhelp helper lemmas and $(wc -l <<<"$posthoc") post-hoc theorems beyond them:" $posthoc

# 7. Negative control: a forged proof of a false statement (SILENTG's L0 composite passes tier 1;
# it does not, `cellB_SILENTG_L0`), on a temporary file outside the tree. The exact report line is
# required, so a file that failed to import cannot pass.
neg="$neg_dir/Neg.lean"
printf '%s\n' 'import Bridge' \
  'open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose EvidenceContracts.Compose2 EvidenceContracts.Bridge' \
  'theorem forged_bridge : tierB (issueB cmf cmg .L0 .L0 pfR gSil snP) = true := by' \
  "  $kw" '#print axioms forged_bridge' >"$neg"
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_bridge' depends on axioms: \[(.*, )?$kwax(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no $kwax report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "7. negative control: the forged proof is reported with $kwax and rejected"

# 8. COMPOSE2's check, once, as committed (held unchanged by step 3); it runs COMPOSE's check,
# which runs Location's, Weakest's and the parent study's four checks.
if out=$(bash ../compose2/check.sh 2>&1); then
  echo "8. ../compose2/check.sh: passed"
  grep -E '^(6\.|8\.)' <<<"$out" | sed 's/^/   /'
  echo "   $(tail -n 1 <<<"$out")"
else
  echo "8. ../compose2/check.sh: FAILED; its last lines:" >&2
  tail -n 8 <<<"$out" >&2
  echo "Bridge check: COMPOSE2's check failed" >&2; exit 1
fi
if [ -n "$failed" ]; then
  echo "Bridge check: FAILED at $failed; every other step passed" >&2; exit 1
fi
echo "Bridge check: all passed"

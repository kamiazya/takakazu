#!/usr/bin/env bash
# Location (PREREG-LOCATION.md as amended by PREREG-LOCATION-AMEND.md, its re-review response
# included): checks the source bans of location/, that the product, the registration, the amendment
# and the parent and Weakest packages are the pinned ones, builds Location (every cell, truth,
# property, mutant kill and vacuity theorem is checked at elaboration), that no product module was
# compiled, the axioms of every theorem, that the registered names are exactly the 156 of the
# amendment's §15 and that Axioms.lean lists exactly the theorems declared, the axiom negative
# control on a temporary file outside the tree, and then runs ../weakest/check.sh once (which runs
# the parent study's four checks). Exits nonzero on any failure. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
root=../../..
study=research/evidence-contracts
# The word for an unfinished proof, and the axiom it adds, are assembled here so that no file of
# this study spells them.
kw="sor""ry"
kwax="${kw}Ax"

# 1. Bans in every Lean file of location/ (comments and docstrings included).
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

# 3. What this study's result depends on is unchanged: the parent package's Lean inputs, the parent
# checks step 8 runs (directly or through ../weakest/check.sh), the Weakest package this one requires
# (its modules, Lake files and check), and PREREG-LOCATION.md, against 5ad2386c, the registration;
# the amendment against b92b3577, the commit that adds its re-review response.
inputs=("$study/EvidenceContracts" "$study/RealizationEvidence" ":(glob)$study/*.lean"
  "$study/lakefile.toml" "$study/lake-manifest.json" "$study/lean-toolchain"
  "$study/check.sh" "$study/p1a-check.sh" "$study/p2/check.sh" "$study/s2set/check.sh"
  "$study/weakest/Weakest" ":(glob)$study/weakest/*.lean" "$study/weakest/lakefile.toml"
  "$study/weakest/lake-manifest.json" "$study/weakest/lean-toolchain" "$study/weakest/check.sh")
if ! git -C "$root" diff --quiet 5ad2386c -- "${inputs[@]}" "$study/PREREG-LOCATION.md"; then
  echo "the registration or the parent and Weakest Lean inputs differ from 5ad2386c" >&2; exit 1
fi
if ! git -C "$root" diff --quiet b92b3577 -- "$study/PREREG-LOCATION-AMEND.md"; then
  echo "the amendment differs from b92b3577" >&2; exit 1
fi
# The registration (PREREG §10 step 3, amendment §14) pins the Lean inputs against bf5df529 as well.
lean_inputs=("${inputs[@]:0:6}" "${inputs[@]:10:5}")
if ! git -C "$root" diff --quiet bf5df529 -- "${lean_inputs[@]}"; then
  echo "the parent and Weakest Lean inputs differ from bf5df529" >&2; exit 1
fi
echo "3. registration, parent and Weakest Lean inputs and checks unchanged against 5ad2386c; Lean inputs"
echo "   also against bf5df529 (registered); amendment unchanged against b92b3577"

# 4. No untracked file among the inputs this study depends on, or in location/ itself.
extra=$(git -C "$root" ls-files --others --exclude-standard -- "${inputs[@]}" "$study/location" || true)
[ -z "$extra" ] || { echo "untracked files among this study's inputs: $extra" >&2; exit 1; }
echo "4. no untracked file among this study's inputs or in location/"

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
echo "5. build: Location built; no product module compiled; product olean hashes unchanged"
if grep -E 'Built (EvidenceContracts|RealizationEvidence|Weakest)\.' "$log"; then
  echo "note: parent or Weakest research modules were rebuilt (allowed, reported)"
fi

# 6. Axioms of every theorem; the registered names; the list against the declarations.
axioms=$(lake env lean Axioms.lean)
echo "$axioms" | tail -n 3
total=$(grep -c '^#print axioms' Axioms.lean)
python3 -I "$root/scripts/check-axioms.py" check --count "$total" <<<"$axioms" | tail -n 1
ns=EvidenceContracts.Location
registered=$( {
  echo app1_sound app2_sound app3_sound dep_maxErr proofAll_app proofAll_sound chain_L1_L2
  echo L2_univ_iff_L1 chain_L2_L3 L0_unsound_any_summary
  echo maxErr_table dep_fixture transfer_fixture proofAll_fixture
  for c in NSILENT SILENTREQ SILENTREQPS NONDEP TRANSFER PROOFALL PROOFONE SUMDIFF; do
    for l in L0 L1 L2 L3; do echo "cell1_${c}_$l"; done
  done
  for c in NSILENT SILENTREQ SILENTREQPS NONDEP TRANSFER PROOFALL PROOFONE SUMDIFF SAMPLED; do
    echo "truth1_$c"
  done
  echo strict_L1_L2 strict_L2_L3 L0_not_imp_L1 L1_not_imp_L0
  echo envSub_not_L1 KENV_loc NSILENT_today
  echo kill_ML2decl kill_ML3decl kill_Msampled kill_Mscope kill_MproofGate kill_MreqConst
  echo byte_imp_norm norm_imp_sem proof_carry_byte proof_carry_norm proof_carry_sem
  echo run_carry_byte run_carry_norm run_carry_sem_faithful carry_both
  echo strict_byte_norm strict_norm_sem run_norm_needs_assumption run_sem_fails
  echo smp_norm_needs_assumption smp_sem_fails digest_not_subject
  for k in proof exh smp; do for r in byte norm sem; do echo "carry_${k}_$r"; done; done
  echo kill_MdupFirst kill_MnormStmt kill_Mdigest kill_MrunSem kill_MrunNorm
  echo KENV_carried
  for w in W0 W5 W1 W2o W2; do echo "refuted_env_irrelevant_$w"; done
  for c in RENC WKLOCP WKLOCT; do for w in W0 W5 W1 W2o W2; do echo "cell3_${c}_$w"; done; done
  echo truth3_RENC truth3_WKLOC
  for c in RSAME RNONDEP RDEP RALL RSUMMARY; do
    for k in Blind KnownL1 KnownL2; do echo "cell3_${c}_$k"; done
  done
  for c in RSAME RNONDEP RDEP RALL RSUMMARY; do echo "truth3_$c"; done
  echo refute_transfer Bloc_KnownL2 Bloc_KnownL1_fails Bindep_Known chain_KnownL1_KnownL2
  echo chain_KnownL2_Blind strict_KnownL1_KnownL2 strict_KnownL2_Blind KnownL2_univ_iff_KnownL1
  echo kill_MnoScope kill_MsummarySkip
  echo inst_L2 inst_L3 inst_proofAll inst_refute_transfer
} | tr ' ' '\n' | sed '/^$/d' | awk -v ns="$ns" '{print ns "." $1}' | sort)
nreg=$(wc -l <<<"$registered")
[ "$nreg" -eq 156 ] || { echo "the registered list has $nreg names, not 156" >&2; exit 1; }
[ "$(uniq -d <<<"$registered")" = "" ] || { echo "a registered name is repeated" >&2; exit 1; }
listed_reg=$(sed -n '/^-- Registered$/,/^-- Registered (re-review)$/p' Axioms.lean |
  grep '^#print axioms' | awk '{print $3}' | sort)
[ "$listed_reg" = "$registered" ] || {
  echo "Axioms.lean's registered section differs from the registered names:" >&2
  diff <(echo "$listed_reg") <(echo "$registered") >&2 || true
  exit 1
}
# The one name the amendment's re-review response registers.
rereg=$(sed -n '/^-- Registered (re-review)$/,/^-- Helpers$/p' Axioms.lean | grep '^#print axioms' |
  awk '{print $3}')
[ "$rereg" = "$ns.summaryOnly_twin" ] || { echo "the re-review section is not summaryOnly_twin" >&2; exit 1; }
listed=$(grep '^#print axioms' Axioms.lean | awk '{print $3}' | sort)
declared=$(grep -h '^theorem ' Location/*.lean | awk -v ns="$ns" '{print ns "." $2}' | sort)
[ "$listed" = "$declared" ] || {
  echo "Axioms.lean's list differs from the theorems declared:" >&2
  diff <(echo "$listed") <(echo "$declared") >&2 || true
  exit 1
}
if grep -hE '^\s*(private|protected|noncomputable|instance|lemma|theorem) ' Location/*.lean |
    grep -vE '^theorem '; then
  echo "a declaration form the lists do not read" >&2; exit 1
fi
missing=$(comm -23 <(echo "$registered") <(echo "$declared"))
[ -z "$missing" ] || { echo "registered names not declared: $missing" >&2; exit 1; }
nhelp=$(sed -n '/^-- Helpers$/,/^-- Post hoc$/p' Axioms.lean | grep -c '^#print axioms')
posthoc=$(sed -n '/^-- Post hoc$/,$p' Axioms.lean | grep '^#print axioms' | awk '{print $3}')
echo "6. axioms: $total theorems within the standard axioms; the 156 registered names and the"
echo "   re-review's summaryOnly_twin all declared; $nhelp helper lemmas and"
echo "   $(wc -l <<<"$posthoc") post-hoc theorems beyond them:" $posthoc

# 7. Negative control: a forged proof of a false request, on a temporary file outside the tree.
# The exact report line is required, so a file that failed to import cannot pass.
neg="$neg_dir/Neg.lean"
printf '%s\n' 'import Location' 'open EvidenceContracts EvidenceContracts.Location' \
  'theorem forged_location : Req.True nsilentReq := by' "  $kw" \
  '#print axioms forged_location' >"$neg"
negout=$(lake env lean "$neg" 2>/dev/null | grep "depends on axioms" || true)
grep -qE "^'forged_location' depends on axioms: \[(.*, )?$kwax(, .*)?\]$" <<<"$negout" ||
  { echo "negative control: no $kwax report for the forged theorem" >&2; exit 1; }
if python3 -I "$root/scripts/check-axioms.py" check --count 1 <<<"$negout" >/dev/null 2>&1; then
  echo "negative control: the forged proof was accepted" >&2; exit 1
fi
echo "7. negative control: the forged proof is reported with $kwax and rejected"

# 8. Weakest's check, once, as committed (held unchanged against 5ad2386c by step 3); it runs the
# parent study's four checks.
if out=$(bash ../weakest/check.sh 2>&1); then
  echo "8. ../weakest/check.sh: passed"
  grep -E '^(6\.|8\.)' <<<"$out" | sed 's/^/   /'
  echo "   $(tail -n 1 <<<"$out")"
else
  echo "8. ../weakest/check.sh: FAILED; its last lines:" >&2
  tail -n 8 <<<"$out" >&2
  echo "Location check: Weakest's check failed" >&2; exit 1
fi
echo "Location check: all passed"

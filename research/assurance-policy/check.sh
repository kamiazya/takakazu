#!/usr/bin/env bash
# The assurance-policy trial, in the order of PREREGISTRATION.md (section 8, Amendments 0-3).
#
#   T_WORKTREE=<worktree of the library at T> SCRATCH=<scratch dir> LEAN_NUM_THREADS=1 ./check.sh
#
# T_WORKTREE must be checked out at T (f6dfa9c, Amendment 2) and clean; it is linked here as `t`,
# the path dependency of lakefile.toml. SCRATCH holds the chunks of the grid while they are
# compared (deleted once compared) and the scratch copies of the axiom controls.
# The log is written to results/check-<commit>.log; the step outputs to results/.
set -u
cd "$(dirname "$0")"
PKG=$(pwd)
T_COMMIT=f6dfa9cea42aee6228ea9835e89c692baf9d3eb0
T_TREE=03fd883e331cf04efce00e08d2559e7ceba5306f
B0=04d801f
ORACLE_SHA=600973868ca83f064d8fa7d5168dd3e6044913a2fb50d01571865642f6d13175
T_WORKTREE=${T_WORKTREE:?set T_WORKTREE to a worktree at T}
SCRATCH=${SCRATCH:?set SCRATCH to a scratch directory}
WORKERS=${WORKERS:-4}
COMMIT=$(git rev-parse --short HEAD)
R=results
mkdir -p "$R" "$SCRATCH"
LOG="$R/check-$COMMIT.log"
exec > >(tee "$LOG") 2>&1

step() { printf '\n==== %s (%s)\n' "$1" "$(date -u +%H:%M:%S)"; }
INCOMPLETE=()

step "0. revisions and tools"
echo "trial HEAD: $(git rev-parse HEAD) (working tree: $(git status --porcelain . | wc -l) changed or new paths under research/assurance-policy)"
echo "T worktree HEAD: $(git -C "$T_WORKTREE" rev-parse HEAD) tree $(git -C "$T_WORKTREE" rev-parse 'HEAD^{tree}')"
if [ "$(git -C "$T_WORKTREE" rev-parse HEAD)" != "$T_COMMIT" ] || \
   [ "$(git -C "$T_WORKTREE" rev-parse 'HEAD^{tree}')" != "$T_TREE" ] || \
   [ -n "$(git -C "$T_WORKTREE" status --porcelain --untracked-files=no)" ]; then
  echo "T worktree is not T, or not clean: stop"; exit 1
fi
ln -sfn "$T_WORKTREE" t
lean --version; lake --version; python3 --version

step "1. oracle: hash, tamper control, self-test"
hash_ok() { [ "$(sha256sum "$1" | cut -d' ' -f1)" = "$ORACLE_SHA" ]; }
cp oracle/policy_oracle.py "$SCRATCH/tampered_oracle.py"
python3 -I -c "
import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[100]^=1; open(p,'wb').write(bytes(b))" \
  "$SCRATCH/tampered_oracle.py"
if hash_ok "$SCRATCH/tampered_oracle.py"; then
  echo "tamper control: NOT flagged (the changed copy passes the hash check)"; INCOMPLETE+=("tamper")
else
  echo "tamper control: flagged (the copy with byte 100 changed fails the hash check; its self-test is not run)"
fi
rm -f "$SCRATCH/tampered_oracle.py"
if hash_ok oracle/policy_oracle.py; then
  echo "oracle sha256 $ORACLE_SHA: matches Amendment 1"
  python3 -I oracle/policy_oracle.py selftest || { echo "oracle self-test FAILED"; INCOMPLETE+=("selftest"); }
else
  echo "oracle hash DIFFERS from Amendment 1"; INCOMPLETE+=("oracle-hash")
fi

step "2. build the library at T and the trial package"
(cd "$T_WORKTREE" && lake build 2>&1 | grep -E '^(error|Build)')
lake build PlanV0 Theorems Harness.Grid 2>&1 | grep -E '^(error|Build)|error:'

step "3. mutants and the elaboration table (before any grid cell)"
python3 -I tools/mutate.py > "$R/mutants.txt"
grep -E '^(zero copy|M[0-9]+:|summary)' "$R/mutants.txt"
: > "$R/elaboration.txt"
ELABORATED=()
for m in Copy.Path $(seq -f 'Mutants.M%g' 1 14); do
  f="${m//.//}.lean"
  if [ ! -f "$f" ]; then res="not applied"
  elif [ "$m" != Copy.Path ] && grep -q "^M${m#Mutants.M}: invalid" "$R/mutants.txt"; then res="invalid"
  elif lake build "$m" > "$SCRATCH/elab.out" 2>&1; then res="elaborates"; ELABORATED+=("$m")
  else res="not elaborated"; grep -E 'error' "$SCRATCH/elab.out" | head -5 >> "$R/elaboration.txt"
  fi
  printf '%-12s %s %s\n' "$m" "$( [ -f "$f" ] && sha256sum "$f" | cut -c1-16)" "$res" | tee -a "$R/elaboration.txt"
done

step "4. reference check and dependency check"
: > "$R/references.txt"
for m in "${ELABORATED[@]}"; do
  lake env lean --run tools/Inspect.lean refs "$m" >> "$R/references.txt" 2>&1 || echo "$m: reference check failed" >> "$R/references.txt"
done
grep -E 'reference check' "$R/references.txt"
DEPS_OK=0
if lake env lean --run tools/Inspect.lean deps Theorems AssurancePolicyTrial.Plan.checkUnder_strict \
    Evidentc.Realization.Plan.policyRequirements_strict | tee "$R/dependency.txt"; then DEPS_OK=1; fi

step "5. axiom report and axiom controls"
MODS="Evidentc.Realization.Plan Evidentc.Realization.Select Evidentc.Realization.SelectControls
  Evidentc.Realization.Offer Evidentc.Realization.Feasible Evidentc.Realization.Examples
  Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
  Evidentc.Realization.Negative Evidentc.Realization.SelectChecks Evidentc.Realization.Adopted
  Evidentc.Realization.PolicyExamples PlanV0 Theorems Harness.Path Harness.Fixture Harness.Cases
  Harness.Grid Guards"
lake env lean --run tools/Inspect.lean axioms $MODS > "$R/axioms.txt" 2>&1
echo "axiom report exit status $?"; tail -1 "$R/axioms.txt"
grep -E 'checkUnder_strict:' "$R/axioms.txt"
control() {  # $1 = sorry | axiom
  local dir="$SCRATCH/control-$1"
  rm -rf "${dir:?}"; mkdir -p "$dir/src" "$dir/lib"
  git -C "$T_WORKTREE" archive "$T_COMMIT" | tar -x -C "$dir/src"
  python3 -I - "$dir/src/Evidentc/Realization/Plan.lean" "$1" <<'EOF'
import sys
p, kind = sys.argv[1], sys.argv[2]
s = open(p).read()
old = """      (p.requirements req l b code).map fun r => { toRequirement := r } := by
  unfold Plan.policyRequirements
  rw [Request.strict_request]
  simp [Plan.requirements, Request.strict, List.map_map, Function.comp_def]
"""
assert s.count(old) == 1, "proof of Plan.policyRequirements_strict not found"
if kind == "sorry":
    new = "      (p.requirements req l b code).map fun r => { toRequirement := r } := by\n  sorry\n"
    s = s.replace(old, new)
else:
    new = ("      (p.requirements req l b code).map fun r => { toRequirement := r } :=\n"
           "  trialControlAxiom.elim\n")
    s = s.replace(old, new)
    s = s.replace("theorem Plan.policyRequirements_strict",
                  "axiom trialControlAxiom : False\n\ntheorem Plan.policyRequirements_strict", 1)
open(p, "w").write(s)
EOF
  # Lean resolves a module prefix to one search path entry, so the scratch copy holds every
  # olean of the library at T, and Plan's is replaced by the one compiled from the changed source.
  cp -a "$T_WORKTREE/.lake/build/lib/lean/." "$dir/lib/"
  rm -f "$dir/lib/Evidentc/Realization/Plan.olean" "$dir/lib/Evidentc/Realization/Plan.ilean"
  local LP="$dir/lib:$T_WORKTREE/std/.lake/build/lib/lean"
  (cd "$dir/src" && LEAN_PATH="$LP" lean -o "$dir/lib/Evidentc/Realization/Plan.olean" Evidentc/Realization/Plan.lean 2>&1 | grep -E 'error|sorry' | head -3)
  LEAN_PATH="$LP" lean -o "$dir/lib/PlanV0.olean" PlanV0.lean
  LEAN_PATH="$LP" lean -o "$dir/lib/Theorems.olean" Theorems.lean
  LEAN_PATH="$LP" lean --run tools/Inspect.lean axiomsOf Theorems AssurancePolicyTrial.Plan.checkUnder_strict
  rm -rf "${dir:?}"
}
if [ "$DEPS_OK" = 1 ]; then
  out=$(control sorry); echo "$out"
  if echo "$out" | grep -q 'checkUnder_strict:.*sorryAx'; then echo "extra-axiom control: flagged (sorryAx)"
  else echo "extra-axiom control: NOT flagged"; INCOMPLETE+=("sorry-control"); fi
  out=$(control axiom); echo "$out"
  if echo "$out" | grep -q 'checkUnder_strict:.*trialControlAxiom'; then echo "declared-axiom control: flagged (trialControlAxiom)"
  else echo "declared-axiom control: NOT flagged"; INCOMPLETE+=("axiom-control"); fi
else
  echo "dependency not found: both axiom controls not run, reported as not met"; INCOMPLETE+=("dependency")
fi

step "6. P1b statement diff, B0 against T"
python3 -I tools/statements.py "$T_WORKTREE" "$B0" "$T_COMMIT" > "$R/statements.txt"; echo "exit status $?"
grep -E '^(==|total|P1b|  changed|  CHANGED)' "$R/statements.txt"

step "7. guards and twins"
if lake build Guards 2>&1 | grep -E '^(error|Build)|error:'; then :; fi
: > "$R/twins.txt"
for f in Twins/*.lean; do
  if lake env lean "$f" > "$SCRATCH/twin.out" 2>&1; then r="ELABORATES (twin not failing)"
  elif grep -q 'did not evaluate to `true`' "$SCRATCH/twin.out"; then r="fails (guard)"
  else r="fails (other error)"; fi
  echo "$(basename "$f" .lean): $r" | tee -a "$R/twins.txt"
done
python3 -I - "$R/twins.txt" <<'EOF'
import sys
res = dict(l.strip().split(": ", 1) for l in open(sys.argv[1]))
groups = {"P2c": ["E3", "E4", "E6"], "P3c": ["E11", "E12"], "P4c": ["E3", "E6", "E11"],
          "P5c": ["E7", "E9"], "P6c": ["E8", "E10", "E12", "E13"], "oracle cases": ["E1", "E2", "E5"],
          "limits": ["L2", "L3", "L4", "L5", "L6"]}
src = open("Guards.lean").read()
for g, cs in groups.items():
    guards = sum(1 for c in cs if ("#guard %s " % c.lower()) in src or ("#guard %s\n" % c.lower()) in src)
    failing = sum(1 for c in cs if res.get(c) == "fails (guard)")
    print("%s: guards %d, failing twins %d: %s" % (g, guards, failing, "equal" if guards == failing == len(cs) else "NOT EQUAL"))
EOF

step "8. build the grid harness for the product, the zero copy and each elaborated mutant"
EXES=(grid-product)
for m in "${ELABORATED[@]}"; do
  if [ "$m" = Copy.Path ]; then EXES+=(grid-zero); else EXES+=("grid-${m#Mutants.}"); fi
done
for e in "${EXES[@]}"; do
  lake build "$e" 2>&1 | grep -E '^(error|Build)|error:' | sed "s/^/$e: /"
done
for e in "${EXES[@]}"; do
  echo "$e cases: $(.lake/build/bin/$e cases | tr '\n' ' ')"
done

step "9. product and zero copy: every cell of the grid and of the subset"
if [[ " ${EXES[*]} " == *" grid-zero "* ]]; then
  python3 -I tools/compare.py grid --exe .lake/build/bin/grid-product --exe2 .lake/build/bin/grid-zero \
    --workers $((WORKERS / 2)) --scratch "$SCRATCH" --out "$R/grid-product-zero.json"
  python3 -I tools/compare.py subset --exe .lake/build/bin/grid-zero --out "$R/subset-zero.json"
else
  echo "the zero copy did not elaborate: every mutant row is incomplete"; INCOMPLETE+=("zero")
  python3 -I tools/compare.py grid --exe .lake/build/bin/grid-product --workers "$WORKERS" \
    --scratch "$SCRATCH" --out "$R/grid-product-zero.json"
fi
python3 -I tools/compare.py subset --exe .lake/build/bin/grid-product --out "$R/subset-product.json"

step "10. mutants: the grid until the first failing registered check, then the subset"
declare -A MUST=([M1]=P0,P2 [M2]=P0,P3 [M3]=P0,P3 [M4]=P0,P2,P3 [M5]=P0,P2,P4 [M6]=P0,P4
  [M7]=P0,P4 [M8]=P0,P6 [M9]=P0,P6 [M10]=P0,P5 [M11]=P0,P5 [M12]=P1 [M13]=P3,P4 [M14]=P0,P3)
for k in $(seq 1 14); do
  e=grid-M$k
  if [[ " ${EXES[*]} " != *" $e "* ]]; then echo "M$k: not elaborated or invalid, not run"; continue; fi
  echo "M$k must fail: ${MUST[M$k]}"
  python3 -I tools/compare.py grid --exe ".lake/build/bin/$e" --workers "$WORKERS" --scratch "$SCRATCH" \
    --stop-on "${MUST[M$k]}" --out "$R/grid-M$k.json"
  python3 -I tools/compare.py subset --exe ".lake/build/bin/$e" --out "$R/subset-M$k.json"
done

step "done"
echo "incomplete rows: ${INCOMPLETE[*]:-none}"

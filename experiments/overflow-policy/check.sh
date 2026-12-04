#!/usr/bin/env bash
# Run the checks of the overflow-policy experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs (every Lean process under
# a bound of 4 GiB of virtual memory), the negative control of the policy lowerings (three
# mutated programs, the overflow check of u32_checked_add dropped without a bound, the i32
# saturating sum with the unsigned overflow test, and the checked sum that the lowering
# checkedWith builds with the bound test of fits written with <= in place of <, must each pass the IR check and be refuted on known arguments by evaluation in the
# kernel, where the theorems of OverflowPolicy prove the programs right), axioms of the theorems
# (none may trust Lean.ofReduceBool), code generation (rust, wesl, vectors, manifest; `generate
# vectors` fails unless every program equals its policy on every vector), the static cost of the
# emitted functions against the committed cost.json (scripts/cost-check.py, with its negative
# control), rustc on the emitted Rust and naga on the emitted WESL (through the shared checker),
# the vectors against a Python implementation of the policies, and the emitted Rust functions
# against the vectors and the Rust standard library on 2^24 argument pairs.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-overflow-policy.sh (records/overflow-policy.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/overflow-policy/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of ulimit -v below. Two arenas keep
# the reservation within the bound without limiting the threads.
export MALLOC_ARENA_MAX=2

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

# rustc and naga are required too; the self-test of the shared checker, the first step,
# fails with exit code 127 if either is missing.
for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

# The memory bound of every Lean process that builds this package: 4 GiB of virtual memory
# (ulimit -v, in KiB).
mem_kib=4194304
step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "the known arguments have teeth: three mutated programs pass the check and are refuted on them"
cat > out/teeth-mutants.lean <<'LEAN'
import OverflowPolicy
open Evidentc Evidentc.Ir OverflowPolicy

/-- Arguments on which the policies differ: u32 overflow, i32 overflow in both directions,
and none. -/
def known : List (BitVec 32 × BitVec 32) :=
  [(0xFFFFFFFF, 1), (0x7FFFFFFF, 1), (0x80000000, 0xFFFFFFFF), (1, 2)]

/-- The overflow check of the checked sum dropped without a bound: `[a + b, 1]`. -/
def dropped : ArrayProgram := arr2 [.add va vb, .lit 1]

/-- The saturating i32 sum with the unsigned overflow test `a + b < a` in place of the signed
one. -/
def unsignedTest : Program :=
  prog2 (.select .lt (.add va vb) va (.add (.shr va 31) (.lit 0x7FFFFFFF)) (.add va vb))

/-- The bound test of `fits` with `<=` in place of `<`. -/
def fitsLe (x y : Expr) : Bool := decide (upper x + upper y ≤ 2 ^ 32)

/-- The checked sum of `a & 0xFFFFFFFF` and `b & 1`, built by the lowering `checkedWith` with
the mutated test: the bounds of the operands sum to `2^32`, which `fitsLe` accepts and `fits`
rejects, so the comparison is removed. -/
def offByOne : ArrayProgram := arr2 (checkedWith fitsLe (.and va (.lit 0xFFFFFFFF)) (.and vb (.lit 1)))

example : dropped.checked = true := by rw [dropped, arr2_checked]; decide
example : unsignedTest.checked = true := by rw [unsignedTest, prog2_checked]; decide
example : offByOne.checked = true := by rw [offByOne, arr2_checked]; decide
example : fitsLe (.and va (.lit 0xFFFFFFFF)) (.and vb (.lit 1)) = true := by decide
example : fits (.and va (.lit 0xFFFFFFFF)) (.and vb (.lit 1)) = false := by decide
-- The mutated test removes the comparison, which fits keeps.
example : offByOne = arr2 [.add (.and va (.lit 0xFFFFFFFF)) (.and vb (.lit 1)), .lit 1] := by
  simp only [offByOne, checkedWith, show fitsLe (.and va (.lit 0xFFFFFFFF)) (.and vb (.lit 1)) = true
    by decide, if_true]
example : known.all (fun (a, b) => dropped.eval [a, b] ==
    some (checkedWords ((U32.checkedAdd a.toNat b.toNat).map (BitVec.ofNat 32)))) = false := by
  decide +kernel
example : known.all (fun (a, b) => (unsignedTest.eval [a, b]).map BitVec.toInt ==
    some (I32.saturatingAdd a.toInt b.toInt)) = false := by
  decide +kernel
example : known.all (fun (a, b) => offByOne.eval [a, b] ==
    some (checkedWords ((U32.checkedAdd a.toNat (b.toNat % 2)).map (BitVec.ofNat 32)))) = false := by
  decide +kernel
-- The same statements for the programs of OverflowPolicy are refuted by their theorems
-- (u32CheckedAdd_eval, i32SaturatingAdd_eval, checked_eval), which hold on every argument.
LEAN
if ! (ulimit -v "$mem_kib" && lake env lean out/teeth-mutants.lean) > out/teeth-mutants.log 2>&1; then
  cat out/teeth-mutants.log >&2
  echo "the mutated programs were not all refuted on the known arguments" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms (no proof here may trust Lean.ofReduceBool): $unexpected" >&2
  exit 1
fi
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 51 ]; then
  echo "expected axiom reports for 51 theorems" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/overflow_policy.rs
lake exe generate wesl > out/overflow_policy.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/overflow_policy.rs out/overflow_policy.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/overflow_policy.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/overflow_policy.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "the vectors against a Python implementation of the policies"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the vectors and the Rust standard library"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern overflow_policy=out/liboverflow_policy.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.native out/vectors_cpu.log '^standard library comparison: ([0-9]+) argument pairs, 0 mismatched$'

step "tested claims: the manifest states what the checks above and the record of run-overflow-policy.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_std \
  "the $n vector argument lists" "the $((n + 1)) vector argument lists"

current=""
echo "All overflow-policy checks passed."

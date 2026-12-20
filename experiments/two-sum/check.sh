#!/usr/bin/env bash
# Run the checks of the two-sum experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, the proofs (every Lean process
# under a bound of 3 GiB of resident memory; the negative controls of TwoSum.Controls and
# TwoSum.TwoProd and TwoSum.Dekker are part of them), a negative control of the programs (four
# mutated programs, FastTwoSum with z = s - b, TwoSum with da = a - bp, Dekker's TwoProd with the
# last term al * bh and with the split constant 2049 in place of 4097, must pass the IR check and
# be refuted on known pairs by evaluation in the kernel), axioms of the theorems (none may trust
# Lean.ofReduceBool), code generation (rust, wesl, vectors, manifest), the claim records of the
# manifest against the committed claims.pin (scripts/claims-pin.py; a copy without the refuted
# claim must fail), the static cost of the
# emitted functions against the committed cost.json (scripts/cost-check.py, with its negative
# control), rustc on the emitted Rust and naga on the emitted WESL (through the shared checker),
# the vectors against a Python implementation with exact rational arithmetic (and a changed
# vector that it must reject), the requirement checker (the proven claims met, Dekker's TwoProd on
# its proven range included; the test of the compiled Dekker product, which is tested, unmet when
# proven is required), the emitted Rust against the vectors (bit equality up to NaN,
# scripts/f32_results.rs, with the counts of NaN words and of those with different bits) and
# the exact relations on 2^24 pseudo-random pairs, and a control of that equality (a NaN of
# other bits matches; a NaN word changed to +0, and a +0 word changed to a NaN, each mismatch).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/two-sum/check.sh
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
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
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

# The memory bound of every Lean process that builds this package: resident memory, in KiB
# (scripts/lean-mem.py, which stops the command as soon as one of its processes is over it). The
# bound of virtual memory only stops a runaway allocation between two readings of the resident
# memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build (checks the proofs and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "the known pairs have teeth: four mutated programs pass the check and are refuted on them"
cat > out/teeth-mutants.lean <<'LEAN'
import TwoSum
open Evidentc Evidentc.Ir Evidentc.Binary32 TwoSum

/-- `a + b = s + e` for the value of a program on `(a, b)`, with finite `s` and `e`. -/
def relHolds (p : F32Program) (a b : BitVec 32) : Bool :=
  match p.eval [.inr a, .inr b] with
  | some e => Holds rne e a b
  | none => false

/-- FastTwoSum with `z = s - b` in place of `z = s - a`. -/
def fastWrong : F32Program := { fastProgram with
  decls := [("s", .add (.var "a") (.var "b")), ("z", .sub (.var "s") (.var "b"))] }

/-- TwoSum with `da = a - bp` in place of `da = a - ap`. -/
def twoWrong : F32Program := { twoProgram with
  decls := [("s", .add (.var "a") (.var "b")), ("ap", .sub (.var "s") (.var "b")),
    ("bp", .sub (.var "s") (.var "ap")), ("da", .sub (.var "a") (.var "bp")),
    ("db", .sub (.var "b") (.var "bp"))] }

example : fastWrong.checked = true := by decide
example : twoWrong.checked = true := by decide
-- Both mutants are refuted on the pair (1, 2^-25), where the originals hold (fastTwoSum_exact
-- and twoSum_exact hold on every pair with their hypotheses, which this one meets).
example : relHolds fastWrong 0x3F800000 0x33000000 = false := by decide +kernel
example : relHolds twoWrong 0x3F800000 0x33000000 = false := by decide +kernel
example : relHolds fastProgram 0x3F800000 0x33000000 = true := by decide +kernel
example : relHolds twoProgram 0x3F800000 0x33000000 = true := by decide +kernel

/-- `a · b = p + e` for the value of a program on `(a, b)`, with finite `p` and `e`. -/
def prodHolds (p : F32Program) (a b : BitVec 32) : Bool :=
  match p.eval [.inr a, .inr b] with
  | some e => HoldsProd e a b
  | none => false

/-- Dekker's TwoProd with the last term `al * bh` in place of `al * bl`. -/
def dekkerWrongTerm : F32Program := { dekkerProgram with
  result := .add (.add (.add (.sub (.mul (.var "ah") (.var "bh")) (.var "p"))
    (.mul (.var "ah") (.var "bl"))) (.mul (.var "al") (.var "bh"))) (.mul (.var "al") (.var "bh")) }

/-- Dekker's TwoProd with the split constant `2049 = 2^11 + 1` in place of `4097`: high parts of 13
bits, whose products need 26. -/
def dekkerWrongSplit : F32Program := { dekkerProgram with
  decls := [("ca", .mul (.lit 2049 0) (.var "a")), ("ah", .sub (.var "ca") (.sub (.var "ca") (.var "a"))),
    ("al", .sub (.var "a") (.var "ah")),
    ("cb", .mul (.lit 2049 0) (.var "b")), ("bh", .sub (.var "cb") (.sub (.var "cb") (.var "b"))),
    ("bl", .sub (.var "b") (.var "bh")),
    ("p", .mul (.var "a") (.var "b"))] }

example : dekkerWrongTerm.checked = true := by decide
example : dekkerWrongSplit.checked = true := by decide
-- The mutants are refuted on pairs inside the range of dekker_exact, where the original holds.
example : prodHolds dekkerWrongTerm 0x3F800001 0x3F800001 = false := by decide +kernel
example : prodHolds dekkerProgram 0x3F800001 0x3F800001 = true := by decide +kernel
example : prodHolds dekkerWrongSplit 0x3FCC3AA7 0x3FEE8CE5 = false := by decide +kernel
example : prodHolds dekkerProgram 0x3FCC3AA7 0x3FEE8CE5 = true := by decide +kernel
LEAN
if ! $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/teeth-mutants.lean > out/teeth-mutants.log 2>&1; then
  cat out/teeth-mutants.log >&2
  echo "the mutated programs were not all refuted on the known pairs" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 52 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/two_sum.rs
lake exe generate wesl > out/two_sum.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/two_sum.rs out/two_sum.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The operations are printed in the order of the algorithms, without reassociation.
grep -qF 'let z: f32 = (s) - (a);' out/two_sum.rs || { echo "out/two_sum.rs: no z = s - a" >&2; exit 1; }
grep -qF 'let bp: f32 = (s) - (ap);' out/two_sum.rs || { echo "out/two_sum.rs: no bp = s - ap" >&2; exit 1; }
grep -qF 'return (da) + (db);' out/two_sum.wesl || { echo "out/two_sum.wesl: no da + db" >&2; exit 1; }
grep -qF 'let ca: f32 = (4097.) * (a);' out/two_sum.wesl || { echo "out/two_sum.wesl: no split by 4097" >&2; exit 1; }

step "claims pin: the claim records of the manifest equal the committed claims.pin (scripts/claims-pin.py); a negative control"
pin="$PWD/../../scripts/claims-pin.py"
python3 -I "$pin" verify claims.pin out/manifest.json
# Teeth, on copies. The pin names a manifest by its path, so the control runs in out/claims-pin,
# with a copy of the committed pin and the changed manifest under the same relative path. The
# unchanged copy must pass there, so that the control fails for its change only.
rm -rf out/claims-pin
mkdir -p out/claims-pin/out
cp claims.pin out/claims-pin/claims.pin
cp out/manifest.json out/claims-pin/out/manifest.json
(cd out/claims-pin && python3 -I "$pin" verify claims.pin out/manifest.json) > /dev/null
# The refuted claim removed from the manifest.
python3 -I - out/manifest.json out/claims-pin/out/manifest.json gpu_sum_relation_lavapipe <<'PY'
import json, sys
source, copy, claim = sys.argv[1:]
manifest = json.load(open(source))
kept = [c for c in manifest["claims"] if c["claim"] != claim]
removed = [c for c in manifest["claims"] if c["claim"] == claim]
if [c["status"] for c in removed] != ["refuted"]:
    sys.exit(f"{claim} is not exactly one refuted claim of {source}")
manifest["claims"] = kept
json.dump(manifest, open(copy, "w"))
PY
set +e
(cd out/claims-pin && python3 -I "$pin" verify claims.pin out/manifest.json) > out/claims-pin-refuted-removed.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -qF $'!! refuted record removed: manifest=out/manifest.json\tclaim=gpu_sum_relation_lavapipe' out/claims-pin-refuted-removed.log; then
  cat out/claims-pin-refuted-removed.log >&2
  echo "claims-pin.py did not report the removed refuted record with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "claims-pin.py rejects a manifest without the refuted claim"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/two_sum.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/two_sum.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation with exact rational arithmetic"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+)$'
python3 "$tc" grab "$rec" check_vectors.py.two out/check_vectors.log '^two_sum_exact hypotheses: ([0-9]+) pairs, relation exact on each$'
python3 "$tc" grab "$rec" check_vectors.py.fast out/check_vectors.log '^fast_two_sum_exact hypotheses: ([0-9]+) pairs, relation exact on each$'
python3 "$tc" grab "$rec" check_vectors.py.prod out/check_vectors.log '^two_prod_fma_exact hypotheses: ([0-9]+) pairs, relation exact on each$'
# Teeth: the vectors with the TwoSum error term of the pair (1, 2^-25) (a line
# "1065353216 855638016 ...", whose fifth field is 2^-25) set to 0 must be rejected.
awk '$1 == 1065353216 && $2 == 855638016 { $5 = 0 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed error term" >&2
  exit 1
fi
grep -q '^mismatch: a=0x3f800000 b=0x33000000' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a TwoSum error term set to 0"

step "generate check: the proven claims are met; the test of the compiled Dekker product is not a proof"
lake exe generate check fast_two_sum_exact=proven,two_sum_exact=proven,two_prod_fma_exact=proven,dekker_two_prod_exact=proven,dekker_two_prod_controls=proven,rust_ast_denotes_program=proven,wgsl_ast_denotes_program=proven
set +e
lake exe generate check two_sum_exact=proven,dekker_two_prod_tested=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'dekker_two_prod_tested: required proven, actual tested' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly dekker_two_prod_tested as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: dekker_two_prod_tested unmet (exit code 1), as expected"

step "emitted Rust against the vectors, and the exact relations on pseudo-random pairs"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern two_sum=out/libtwo_sum.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched .*: ([0-9]+) pairs$'
python3 "$tc" grab "$rec" vectors_cpu.rs.random out/vectors_cpu.log '^random pairs: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.two out/vectors_cpu.log '^two_sum_err: ([0-9]+) pairs with the hypotheses of two_sum_exact, 0 relation failures$'
python3 "$tc" grab "$rec" vectors_cpu.rs.fast out/vectors_cpu.log '^fast_two_sum_err: ([0-9]+) pairs with the hypotheses of fast_two_sum_exact, 0 relation failures$'
python3 "$tc" grab "$rec" vectors_cpu.rs.rev_bad out/vectors_cpu.log '^fast_two_sum_err with .*: ([0-9]+) of [0-9]+ pairs fail$'
python3 "$tc" grab "$rec" vectors_cpu.rs.rev out/vectors_cpu.log '^fast_two_sum_err with .*: [0-9]+ of ([0-9]+) pairs fail$'
python3 "$tc" grab "$rec" vectors_cpu.rs.prod out/vectors_cpu.log '^mul_add: ([0-9]+) pairs with the hypotheses of two_prod_fma_exact, 0 relation failures$'
python3 "$tc" grab "$rec" vectors_cpu.rs.unfused out/vectors_cpu.log '^unfused .*: ([0-9]+) of [0-9]+ pairs fail$'
python3 "$tc" grab "$rec" vectors_cpu.rs.dekker out/vectors_cpu.log '^dekker_two_prod_err: ([0-9]+) pairs in the tested domain, 0 relation failures$'
python3 "$tc" grab "$rec" vectors_cpu.rs.words out/vectors_cpu.log '^reference vector words: ([0-9]+) results compared, '
python3 "$tc" grab "$rec" vectors_cpu.rs.nan out/vectors_cpu.log '^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN'
python3 "$tc" grab "$rec" vectors_cpu.rs.nan_differ out/vectors_cpu.log '^reference vector words: .* both NaN \(([0-9]+) of them with different bits\), 0 mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# word of the model changed: a NaN to another NaN (sign and payload changed), which must still
# match, with as many NaN words as before; a NaN to +0, and a +0 to a NaN, which must
# each give exactly one mismatched word. A lowering that turned a NaN into a value or a value
# into a NaN would give the same pairs with the operands exchanged, and the equality is
# symmetric. The runs use no random pairs, so their negative controls of the relations fail and
# the exit code is not read; the line of the compared words is.
nan_field=$(awk '{ for (i = 3; i <= 8; i++) if ($i == 2143289344) { print NR, i; exit } }' out/vectors.txt)
zero_field=$(awk '{ for (i = 3; i <= 8; i++) if ($i == 0) { print NR, i; exit } }' out/vectors.txt)
[ -n "$nan_field" ] && [ -n "$zero_field" ] || { echo "no vector word that is the model's NaN or +0" >&2; exit 1; }
base_nan=$(sed -nE 's/^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" at="$2" value="$3" want="$4"
  # shellcheck disable=SC2086
  set -- $at
  awk -v l="$1" -v f="$2" -v v="$value" 'NR == l { $f = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  ./out/vectors_cpu "out/vectors_$name.txt" 0 > "out/vectors_cpu_$name.log" 2>&1 || true
  grep '^reference vector words: ' "out/vectors_cpu_$name.log"
  grep -qE "^reference vector words: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan "$nan_field" 4290772993 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value "$nan_field" 0 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan "$zero_field" 2143289344 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits matches; a NaN word changed to +0 and a +0 word changed to a NaN each mismatch"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the pairs that vectors_cpu.rs checked must fail.
n=$(sed -n 's/^two_sum_err: \([0-9]*\) pairs.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_relation_random \
  "two_sum_err on the $n pairs" "two_sum_err on the $((n + 1)) pairs"

current=""
echo "All two-sum checks passed."

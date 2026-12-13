#!/usr/bin/env bash
# Run the checks of the exact-rational experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs, the concrete
# instances and negative controls (ExactRational.Controls, decided by the kernel) and the
# generator (Lean core and evidentc, no mathlib, every Lean process under a bound of 3 GiB of
# resident memory); no native_decide; axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem of this package that a proven claim of the manifest
# names must be among them; code generation (rust, wesl, vectors, rational-vectors, manifest;
# `generate vectors` fails unless every result of the two programs equals the limbs of the
# model, and `generate rational-vectors` unless every result of Q.add, Q.mul and Q.div denotes
# the fraction of the model); both sets of vectors against Python's int and fractions module
# (check_vectors.py), with negative controls: a copy of the rational vectors with one more
# line whose result is not reduced, is a negative zero, has a zero limb at the upper end, is
# none where a quotient exists or is a value where the divisor is zero, and a copy of the
# fixed-limb vectors with one wrong limb, must each fail with exactly one mismatch; the static cost of the emitted functions against the
# committed cost.json (scripts/cost-check.py, with its negative control); rustc on the emitted
# Rust and naga on the emitted WESL (through the shared checker); the requirement checker (the
# proven claims met; rational_target_code, which is not proven, unmet); the emitted Rust
# against the vectors and against a reference in u128 on pseudo-random inputs
# (vectors_cpu.rs); and seven mutated copies of the emitted Rust, which must each make
# vectors_cpu.rs fail on the vectors of the changed function only.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The emitted WGSL is validated, not run: there is no GPU run of this experiment.
#
# Usage: bash experiments/exact-rational/check.sh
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

# naga is required too; the self-test of the shared checker fails with exit code 127 if it or
# rustc is missing.
for tool in lake python3 rustc; do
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

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs, the concrete instances and the negative controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
if grep -rn "native_decide" ExactRational ExactRational.lean Main.lean; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# No proof here may trust the compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 122 <<<"$axioms"

step "code generation (rust, wesl, vectors, rational-vectors, manifest)"
lake exe generate rust > out/exact_rational.rs
lake exe generate wesl > out/exact_rational.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate rational-vectors > out/rational_vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/exact_rational.rs out/exact_rational.wesl out/vectors.txt out/rational_vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"
python3 "$tc" set "$rec" rational.count "$(wc -l < out/rational_vectors.txt | tr -d ' ')"
# The functions return arrays of limbs, and a carry is a comparison.
grep -qF -- '-> [u32; 5] {' out/exact_rational.rs || { echo "out/exact_rational.rs: add4 does not return 5 limbs" >&2; exit 1; }
grep -qF 'let c1 = select(0u, 1u, (a0 + b0) < a0);' out/exact_rational.wesl || { echo "out/exact_rational.wesl: no carry of the first limb sum in add4" >&2; exit 1; }
# A quotient by a numerator zero is none, and only then.
grep -q '^q_div .* = none$' out/rational_vectors.txt || { echo "out/rational_vectors.txt: no division by a numerator zero" >&2; exit 1; }
if grep -v '^q_div ' out/rational_vectors.txt | grep -q ' = none$'; then
  echo "out/rational_vectors.txt: a sum or a product is none" >&2
  exit 1
fi

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(ExactRational\.[A-Za-z0-9_.']+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors against Python's int and fractions module (check_vectors.py)"
python3 check_vectors.py out/vectors.txt out/rational_vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" python.fixed out/check_vectors.log "^fixed-limb vectors compared with Python's int: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.fixed.mismatches out/check_vectors.log "^fixed-limb vectors compared with Python's int: [0-9]+, ([0-9]+) mismatches\$"
python3 "$tc" grab "$rec" python.rational out/check_vectors.log "^rational vectors compared with Python's fractions module: ([0-9]+), [0-9]+ mismatches\$"
python3 "$tc" grab "$rec" python.rational.mismatches out/check_vectors.log "^rational vectors compared with Python's fractions module: [0-9]+, ([0-9]+) mismatches\$"

step "negative control: check_vectors.py rejects results that are not canonical, none confused with a value, and a wrong limb of a sum"
# control KIND FIXED RATIONAL: check_vectors.py on the two files must exit with 1 and report
# exactly one mismatch, among the vectors of KIND.
control() {
  local rc
  set +e
  python3 check_vectors.py "$2" "$3" > out/check_vectors_control.log 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -qE "^$1 vectors compared with .*: [0-9]+, 1 mismatches\$" out/check_vectors_control.log; then
    cat out/check_vectors_control.log >&2
    echo "check_vectors.py did not report exactly one mismatch of the $1 vectors (exit code $rc): $4" >&2
    exit 1
  fi
  echo "check_vectors.py: one mismatch of the $1 vectors (exit code 1), as expected: $4"
}
# One more line of the rational vectors, each with a result of the right rational (or of the
# wrong kind) that is not the canonical encoding: 1/2 + 1/2 as 2/2, not in lowest terms;
# 1/2 + (-1/2) as a negative zero; 1/2 + 1/2 with a zero limb at the upper end of the
# denominator; (1/2) / (1/1) as none; and (1/2) / (0/1) as a value.
controls=0
while IFS= read -r line; do
  { cat out/rational_vectors.txt; echo "$line"; } > out/rational_control.txt
  control rational out/vectors.txt out/rational_control.txt "$line"
  controls=$((controls + 1))
done <<'LINES'
q_add +1 u2 +1 u2 = +2 u2
q_add +1 u2 -1 u2 = - u1
q_add +1 u2 +1 u2 = +1 u1,0
q_div +1 u2 +1 u1 = none
q_div +1 u2 + u1 = + u1
LINES
[ "$controls" -eq 5 ] || { echo "expected 5 controls of the rational vectors, ran $controls" >&2; exit 1; }
# The first vector of add4 with its lowest result limb changed.
sed '1s/ = [0-9]* / = 12345 /' out/vectors.txt > out/vectors_wrong.txt
cmp -s out/vectors.txt out/vectors_wrong.txt && { echo "the first vector was not changed" >&2; exit 1; }
control fixed-limb out/vectors_wrong.txt out/rational_vectors.txt "the first vector of add4 with a wrong limb"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/exact_rational.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/exact_rational.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "generate check: the proven claims are met; rational_target_code, which is not proven, is not"
lake exe generate check limb_arithmetic_exact=proven,canonical_representation=proven,integers_exact=proven,model_normal_form=proven,rational_add_mul_exact=proven,rational_div_nonzero=proven,growth_bounds=proven,fixed_limb_programs=proven,lowering_exact_rust=proven,lowering_exact_wesl=proven
set +e
lake exe generate check rational_div_nonzero=proven,rational_target_code=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'rational_target_code: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly rational_target_code as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: rational_target_code unmet (exit code 1), as expected"

step "the emitted Rust against the vectors and against the reference in u128"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exact_rational=out/libexact_rational.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" cpu.vectors out/vectors_cpu.log '^vectors: ([0-9]+) lines, [0-9]+ mismatches$'
python3 "$tc" grab "$rec" cpu.vectors.mismatches out/vectors_cpu.log '^vectors: [0-9]+ lines, ([0-9]+) mismatches$'
python3 "$tc" grab "$rec" cpu.reference out/vectors_cpu.log '^reference comparison: ([0-9]+) argument lists'
python3 "$tc" grab "$rec" cpu.reference.mismatched out/vectors_cpu.log '^reference comparison: .*, ([0-9]+) mismatched$'

step "negative control: seven mutated copies of the emitted Rust, each of one function, fail vectors_cpu.rs on the vectors of that function only"
# mutate NAME FN FROM TO: a copy of the emitted Rust with the fixed text FROM, which must occur
# exactly once in the body of the function FN (from `pub fn FN(` to the closing brace of the
# item), replaced by TO; it must compile and make vectors_cpu exit with 1, with mismatches on
# the vectors of FN and none on the vectors of the other function.
mutants=0
mutate() {
  local name="$1" fn="$2" dir="out/mutants/$1" code
  mkdir -p "$dir"
  python3 - "$fn" "$3" "$4" out/exact_rational.rs "$dir/exact_rational.rs" <<'PY'
import sys
fn, old, new, src, dst = sys.argv[1:]
text = open(src).read()
start = text.find(f"pub fn {fn}(")
if start < 0:
    sys.exit(f"no function {fn}")
end = text.index("\n}\n", start) + 3
body = text[start:end]
if body.count(old) != 1:
    sys.exit(f"the text to mutate occurs {body.count(old)} times in {fn}: {old}")
open(dst, "w").write(text[:start] + body.replace(old, new) + text[end:])
PY
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name exact_rational "$dir/exact_rational.rs" -o "$dir/libexact_rational.rlib"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exact_rational="$dir/libexact_rational.rlib" -o "$dir/vectors_cpu"
  set +e
  "$dir/vectors_cpu" out/vectors.txt > "$dir/log" 2>&1
  code=$?
  set -e
  if [ "$code" != 1 ] || ! grep -q "^function $fn: [0-9]* vectors, [1-9][0-9]* mismatches\$" "$dir/log" \
    || [ "$(grep -c '^function [a-z_0-9]*: [0-9]* vectors, [1-9][0-9]* mismatches$' "$dir/log")" -ne 1 ]; then
    cat "$dir/log" >&2
    echo "mutant $name: exit code $code, expected 1 with mismatches on the vectors of $fn and of no other function" >&2
    exit 1
  fi
  mutants=$((mutants + 1))
  echo "mutant $name: $(grep -m1 "^function $fn:" "$dir/log")"
}
# add4: no carry of the first limb sum.
mutate add-first-carry add4 'let c1 = if a0.wrapping_add(b0) < a0 { 1u32 }' 'let c1 = if a0.wrapping_add(b0) < a0 { 0u32 }'
# add4: no second carry of a limb sum (the carry of adding the carry in), which differs only
# where a limb sum is 2^32 - 1 and a carry comes in.
mutate add-second-carry add4 'if a1.wrapping_add(b1).wrapping_add(c1) < a1.wrapping_add(b1) { 1u32 }' 'if a1.wrapping_add(b1).wrapping_add(c1) < a1.wrapping_add(b1) { 0u32 }'
# add4: no carry of the last limb sum, so the fifth limb misses most overflows.
mutate add-last-carry add4 'let u3 = if a3.wrapping_add(b3) < a3 { 1u32 }' 'let u3 = if a3.wrapping_add(b3) < a3 { 0u32 }'
# mul2: a wrong cross product.
mutate mul-cross-product mul2 'let q0 = a0.wrapping_mul(b1);' 'let q0 = a0.wrapping_mul(b0);'
# mul2: no carry of the sum of the two rows in the second limb.
mutate mul-row-carry-second mul2 'let c1 = if p1.wrapping_add(q0) < p1 { 1u32 }' 'let c1 = if p1.wrapping_add(q0) < p1 { 0u32 }'
# mul2: no carry of the sum of the two rows in the third limb.
mutate mul-row-carry-third mul2 'let d2 = if p2.wrapping_add(q1) < p2 { 1u32 }' 'let d2 = if p2.wrapping_add(q1) < p2 { 0u32 }'
# mul2: a 15-bit shift in the upper word of the product a1 * b1.
mutate mul-high-shift mul2 '(a1 >> 16u32).wrapping_mul(b1 >> 16u32)' '(a1 >> 16u32).wrapping_mul(b1 >> 15u32)'
[ "$mutants" -eq 7 ] || { echo "expected 7 mutants, ran $mutants" >&2; exit 1; }
python3 "$tc" set "$rec" mutants.count "$mutants"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors must fail.
n=$(sed -n 's/^vectors: \([0-9]*\) lines.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equal the vectors on the $n vector argument lists" "equal the vectors on the $((n + 1)) vector argument lists"

current=""
echo "All exact-rational checks passed."

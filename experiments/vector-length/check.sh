#!/usr/bin/env bash
# Run the checks of the vector-length experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own (Lean core only; its #guard tests
# compare Evidentc.Binary32.sqrt with the build machine's sqrtf), the mathlib build cache, the
# proofs (the error bound with mathlib, through experiments/binary32-real), axioms of the
# theorems (none may trust Lean.ofReduceBool), code generation (rust, wesl, vectors,
# sqrt-vectors, manifest), the static cost of the emitted function against the committed
# cost.json (scripts/cost-check.py, with its negative control), rustc on the emitted Rust and
# naga on the emitted WESL (through the shared checker), the Lean vectors against a Python
# implementation with exact rational arithmetic (and a changed vector that it must reject),
# the requirement checker (the proven bound met, the tolerance on the GPU, which is not
# proven, unmet), and the emitted Rust against the Lean vectors, f32::sqrt against the Lean
# square-root vectors (bit equality up to NaN, scripts/f32_results.rs, with the counts of NaN
# results and of those with different bits), and the emitted Rust against the proven bound on
# 2^26 pairs, and a control of that equality (a NaN of other bits passes; a NaN result changed
# to +0, and a +0 result changed to a NaN, each fail with exactly one mismatch).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-length.sh (records/length.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# The generator imports VectorLength.Kernel only (Lean core and evidentc), so building it does
# not compile mathlib's C code; the error bound (VectorLength/Bound.lean) is checked by
# `lake build` with the mathlib cache.
#
# Usage: bash experiments/vector-length/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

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
# Its #guard tests include Evidentc.Binary32.sqrt against the build machine's sqrtf.
(cd ../.. && lake build)

step "lake exe cache get (mathlib build cache)"
# Retry as experiments/binary32-real/check.sh does: the download of the cache tool has failed
# transiently in CI, leaving a broken archive that the next attempt would reuse.
mathlib_cache="${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
for attempt in 1 2 3; do
  if lake exe cache get; then break; fi
  if [ "$attempt" = 3 ]; then echo "lake exe cache get failed 3 times" >&2; exit 1; fi
  rm -f "$mathlib_cache"/leantar-*.tar.gz
  echo "lake exe cache get failed; retrying in $((attempt * 20))s" >&2
  sleep $((attempt * 20))
done

step "lake build (checks the proofs, the error bound included)"
lake build

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 14 <<<"$axioms"

step "code generation (rust, wesl, vectors, sqrt-vectors, manifest)"
lake exe generate rust > out/vector_length.rs
lake exe generate wesl > out/vector_length.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate sqrt-vectors > out/sqrt_vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/vector_length.rs out/vector_length.wesl out/vectors.txt out/sqrt_vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The square root is printed as the method f32::sqrt and the WGSL built-in sqrt.
grep -qF '(((x) * (x)) + ((y) * (y))).sqrt()' out/vector_length.rs \
  || { echo "out/vector_length.rs does not call f32::sqrt on the sum" >&2; exit 1; }
grep -qF 'return sqrt(((x) * (x)) + ((y) * (y)));' out/vector_length.wesl \
  || { echo "out/vector_length.wesl does not call sqrt on the sum" >&2; exit 1; }

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/vector_length.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/vector_length.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation with exact rational arithmetic"
python3 check_vectors.py out/vectors.txt out/sqrt_vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_vectors.py.sqrt out/check_vectors.log '^Lean sqrt vectors equal to .*: ([0-9]+)$'
# Teeth: the square-root vectors with the result of 2.0 (0x40000000, a line "1073741824 z")
# moved up by one unit in the last place must be rejected.
awk '$1 == 1073741824 { $2 = $2 + 1 } { print }' out/sqrt_vectors.txt > out/sqrt_vectors_teeth.txt
cmp -s out/sqrt_vectors.txt out/sqrt_vectors_teeth.txt \
  && { echo "the negative control did not change the square-root vectors" >&2; exit 1; }
if python3 check_vectors.py out/vectors.txt out/sqrt_vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed square root" >&2
  exit 1
fi
grep -q '^sqrt mismatch: x=0x40000000' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a square root one unit in the last place off"

step "generate check: the proven bound is met; the GPU tolerance, which is not proven, is not"
lake exe generate check ir_value=proven,bounded_numeric_error=proven,binary32_sqrt_error=proven
set +e
lake exe generate check bounded_numeric_error=proven,gpu_tolerance_from_wgsl=proven > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'gpu_tolerance_from_wgsl: required proven, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly gpu_tolerance_from_wgsl as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: gpu_tolerance_from_wgsl unmet (exit code 1), as expected"

step "emitted Rust against the Lean vectors, f32::sqrt against the Lean square roots, and the bound"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern vector_length=out/libvector_length.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/sqrt_vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched .*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.sqrt out/vectors_cpu.log '^sqrt vectors matched by f32::sqrt: ([0-9]+)$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs. out/vectors_cpu.log \
  '^(?P<key>bound): (?P<pairs>[0-9]+) pairs, (?P<outside>[0-9]+) outside .*, largest relative error (?P<max_u>[0-9.]+) u$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>reference vectors|sqrt vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# expected result changed: a NaN result to another NaN (sign and payload changed), which must
# pass with as many NaN pairs as before; a NaN result to +0, and a result +0 to a NaN, which
# must each fail with exactly one mismatch. A lowering that turned a NaN into a value or a value
# into a NaN would give the same pairs with the operands exchanged, and the equality is
# symmetric.
nan_line=$(awk '$3 == 2143289344 { print NR; exit }' out/vectors.txt)
zero_line=$(awk '$3 == 0 { print NR; exit }' out/vectors.txt)
[ -n "$nan_line" ] && [ -n "$zero_line" ] || { echo "no vector with a NaN result or a +0 result" >&2; exit 1; }
base_nan=$(sed -n 's/^reference vectors: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" line="$2" value="$3" want_rc="$4" want="$5"
  awk -v l="$line" -v v="$value" 'NR == l { $3 = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  set +e
  ./out/vectors_cpu "out/vectors_$name.txt" out/sqrt_vectors.txt > "out/vectors_cpu_$name.log" 2>&1
  local rc=$?
  set -e
  grep '^reference vectors: ' "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qE "^reference vectors: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan "$nan_line" 4290772993 0 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value "$nan_line" 0 1 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan "$zero_line" 2143289344 1 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits passes; a NaN result changed to +0 and a +0 result changed to a NaN each fail"

step "tested claims: the manifest states what the checks above and the record of run-length.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector pairs" "the $((n + 1)) vector pairs"

current=""
echo "All vector-length checks passed."

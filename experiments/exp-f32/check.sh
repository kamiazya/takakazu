#!/usr/bin/env bash
# Run the checks of the exp-f32 experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own (Lean core only; its #guard tests
# compare Evidentc.Binary32.trunc and toU32 with the build machine's floorf, ceilf and float to
# u32 conversion), the mathlib build cache, the proofs (the error bound with mathlib, through
# experiments/binary32-real), axioms of the theorems (none may trust Lean.ofReduceBool), code
# generation (rust, wesl, vectors, convert-vectors, manifest), the static cost of the emitted
# function against the committed cost.json (scripts/cost-check.py, with its negative control),
# rustc on the emitted Rust and naga on the emitted WESL (through the shared checker), the Lean
# vectors against a Python implementation with exact rational arithmetic and against e^x to 60
# digits (and a changed vector that it must reject), the requirement checker (the proven bound
# met, the tolerance on the GPU, which is not proven, unmet), and the emitted Rust against the
# Lean vectors, f32::trunc and `as u32` against the Lean conversion vectors (f32 results with bit
# equality up to NaN, scripts/f32_results.rs, with the counts of NaN results and of those with
# different bits), and the emitted Rust against the proven bound on every f32 value with
# |x| <= 87, and a control of that equality (a NaN of other bits passes; a NaN result changed to
# +0, and a +0 result changed to a NaN, each fail with exactly one mismatch).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-exp.sh (records/exp.json), by scripts/tested-claims.py verify
# with the rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# The generator imports ExpF32.Kernel only (Lean core and evidentc), so building it does not
# compile mathlib's C code; the error bound (Binary32Real.exp_f32_error in
# experiments/binary32-real) is checked by `lake build` with the mathlib cache.
#
# Usage: bash experiments/exp-f32/check.sh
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
# Its #guard tests include Evidentc.Binary32.trunc and toU32 against the build machine.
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
python3 -I ../../scripts/check-axioms.py check --count 24 <<<"$axioms"

step "code generation (rust, wesl, vectors, convert-vectors, manifest)"
lake exe generate rust > out/exp_f32.rs
lake exe generate wesl > out/exp_f32.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate convert-vectors > out/convert_vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/exp_f32.rs out/exp_f32.wesl out/vectors.txt out/convert_vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The reduction is printed with trunc, the conversion to u32 and the bit cast.
grep -qF 'let k: f32 = (t.trunc()) - (127.0);' out/exp_f32.rs \
  || { echo "out/exp_f32.rs does not truncate t" >&2; exit 1; }
grep -qF '(p) * (f32::from_bits((t as u32) << 23u32))' out/exp_f32.rs \
  || { echo "out/exp_f32.rs does not scale by f32::from_bits" >&2; exit 1; }
grep -qF 'let k: f32 = (trunc(t)) - (127.0);' out/exp_f32.wesl \
  || { echo "out/exp_f32.wesl does not truncate t" >&2; exit 1; }
grep -qF 'return (p) * (bitcast<f32>(u32(t) << 23u));' out/exp_f32.wesl \
  || { echo "out/exp_f32.wesl does not scale by bitcast<f32>" >&2; exit 1; }
# The literals of the Python implementation are those of the emitted code.
for lit in 1.4426950408889634 127.5 0.693145751953125 0.0000014286068203094172 \
    0.16666666666666666 0.041666666666666664 0.008333333333333333 0.001388888888888889 \
    0.0001984126984126984; do
  grep -qF "($lit)" out/exp_f32.rs || { echo "out/exp_f32.rs lacks the literal $lit" >&2; exit 1; }
  grep -qF "\"$lit\"" check_vectors.py || { echo "check_vectors.py lacks the literal $lit" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/exp_f32.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/exp_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation with exact rational arithmetic, and against e^x"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_vectors.py.domain out/check_vectors.log '^vectors with .* \(60 digits\): ([0-9]+), largest'
# Teeth: the vectors with the result for x = 1.0 (0x3F800000, a line "1065353216 z") moved up by
# one unit in the last place must be rejected.
awk '$1 == 1065353216 { $2 = $2 + 1 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: x=0x3f800000' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a result one unit in the last place off"

step "generate check: the proven bound is met; the GPU tolerance, which is not proven, is not"
lake exe generate check ir_value=proven,bounded_numeric_error=proven,rust_ast_denotes_program=proven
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

step "emitted Rust against the Lean vectors, f32::trunc and as u32 against the model, and the bound"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern exp_f32=out/libexp_f32.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/convert_vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched .*: ([0-9]+) \('
python3 "$tc" grab "$rec" vectors_cpu.rs.convert out/vectors_cpu.log '^convert vectors matched by f32::trunc: ([0-9]+),'
python3 "$tc" grab-all "$rec" vectors_cpu.rs. out/vectors_cpu.log \
  '^(?P<key>bound): (?P<values>[0-9]+) values, (?P<outside>[0-9]+) outside .*, largest relative error (?P<max_u>[0-9.]+) u$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>reference vectors|trunc vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. The vectors of exp_f32 have no NaN result
# where the program has a value, so the control changes the conversion vectors, whose trunc
# results include NaNs. Three copies, each with one trunc result changed: a NaN result to
# another NaN (sign and payload changed), which must pass with as many NaN pairs as before; a
# NaN result to +0, and a result +0 to a NaN, which must each fail with exactly one mismatch.
# A lowering that turned a NaN into a value or a value into a NaN would give the same pairs with
# the operands exchanged, and the equality is symmetric.
nan_line=$(awk '$2 == 2143289344 { print NR; exit }' out/convert_vectors.txt)
zero_line=$(awk '$2 == "0" { print NR; exit }' out/convert_vectors.txt)
[ -n "$nan_line" ] && [ -n "$zero_line" ] || { echo "no conversion vector with a NaN or a +0 trunc result" >&2; exit 1; }
base_nan=$(sed -n 's/^trunc vectors: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p' out/vectors_cpu.log)
nan_control() {
  local name="$1" line="$2" value="$3" want_rc="$4" want="$5"
  awk -v l="$line" -v v="$value" 'NR == l { $2 = v } { print }' out/convert_vectors.txt > "out/convert_vectors_$name.txt"
  set +e
  ./out/vectors_cpu out/vectors.txt "out/convert_vectors_$name.txt" > "out/vectors_cpu_$name.log" 2>&1
  local rc=$?
  set -e
  grep '^trunc vectors: ' "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
  grep -qE "^trunc vectors: [0-9]+ results compared, $want mismatched\$" "out/vectors_cpu_$name.log" \
    || { echo "$name: expected '$want mismatched' in out/vectors_cpu_$name.log" >&2; exit 1; }
}
nan_control other_nan "$nan_line" 4290772993 0 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 0"
nan_control nan_to_value "$nan_line" 0 1 "$((base_nan - 1)) both NaN \\([0-9]+ of them with different bits\\), 1"
nan_control value_to_nan "$zero_line" 2143289344 1 "$base_nan both NaN \\([0-9]+ of them with different bits\\), 1"
echo "a NaN of other bits passes; a NaN result changed to +0 and a +0 result changed to a NaN each fail"

step "tested claims: the manifest states what the checks above and the record of run-exp.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched[^:]*: \([0-9]*\) (.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"


# The natural logarithm (ExpF32.Log.program; its bound ExpF32.LogBound.log_f32_error is checked
# by the lake build and the axioms above).
step "log: code generation (log-rust, log-wesl, log-vectors, log-manifest) and the static cost"
lake exe generate log-rust > out/log_f32.rs
lake exe generate log-wesl > out/log_f32.wesl
lake exe generate log-vectors > out/log_vectors.txt
lake exe generate log-manifest > out/log_manifest.json
for f in out/log_f32.rs out/log_f32.wesl out/log_vectors.txt out/log_manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The literals of the Python implementation are those of the emitted code.
for lit in 18446744073709551616. 9223372036854775808.0 1.41421356 0.3333333333333333 0.2 \
    0.14285714285714285 0.1111111111111111 0.693145751953125 0.0000014286068203094172; do
  grep -qF "($lit)" out/log_f32.rs || { echo "out/log_f32.rs lacks the literal $lit" >&2; exit 1; }
done
lake exe generate log-cost > out/log_cost.json
python3 ../../scripts/cost-check.py log-cost.json out/log_cost.json out/log_manifest.json

step "log: rustc compiles the emitted Rust, naga validates the emitted WESL (shared checker)"
bash "$checker" rust out out/log_f32.rs
bash "$checker" wgsl out/log_f32.wesl

step "log: Lean vectors against a Python implementation with exact rational arithmetic, and against ln x"
python3 check_log_vectors.py out/log_vectors.txt | tee out/check_log_vectors.log
python3 "$tc" grab "$rec" check_log_vectors.py.count out/check_log_vectors.log '^Lean log vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" check_log_vectors.py.domain out/check_log_vectors.log '^positive normal vectors within .* \(60 digits\): ([0-9]+), largest'
# Teeth: the result for x = 2.0 (0x40000000, a line "1073741824 z") moved by one unit in the last
# place must be rejected.
awk '$1 == 1073741824 { $2 = $2 + 1 } { print }' out/log_vectors.txt > out/log_vectors_teeth.txt
cmp -s out/log_vectors.txt out/log_vectors_teeth.txt \
  && { echo "the negative control did not change the log vectors" >&2; exit 1; }
if python3 check_log_vectors.py out/log_vectors_teeth.txt > out/check_log_vectors_teeth.log 2>&1; then
  echo "check_log_vectors.py accepted a changed result" >&2
  exit 1
fi
grep -q '^mismatch: x=0x40000000' out/check_log_vectors_teeth.log \
  || { cat out/check_log_vectors_teeth.log >&2; echo "check_log_vectors.py failed for another reason" >&2; exit 1; }
echo "check_log_vectors.py rejects a result one unit in the last place off"

step "log: emitted Rust against the Lean vectors, and against the bound on every positive normal value"
rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern log_f32=out/liblog_f32.rlib -o out/log_cpu
./out/log_cpu out/log_vectors.txt | tee out/log_cpu.log
python3 "$tc" grab "$rec" log_cpu.rs.count out/log_cpu.log '^log vectors matched by the compiled Rust log_f32: ([0-9]+)$'
python3 "$tc" grab-all "$rec" log_cpu.rs.agree. out/log_cpu.log \
  '^(?P<key>log vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" log_cpu.rs. out/log_cpu.log \
  '^log (?P<key>bound): (?P<values>[0-9]+) positive normal values, (?P<outside>[0-9]+) outside 5.5u, largest relative error (?P<max_u>[0-9.]+) u at'

step "log: negative controls, each a copy of the emitted Rust with one change, must leave the bound"
# 1: the coefficient 1/5 as 1/4; 2: the increment of e at the level j = 1 as 2; 3: ln2Lo as 0.
log_mutant() {
  local name="$1" from="$2" to="$3"
  mkdir -p "out/log_$name"
  grep -qF "$from" out/log_f32.rs || { echo "log control $name: no '$from' in out/log_f32.rs" >&2; exit 1; }
  python3 -c 'import sys; t = open(sys.argv[1]).read(); open(sys.argv[2], "w").write(t.replace(sys.argv[3], sys.argv[4], 1))' \
    out/log_f32.rs "out/log_$name/log_f32.rs" "$from" "$to"
  rustc --edition=2021 --crate-type lib --crate-name log_f32 -O "out/log_$name/log_f32.rs" \
    -o "out/log_$name/liblog_f32.rlib"
  rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern "log_f32=out/log_$name/liblog_f32.rlib" \
    -o "out/log_$name/log_cpu"
  set +e
  "./out/log_$name/log_cpu" --bound-only > "out/log_$name/log_cpu.log" 2>&1
  local rc=$?
  set -e
  tail -n 1 "out/log_$name/log_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -qE '^log bound: [0-9]+ positive normal values, [1-9][0-9]* outside' "out/log_$name/log_cpu.log"; then
    echo "log control $name: expected inputs outside the bound (exit code $rc)" >&2
    exit 1
  fi
}
log_mutant coeff '(0.2)' '(0.25)'
log_mutant step '(e6) + (1.0)' '(e6) + (2.0)'
log_mutant ln2lo '(0.0000014286068203094172)' '(0.0)'
echo "each negative control has inputs outside the bound"

step "log: tested claims: the manifest of log states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims-log.txt out/log_manifest.json
n=$(sed -n 's/^log vectors matched by the compiled Rust log_f32: \([0-9]*\)$/\1/p' out/log_cpu.log)
python3 "$tc" teeth "$rec" tested-claims-log.txt out/log_manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"
current=""
echo "All exp-f32 checks passed."

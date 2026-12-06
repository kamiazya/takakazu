#!/usr/bin/env bash
# Run the checks of the posterize-f32 experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own (Lean core only), the proofs of
# this experiment (Lean core and evidentc, no mathlib, every Lean process under a bound of 4 GiB
# of virtual memory; the #guard tests of Evidentc.Target.Binary32 compare its f32 < with the build
# machine's < on Float32), no native_decide, the axioms of the theorems (none may trust
# Lean.ofReduceBool), code generation (rust, wesl, vectors, manifest), the static cost of the
# emitted function against the committed cost.json (scripts/cost-check.py, with its negative
# control), rustc on the emitted Rust and naga on the emitted WESL (through the shared checker), the Lean vectors against a Python
# implementation with exact rational arithmetic (and a changed vector that it must reject), the
# requirement checker (the proven claims met; the GPU values on other platforms, which are not
# tested, unmet), the
# emitted Rust against the Lean vectors and against a specification on every f32 bit pattern
# (bit equality up to NaN, scripts/f32_results.rs, with the counts of NaN results and of those
# with different bits), a control of that equality (a NaN of other bits passes; a NaN result
# changed to +0, and a +0 result changed to a NaN, each fail), and the negative controls: three mutated lowerings (PosterizeF32.Mutant: min with its operands
# exchanged, max with its operands exchanged, the targets' built-in max and min in place of the
# comparisons). Their Rust must compile and be rejected by the vectors when run; their WGSL must
# validate with naga and be rejected by the Lean semantics of the WGSL AST on the vectors (nothing
# here runs WGSL), and the built-in one also by the search for built-in calls.
# Then floor and fract (PosterizeF32.Floor): their generated Rust and WESL (rustc, naga), the Rust
# against the Lean vectors and, on every f32 bit pattern, against an f64 specification and the
# rounding of fract predicted in PREREGISTRATION.md (counted with TwoSum), and two mutated programs
# (trunc in place of floor, x - trunc(x) in place of fract) that the vectors must reject on
# negative inputs only.
# Then maxNum and minNum of two variables (PosterizeF32.MaxNum): their generated Rust and WESL
# (rustc, naga, no built-in max or min), the Rust against the Lean vectors and against Rust's own
# f32::max and f32::min on the same pairs (the pairs of two zeros with different signs reported,
# not compared), and three mutated programs (max(a, b), max(b, a) and min(a, b) of the IR) that
# the vectors must reject on pairs with a NaN operand.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-posterize.sh (records/posterize.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/posterize-f32/check.sh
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

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=4194304
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 56 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/posterize_f32.rs
lake exe generate wesl > out/posterize_f32.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/posterize_f32.rs out/posterize_f32.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# max and min are printed as the comparison and the choice, not as built-in functions.
grep -qF 'let m: f32 = if (x) < (0.) { 0. } else { x };' out/posterize_f32.rs \
  || { echo "out/posterize_f32.rs does not print max(x, 0) as a comparison" >&2; exit 1; }
grep -qF 'let c: f32 = if (1.) < (m) { 1. } else { m };' out/posterize_f32.rs \
  || { echo "out/posterize_f32.rs does not print min(m, 1) as a comparison" >&2; exit 1; }
grep -qF 'let m: f32 = select(x, 0., (x) < (0.));' out/posterize_f32.wesl \
  || { echo "out/posterize_f32.wesl does not print max(x, 0) as select" >&2; exit 1; }
grep -qF 'let c: f32 = select(m, 1., (1.) < (m));' out/posterize_f32.wesl \
  || { echo "out/posterize_f32.wesl does not print min(m, 1) as select" >&2; exit 1; }
# The lines of the files that call a built-in min, max or clamp (comments are not searched).
builtin_calls() {
  grep -nHE '\.(min|max|clamp)\(|[^.a-z_](min|max|clamp)\(' "$@" | grep -v ':[0-9]*: *//'
}
if builtin_calls out/posterize_f32.rs out/posterize_f32.wesl; then
  echo "the emitted code calls a built-in min, max or clamp" >&2
  exit 1
fi

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/posterize_f32.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/posterize_f32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation with exact rational arithmetic"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+) '
python3 "$tc" grab "$rec" check_vectors.py.nan out/check_vectors.log '^Lean vectors equal to the Python implementation: [0-9]+ \(([0-9]+) NaN'
python3 "$tc" grab "$rec" check_vectors.py.negzero out/check_vectors.log '^Lean vectors equal to the Python implementation: .*, ([0-9]+) -0\)$'
# Teeth: the vectors with the result for x = -0 (a line "2147483648 2147483648") changed to +0
# must be rejected.
awk '$1 == 2147483648 { $2 = 0 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 -I check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed sign of zero" >&2
  exit 1
fi
grep -q '^mismatch: x=0x80000000' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects +0 in place of -0"

step "generate check: the proven claims are met; the GPU values on other platforms, which are not tested, are not"
lake exe generate check ir_value=proven,comparison_semantics=proven,rust_ast_denotes_program=proven,wgsl_ast_denotes_program=proven
set +e
lake exe generate check ir_value=proven,gpu_values_other_platforms=tested > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'gpu_values_other_platforms: required tested, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly gpu_values_other_platforms as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: gpu_values_other_platforms unmet (exit code 1), as expected"

step "emitted Rust against the Lean vectors and against the specification on every bit pattern"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern posterize_f32=out/libposterize_f32.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched by the compiled posterize: ([0-9]+) of'
python3 "$tc" grab-all "$rec" vectors_cpu.rs. out/vectors_cpu.log \
  '^(?P<key>exhaustive): (?P<patterns>[0-9]+) bit patterns, (?P<differ>[0-9]+) differ from the f64 specification$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. out/vectors_cpu.log \
  '^(?P<key>reference vectors|exhaustive results): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a NaN for a NaN passes, a NaN against a value fails both ways"
# The comparison identifies NaNs and nothing else. Three copies of the vectors, each with one
# expected result changed: a NaN result to another NaN (sign and payload changed), which must
# pass with as many NaN pairs as before; a NaN result to +0, and a result +0 to a NaN,
# which must each fail with exactly one mismatch. A lowering that turned a NaN into a value or
# a value into a NaN would give the same pairs with the operands exchanged, and the equality is
# symmetric. (The mutant min_swap below is such a lowering: it gives 1 for a NaN.)
nan_line=$(awk '$2 == 2143289344 { print NR; exit }' out/vectors.txt)
zero_line=$(awk '$2 == 0 { print NR; exit }' out/vectors.txt)
[ -n "$nan_line" ] && [ -n "$zero_line" ] || { echo "no vector with a NaN result or a +0 result" >&2; exit 1; }
nan_control() {
  local name="$1" line="$2" value="$3" want_rc="$4"
  awk -v l="$line" -v v="$value" 'NR == l { $2 = v } { print }' out/vectors.txt > "out/vectors_$name.txt"
  set +e
  ./out/vectors_cpu "out/vectors_$name.txt" --vectors-only > "out/vectors_cpu_$name.log" 2>&1
  local rc=$?
  set -e
  cat "out/vectors_cpu_$name.log"
  if [ "$rc" -ne "$want_rc" ]; then
    echo "vectors_cpu on $name: exit code $rc, expected $want_rc" >&2
    exit 1
  fi
}
nan_control other_nan "$nan_line" 4290772993 0
base_nan=$(sed -n 's/^reference vectors: [0-9]* results compared, \([0-9]*\) both NaN.*/\1/p' out/vectors_cpu.log)
grep -q "^reference vectors: [0-9]* results compared, $base_nan both NaN ([0-9]* of them with different bits), 0 mismatched$" \
  out/vectors_cpu_other_nan.log || { echo "another NaN was not counted as a NaN" >&2; exit 1; }
nan_control nan_to_value "$nan_line" 0 1
nan_control value_to_nan "$zero_line" 2143289344 1
for name in nan_to_value value_to_nan; do
  grep -q '^reference vectors mismatched: 1 of ' "out/vectors_cpu_$name.log" \
    || { echo "$name: not exactly one mismatch" >&2; exit 1; }
done
echo "a NaN of other bits passes; a NaN result changed to +0 and a +0 result changed to a NaN each fail"

step "negative controls: three mutated lowerings, printed as Rust, are rejected by the vectors"
# Each mutant is printed by a mutated lowering (PosterizeF32.Mutant), not by editing the emitted
# text; it must differ from out/posterize_f32.rs, compile (shared checker) and fail vectors_cpu on
# the vectors.
mutants="min_swap max_swap builtin_min_max"
rust_mutant() {
  local name="$1" dir="out/mutants/rust/$1"
  mkdir -p "$dir"
  lake exe generate mutant rust "$name" > "$dir/posterize_f32.rs"
  if cmp -s out/posterize_f32.rs "$dir/posterize_f32.rs"; then
    echo "the mutated lowering $name printed the same Rust" >&2
    exit 1
  fi
  bash "$checker" rust "$dir" "$dir/posterize_f32.rs"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern posterize_f32="$dir/libposterize_f32.rlib" \
    -o "$dir/vectors_cpu"
  set +e
  "./$dir/vectors_cpu" out/vectors.txt --vectors-only > "$dir/vectors_cpu.log" 2>&1
  local rc=$?
  set -e
  cat "$dir/vectors_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -q '^reference vectors mismatched: [0-9]* of ' "$dir/vectors_cpu.log"; then
    echo "the vectors did not reject the mutant $name (exit code $rc)" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "mutant.$name" "$dir/vectors_cpu.log" '^reference vectors mismatched: ([0-9]+) of '
}
for m in $mutants; do
  rust_mutant "$m"
done
builtin_calls out/mutants/rust/builtin_min_max/posterize_f32.rs \
  || { echo "the search for built-in calls missed the Rust mutant builtin_min_max" >&2; exit 1; }

step "negative controls: the same mutated lowerings, printed as WGSL, validate with naga and are rejected by the Lean semantics of the WGSL AST"
# Nothing here runs WGSL: each mutant is validated by naga (so that it is not rejected for being
# invalid) and its AST is evaluated in the library's WGSL semantics over Binary32.rne on the vector inputs
# (`generate mutant-eval`), which must differ from the program on at least one input.
wgsl_mutant() {
  local name="$1" dir="out/mutants/wesl/$1"
  mkdir -p "$dir"
  lake exe generate mutant wesl "$name" > "$dir/posterize_f32.wesl"
  if cmp -s out/posterize_f32.wesl "$dir/posterize_f32.wesl"; then
    echo "the mutated lowering $name printed the same WESL" >&2
    exit 1
  fi
  bash "$checker" wgsl "$dir/posterize_f32.wesl"
  lake exe generate mutant-eval wesl "$name" | tee "$dir/eval.log"
  local n
  n=$(sed -n 's/.* differs from the program on \([0-9]*\) of .*/\1/p' "$dir/eval.log")
  if [ -z "$n" ] || [ "$n" -eq 0 ]; then
    echo "the Lean semantics of the WGSL AST did not reject the mutant $name" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "wgsl_mutant.$name" "$dir/eval.log" ' differs from the program on ([0-9]+) of '
}
for m in $mutants; do
  wgsl_mutant "$m"
done
builtin_calls out/mutants/wesl/builtin_min_max/posterize_f32.wesl \
  || { echo "the search for built-in calls missed the WGSL mutant builtin_min_max" >&2; exit 1; }

step "floor and fract (PosterizeF32.Floor): code generation, rustc and naga"
lake exe generate floor-rust > out/floor_fract.rs
lake exe generate floor-wesl > out/floor_fract.wesl
lake exe generate floor-vectors > out/floor_vectors.txt
for f in out/floor_fract.rs out/floor_fract.wesl out/floor_vectors.txt; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# fract is printed as x - floor(x), never as Rust's f32::fract or WGSL's built-in fract.
grep -qF '(x) - (x.floor())' out/floor_fract.rs \
  || { echo "out/floor_fract.rs does not print fract as x - floor(x)" >&2; exit 1; }
grep -qF 'return (x) - (floor(x));' out/floor_fract.wesl \
  || { echo "out/floor_fract.wesl does not print fract as x - floor(x)" >&2; exit 1; }
if grep -nE '[^_a-z]fract\(' out/floor_fract.rs out/floor_fract.wesl | grep -v ':[0-9]*: *//'; then
  echo "the emitted code calls a built-in fract" >&2
  exit 1
fi
bash "$checker" rust out out/floor_fract.rs
bash "$checker" wgsl out/floor_fract.wesl

step "floor and fract: the emitted Rust against the Lean vectors, and on every bit pattern against an f64 specification and the predicted rounding of fract"
rustc --edition=2021 -Dwarnings -O floor_cpu.rs --extern floor_fract=out/libfloor_fract.rlib -o out/floor_cpu
./out/floor_cpu out/floor_vectors.txt | tee out/floor_cpu.log
python3 "$tc" grab "$rec" floor_cpu.count out/floor_cpu.log '^reference vectors matched by the compiled floor_of and fract_of: ([0-9]+) of'
python3 "$tc" grab-all "$rec" floor_cpu.agree. out/floor_cpu.log \
  '^(?P<key>reference vectors|exhaustive results): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" floor_cpu. out/floor_cpu.log \
  '^(?P<key>exhaustive): (?P<patterns>[0-9]+) bit patterns, (?P<differ>[0-9]+) differ from the f64 specification$'
python3 "$tc" grab-all "$rec" fract. out/floor_cpu.log \
  '^fract (?P<key>rounding): (?P<inexact>[0-9]+) inexact of (?P<finite>[0-9]+) finite bit patterns, (?P<off>[0-9]+) differ from the prediction$'
python3 "$tc" grab-all "$rec" fract. out/floor_cpu.log \
  '^fract (?P<key>equal to 1): (?P<count>[0-9]+) bit patterns, (?P<off>[0-9]+) differ from the prediction$'
python3 "$tc" grab "$rec" fract.outside out/floor_cpu.log '^fract outside \[0, 1\]: ([0-9]+) finite bit patterns$'

step "floor and fract: negative controls (trunc in place of floor, x - trunc(x) in place of fract) are rejected, on negative inputs only"
floor_mutant() {
  local name="$1" dir="out/floor_mutants/$1"
  mkdir -p "$dir"
  lake exe generate floor-mutant rust "$name" > "$dir/floor_fract.rs"
  if cmp -s out/floor_fract.rs "$dir/floor_fract.rs"; then
    echo "the mutant $name printed the same Rust" >&2
    exit 1
  fi
  bash "$checker" rust "$dir" "$dir/floor_fract.rs"
  rustc --edition=2021 -Dwarnings -O floor_cpu.rs --extern floor_fract="$dir/libfloor_fract.rlib" -o "$dir/floor_cpu"
  set +e
  "./$dir/floor_cpu" out/floor_vectors.txt --vectors-only > "$dir/floor_cpu.log" 2>&1
  local rc=$?
  set -e
  cat "$dir/floor_cpu.log"
  local line
  line=$(grep '^reference vectors mismatched: [0-9]* of [0-9]*, [0-9]* of them negative$' "$dir/floor_cpu.log" || true)
  if [ "$rc" -ne 1 ] || [ -z "$line" ]; then
    echo "the vectors did not reject the mutant $name (exit code $rc)" >&2
    exit 1
  fi
  local n neg
  n=$(sed -n 's/^reference vectors mismatched: \([0-9]*\) of.*/\1/p' <<<"$line")
  neg=$(sed -n 's/.*, \([0-9]*\) of them negative$/\1/p' <<<"$line")
  [ "$n" = "$neg" ] || { echo "the mutant $name differs on an input that is not negative" >&2; exit 1; }
  python3 "$tc" set "$rec" "floor_mutant.$name" "$n"
  python3 "$tc" set "$rec" "floor_mutant.$name.negative" "$neg"
  lake exe generate floor-mutant wesl "$name" > "$dir/floor_fract.wesl"
  bash "$checker" wgsl "$dir/floor_fract.wesl"
  lake exe generate floor-mutant-eval wesl "$name" | tee "$dir/eval.log"
  python3 "$tc" grab "$rec" "floor_wgsl_mutant.$name" "$dir/eval.log" ' differs from the programs on ([1-9][0-9]*) of '
  python3 "$tc" grab "$rec" "floor_wgsl_mutant.$name.nonneg" "$dir/eval.log" ', ([0-9]+) of them not negative$'
}
for m in floor_trunc fract_trunc; do
  floor_mutant "$m"
done

step "maxNum and minNum (PosterizeF32.MaxNum): code generation, rustc and naga"
lake exe generate maxnum-rust > out/maxnum.rs
lake exe generate maxnum-wesl > out/maxnum.wesl
lake exe generate maxnum-vectors > out/maxnum_vectors.txt
for f in out/maxnum.rs out/maxnum.wesl out/maxnum_vectors.txt; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# maxNum and minNum are printed as comparisons and choices, never as a built-in max or min.
grep -qF 'if (a) < (b) { b } else { if (a) < (1.) { a } else { if (0.) < (a) { a } else { b } } }' out/maxnum.rs \
  || { echo "out/maxnum.rs does not print maxNum as comparisons" >&2; exit 1; }
grep -qF 'return select(select(select(b, a, (0.) < (a)), a, (a) < (1.)), b, (a) < (b));' out/maxnum.wesl \
  || { echo "out/maxnum.wesl does not print maxNum as select" >&2; exit 1; }
if builtin_calls out/maxnum.rs out/maxnum.wesl; then
  echo "the emitted maxNum and minNum call a built-in min, max or clamp" >&2
  exit 1
fi
bash "$checker" rust out out/maxnum.rs
bash "$checker" wgsl out/maxnum.wesl

step "maxNum and minNum: the emitted Rust against the Lean vectors and against Rust's own f32::max and f32::min"
rustc --edition=2021 -Dwarnings -O maxnum_cpu.rs --extern maxnum=out/libmaxnum.rlib -o out/maxnum_cpu
./out/maxnum_cpu out/maxnum_vectors.txt | tee out/maxnum_cpu.log
python3 "$tc" grab "$rec" maxnum_cpu.count out/maxnum_cpu.log '^reference vectors matched by the compiled max_num and min_num: ([0-9]+) of'
python3 "$tc" grab-all "$rec" maxnum_cpu.agree. out/maxnum_cpu.log \
  '^(?P<key>reference vectors|f32::max and f32::min): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'
python3 "$tc" grab-all "$rec" maxnum_cpu. out/maxnum_cpu.log \
  '^pairs of (?P<key>zeros) with different signs, not compared: (?P<pairs>[0-9]+); f32::max gave the bits of max_num on (?P<max_same>[0-9]+) and f32::min those of min_num on (?P<min_same>[0-9]+)$'

step "maxNum and minNum: negative controls (max(a, b), max(b, a) and min(a, b) of the IR in place of maxNum and minNum) are rejected on pairs with a NaN operand"
# max_plain and min_plain differ only where an operand is a NaN; max_plain_swap also on the two
# pairs of zeros with different signs, where it gives b.
maxnum_mutant() {
  local name="$1" only_nan="$2" dir="out/maxnum_mutants/$1"
  mkdir -p "$dir"
  lake exe generate maxnum-mutant "$name" > "$dir/maxnum.rs"
  if cmp -s out/maxnum.rs "$dir/maxnum.rs"; then
    echo "the mutant $name printed the same Rust" >&2
    exit 1
  fi
  bash "$checker" rust "$dir" "$dir/maxnum.rs"
  rustc --edition=2021 -Dwarnings -O maxnum_cpu.rs --extern maxnum="$dir/libmaxnum.rlib" -o "$dir/maxnum_cpu"
  set +e
  "./$dir/maxnum_cpu" out/maxnum_vectors.txt --vectors-only > "$dir/maxnum_cpu.log" 2>&1
  local rc=$?
  set -e
  cat "$dir/maxnum_cpu.log"
  local line
  line=$(grep '^reference vectors mismatched: [0-9]* of [0-9]*, [0-9]* of them with a NaN operand$' "$dir/maxnum_cpu.log" || true)
  if [ "$rc" -ne 1 ] || [ -z "$line" ]; then
    echo "the vectors did not reject the mutant $name (exit code $rc)" >&2
    exit 1
  fi
  local n nan
  n=$(sed -n 's/^reference vectors mismatched: \([0-9]*\) of.*/\1/p' <<<"$line")
  nan=$(sed -n 's/.*, \([0-9]*\) of them with a NaN operand$/\1/p' <<<"$line")
  [ "$nan" -gt 0 ] || { echo "the mutant $name is not rejected on a pair with a NaN operand" >&2; exit 1; }
  if [ "$only_nan" = yes ] && [ "$n" != "$nan" ]; then
    echo "the mutant $name differs on a pair without a NaN operand" >&2
    exit 1
  fi
  python3 "$tc" set "$rec" "maxnum_mutant.$name" "$n"
  python3 "$tc" set "$rec" "maxnum_mutant.$name.nan" "$nan"
}
maxnum_mutant max_plain yes
maxnum_mutant max_plain_swap no
maxnum_mutant min_plain yes

step "tested claims: the manifest states what the checks above and the record of run-posterize.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched by the compiled posterize: \([0-9]*\) of.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "on the $n vector inputs" "on the $((n + 1)) vector inputs"

current=""
echo "All posterize-f32 checks passed."

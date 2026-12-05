#!/usr/bin/env bash
# Run the checks of the scalar-params experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, the proofs of this experiment
# (Lean core and evidentc, no mathlib, every Lean process under a bound of 4 GiB of virtual
# memory), no native_decide, the axioms of the theorems (none may trust Lean.ofReduceBool), code
# generation (rust, wesl, vectors, manifest), rustc on the emitted Rust and naga on the emitted
# WESL (through the shared checker), the Lean vectors against a Python implementation of the
# step (and a changed vector that it must reject), the requirement checker (the proven claims
# met; the GPU values on other platforms, which are not tested, unmet), the emitted Rust
# against the Lean vectors, a u32 parameter compiled and run (the gather program: rustc, naga,
# Python and the compiled Rust on its vectors, and a changed k they must reject), and the
# negative controls: two mutated lowerings
# (ScalarParams.Mutant: two parameters exchanged, a parameter read as an array element). Their
# Rust must compile and be rejected by the vectors when run; their WGSL must validate with naga
# and be rejected by the Lean semantics of the WGSL AST on the vectors. Last, tested claims: the
# manifest must state what these checks observe (out/tested-claims.json) and the committed
# record of experiments/gpu-conformance/run-scalar-params.sh (records/scalar-params.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/scalar-params/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 24 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/scalar_params.rs
lake exe generate wesl > out/scalar_params.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/scalar_params.rs out/scalar_params.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
# The coefficients are function parameters, not literals.
grep -qF 'pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64], a: f32, b: f32, d: f32) {' out/scalar_params.rs \
  || { echo "out/scalar_params.rs does not take a, b and d as f32 parameters" >&2; exit 1; }
grep -qF 'fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>, a: f32, b: f32, d: f32) {' \
  out/scalar_params.wesl \
  || { echo "out/scalar_params.wesl does not take a, b and d as f32 parameters" >&2; exit 1; }

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/scalar_params.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/scalar_params.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean vectors against a Python implementation of the step"
python3 -I check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to the Python implementation: ([0-9]+) vectors'
python3 "$tc" grab "$rec" check_vectors.py.sets out/check_vectors.log ' ([0-9]+) parameter sets,'
python3 "$tc" grab "$rec" check_vectors.py.nonfinite out/check_vectors.log ' ([0-9]+) with a non-finite coefficient$'
# Teeth: the vectors with the parameter b of the third vector of the set undamped (a pair of
# random fields) changed to 1, the Lean result kept, must be rejected.
awk '$1 == "undamped" { k++ } $1 == "undamped" && k == 3 { $3 = 1065353216 } { print }' out/vectors.txt > out/vectors_teeth.txt
cmp -s out/vectors.txt out/vectors_teeth.txt \
  && { echo "the negative control did not change the vectors" >&2; exit 1; }
if python3 -I check_vectors.py out/vectors_teeth.txt > out/check_vectors_teeth.log 2>&1; then
  echo "check_vectors.py accepted a changed parameter" >&2
  exit 1
fi
grep -q '^mismatch: line [0-9]*, set undamped' out/check_vectors_teeth.log \
  || { cat out/check_vectors_teeth.log >&2; echo "check_vectors.py failed for another reason" >&2; exit 1; }
echo "check_vectors.py rejects a changed parameter"

step "generate check: the proven claims are met; the GPU values on other platforms, which are not tested, are not"
lake exe generate check param_semantics=proven,rust_lowering=proven,wgsl_lowering=proven,conservative_extension=proven,program_checked=proven
set +e
lake exe generate check rust_lowering=proven,gpu_values_other_platforms=tested > out/check_unmet.log 2>&1
rc=$?
set -e
cat out/check_unmet.log
if [ "$rc" -ne 1 ] || ! grep -qF 'gpu_values_other_platforms: required tested, actual unknown' out/check_unmet.log \
  || [ "$(grep -c '^  [a-z_0-9]*: required' out/check_unmet.log || true)" -ne 1 ]; then
  echo "generate check did not report exactly gpu_values_other_platforms as unmet with exit code 1 (exit code $rc)" >&2
  exit 1
fi
echo "generate check: gpu_values_other_platforms unmet (exit code 1), as expected"

step "emitted Rust against the Lean vectors, each called with its own parameter values"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern scalar_params=out/libscalar_params.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^vectors matched by the compiled wave_step: ([0-9]+) of'

step "negative controls: two mutated lowerings, printed as Rust, are rejected by the vectors"
# Each mutant is printed by a mutated lowering (ScalarParams.Mutant), not by editing the emitted
# text; it must differ from out/scalar_params.rs, compile (shared checker, -Dwarnings) and fail
# vectors_cpu on the vectors. Its WESL goes to the same directory, for
# experiments/gpu-conformance/run-scalar-params.sh.
mutants="swap as_element"
rust_mutant() {
  local name="$1" dir="out/mutants/$1"
  mkdir -p "$dir"
  lake exe generate mutant rust "$name" > "$dir/scalar_params.rs"
  if cmp -s out/scalar_params.rs "$dir/scalar_params.rs"; then
    echo "the mutated lowering $name printed the same Rust" >&2
    exit 1
  fi
  bash "$checker" rust "$dir" "$dir/scalar_params.rs"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern scalar_params="$dir/libscalar_params.rlib" \
    -o "$dir/vectors_cpu"
  set +e
  "./$dir/vectors_cpu" out/vectors.txt > "$dir/vectors_cpu.log" 2>&1
  local rc=$?
  set -e
  cat "$dir/vectors_cpu.log"
  if [ "$rc" -ne 1 ] || ! grep -q '^vectors mismatched: [0-9]* of ' "$dir/vectors_cpu.log"; then
    echo "the vectors did not reject the mutant $name (exit code $rc)" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "mutant.$name" "$dir/vectors_cpu.log" '^vectors mismatched: ([0-9]+) of '
}
for m in $mutants; do
  rust_mutant "$m"
done

step "negative controls: the same mutated lowerings, printed as WGSL, validate with naga and are rejected by the Lean semantics of the WGSL AST"
wgsl_mutant() {
  local name="$1" dir="out/mutants/$1"
  mkdir -p "$dir"
  lake exe generate mutant wesl "$name" > "$dir/scalar_params.wesl"
  if cmp -s out/scalar_params.wesl "$dir/scalar_params.wesl"; then
    echo "the mutated lowering $name printed the same WESL" >&2
    exit 1
  fi
  bash "$checker" wgsl "$dir/scalar_params.wesl"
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

step "a u32 parameter, compiled and run: the gather program (an index through a clamp, a value through f32)"
mkdir -p out/gather
lake exe generate gather-rust > out/gather/scalar_params_gather.rs
lake exe generate gather-wesl > out/gather/scalar_params_gather.wesl
lake exe generate gather-vectors > out/gather/vectors.txt
grep -qF 'pub fn gather(src: &[f32; 16], dst: &mut [f32; 16], s: f32, k: u32) {' out/gather/scalar_params_gather.rs \
  || { echo "out/gather/scalar_params_gather.rs does not take k as a u32 parameter" >&2; exit 1; }
grep -qF 's: f32, k: u32) {' out/gather/scalar_params_gather.wesl \
  || { echo "out/gather/scalar_params_gather.wesl does not take k as a u32 parameter" >&2; exit 1; }
bash "$checker" rust out/gather out/gather/scalar_params_gather.rs
bash "$checker" wgsl out/gather/scalar_params_gather.wesl
python3 -I check_gather.py out/gather/vectors.txt | tee out/gather/check_gather.log
python3 "$tc" grab "$rec" check_gather.py.count out/gather/check_gather.log '^Lean gather vectors equal to the Python implementation: ([0-9]+) vectors'
python3 "$tc" grab "$rec" check_gather.py.ks out/gather/check_gather.log ' ([0-9]+) values of k,'
rustc --edition=2021 -Dwarnings -O gather_cpu.rs --extern scalar_params_gather=out/gather/libscalar_params_gather.rlib \
  -o out/gather/gather_cpu
./out/gather/gather_cpu out/gather/vectors.txt | tee out/gather/gather_cpu.log
python3 "$tc" grab "$rec" gather_cpu.rs.count out/gather/gather_cpu.log '^gather vectors matched by the compiled gather: ([0-9]+) of'
# Teeth: k of the vectors with k = 3 changed to 4 (the Lean results kept) must be rejected by both.
awk '$2 == 3 { $2 = 4 } { print }' out/gather/vectors.txt > out/gather/vectors_teeth.txt
cmp -s out/gather/vectors.txt out/gather/vectors_teeth.txt \
  && { echo "the negative control did not change the gather vectors" >&2; exit 1; }
if python3 -I check_gather.py out/gather/vectors_teeth.txt > out/gather/teeth_py.log 2>&1; then
  echo "check_gather.py accepted a changed k" >&2; exit 1
fi
grep -q '^mismatch: line [0-9]*, k 4,' out/gather/teeth_py.log \
  || { cat out/gather/teeth_py.log >&2; echo "check_gather.py failed for another reason" >&2; exit 1; }
set +e
./out/gather/gather_cpu out/gather/vectors_teeth.txt > out/gather/teeth_cpu.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 1 ] || ! grep -q '^gather vectors mismatched: [0-9]* of ' out/gather/teeth_cpu.log; then
  cat out/gather/teeth_cpu.log >&2; echo "gather_cpu did not reject a changed k (exit code $rc)" >&2; exit 1
fi
echo "check_gather.py and gather_cpu reject a changed k"

step "tested claims: the manifest states what the checks above and the record of run-scalar-params.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^vectors matched by the compiled wave_step: \([0-9]*\) of.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "on the $n vectors" "on the $((n + 1)) vectors"

current=""
echo "All scalar-params checks passed."

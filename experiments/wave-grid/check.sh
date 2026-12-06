#!/usr/bin/env bash
# Run the checks of the wave-grid experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own (no mathlib), the mathlib build
# cache, proofs (the
# library WaveGrid on Lean core, and WaveEnergy on mathlib), axioms of the theorems (none may
# trust Lean.ofReduceBool); then, for the default parameters, code generation (rust, wesl,
# vectors, manifest) under the requirement stability=proven and the other proven claims,
# the Rust and WGSL blocks of README.md marked as generated against the generated files without
# their leading comments, byte for byte (check_readme.py, with a negative control for each
# block: a copy of README.md with one character changed must fail), the static cost of the
# emitted function against the committed cost.json (scripts/cost-check.py, with its negative
# control), rustc on the emitted Rust and naga on the emitted WESL (through the shared
# checker), the Lean reference vectors against a Python implementation, and the emitted Rust
# function against the reference vectors under bit equality up to NaN (scripts/f32_results.rs,
# with the counts of NaN results), with a negative control of that equality (an expected value
# changed to a NaN must fail); rustc and naga on the emitted code for grids of 3 to 5 cells
# a side and for coefficients of both signs; last, the refusal: with C² ≥ 1/2, the generator
# must print nothing and exit with 1 when stability=proven is required, and must still
# generate without the requirement.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-wave.sh (records/wave.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong
# count must fail that verification.
#
# Usage: bash experiments/wave-grid/check.sh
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
(cd ../.. && lake build)

step "lake exe cache get (mathlib build cache)"
# The download of the cache tool (leantar) has failed transiently in CI with a short non-archive
# response; a failed download leaves a broken archive that the next attempt would reuse. Retry
# up to three times, removing that archive before each retry.
mathlib_cache="${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
for attempt in 1 2 3; do
  if lake exe cache get; then break; fi
  if [ "$attempt" = 3 ]; then echo "lake exe cache get failed 3 times" >&2; exit 1; fi
  rm -f "$mathlib_cache"/leantar-*.tar.gz
  echo "lake exe cache get failed; retrying in $((attempt * 20))s" >&2
  sleep $((attempt * 20))
done

step "lake build (checks the proofs: WaveGrid on Lean core, WaveEnergy on mathlib)"
lake build

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 44 <<<"$axioms"

require=stability=proven,program_matches_stencil=proven,indices_in_range_rust=proven,indices_in_range_wesl=proven,rust_ast_denotes_model=proven,wgsl_ast_denotes_model=proven
dir=out/default
gen=(lake exe generate --require "$require")

step "code generation (rust, wesl, vectors, manifest; requires $require)"
mkdir -p "$dir"
"${gen[@]}" rust > "$dir/wave_grid.rs"
"${gen[@]}" wesl > "$dir/wave_grid.wesl"
"${gen[@]}" vectors > "$dir/vectors.txt"
"${gen[@]}" manifest > "$dir/manifest.json"
for f in "$dir/wave_grid.rs" "$dir/wave_grid.wesl" "$dir/vectors.txt" "$dir/manifest.json"; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' "$dir/manifest.json"

step "the generated code that README.md shows is the generated code (check_readme.py)"
readme_files=(rust="$dir/wave_grid.rs" wesl="$dir/wave_grid.wesl")
python3 -I check_readme.py README.md "${readme_files[@]}"
# Negative controls: a copy of README.md with one character changed in a marked block must
# fail. 8u32 → 9u32 is in the Rust block only, 8u] → 9u] in the WGSL block only.
for control in 'rust s/wrapping_add(8u32) as usize/wrapping_add(9u32) as usize/' 'wesl s/ + 8u\]/ + 9u]/'; do
  name=${control%% *} edit=${control#* }
  sed "$edit" README.md > out/README-changed.md
  if cmp -s README.md out/README-changed.md; then
    echo "negative control: the edit $edit changed nothing" >&2; exit 1
  fi
  if python3 -I check_readme.py out/README-changed.md "${readme_files[@]}" 2> out/README-changed.err; then
    echo "negative control: a README.md changed by $edit passed check_readme.py" >&2; exit 1
  fi
  grep -q "the block $name differs" out/README-changed.err \
    || { cat out/README-changed.err >&2; echo "negative control: $edit did not fail on the block $name" >&2; exit 1; }
done
echo "negative controls: README.md with one character changed in the Rust or WGSL block fails"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
"${gen[@]}" cost > "$dir/cost.json"
python3 ../../scripts/cost-check.py cost.json "$dir/cost.json" "$dir/manifest.json"

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash "$checker" rust "$dir" "$dir/wave_grid.rs"

step "naga validates the emitted WESL as WGSL (shared checker)"
bash "$checker" wgsl "$dir/wave_grid.wesl"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean reference vectors against a Python implementation"
python3 check_vectors.py "$dir/vectors.txt" | tee "$dir/check_vectors.log"
python3 "$tc" grab "$rec" check_vectors.py.count "$dir/check_vectors.log" \
  '^all ([0-9]+) vectors equal to the Python implementation, bit for bit$'

step "emitted Rust against the Lean reference vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern wave_grid="$dir/libwave_grid.rlib" \
  -o "$dir/vectors_cpu"
"./$dir/vectors_cpu" "$dir/vectors.txt" | tee "$dir/vectors_cpu.log"
python3 "$tc" grab "$rec" vectors_cpu.rs.count "$dir/vectors_cpu.log" \
  '^all ([0-9]+) vectors equal to the Lean reference under bit equality up to NaN$'
python3 "$tc" grab-all "$rec" vectors_cpu.rs.agree. "$dir/vectors_cpu.log" \
  '^(?P<key>reference vectors): (?P<compared>[0-9]+) results compared, (?P<nan>[0-9]+) both NaN \((?P<nan_differ>[0-9]+) of them with different bits\), (?P<mismatched>[0-9]+) mismatched$'

step "the equality of scripts/f32_results.rs: a value against a NaN fails"
# The comparison identifies NaNs and nothing else. A copy of the vectors with one expected
# value (the first cell of the next field of the first pair) changed to the quiet NaN must fail
# with exactly one mismatch; a
# lowering that turned a value into a NaN gives the same pair with the operands exchanged, and
# the equality is symmetric. No expected value of these vectors is a NaN (the count above), so
# the converse controls (a NaN for another NaN passes, a NaN changed to a value fails) cannot be
# made from them; vectors_cpu.rs runs the self-test of scripts/f32_results.rs, which checks both
# on boundary patterns, before it compares anything.
awk -v c=$((2 * 64 + 1)) 'NR == 2 { $c = 2143289344 } { print }' "$dir/vectors.txt" > "$dir/vectors_value_to_nan.txt"
cmp -s "$dir/vectors.txt" "$dir/vectors_value_to_nan.txt" && { echo "the control changed nothing" >&2; exit 1; }
set +e
"./$dir/vectors_cpu" "$dir/vectors_value_to_nan.txt" > "$dir/vectors_cpu_value_to_nan.log" 2>&1
rc=$?
set -e
grep '^reference vectors: ' "$dir/vectors_cpu_value_to_nan.log"
[ "$rc" -eq 1 ] || { echo "vectors_cpu on value_to_nan: exit code $rc, expected 1" >&2; exit 1; }
grep -qE '^reference vectors: [0-9]+ results compared, 0 both NaN \(0 of them with different bits\), 1 mismatched$' \
  "$dir/vectors_cpu_value_to_nan.log" \
  || { echo "value_to_nan: expected exactly one mismatch and no NaN pair" >&2; exit 1; }
echo "a value changed to a NaN fails with one mismatch"

step "rustc and naga accept the emitted code for other grids and coefficients"
# n = 3 has a single interior cell; C² = 3/4 makes B negative and β = 3/2 makes D negative,
# which take the other branches of WaveGrid.addTerm; C² = 1/3 gives literals that are not
# exact decimals.
for opts in "--n 3" "--n 4" "--n 5" "--c2 3/4" "--beta 3/2" "--c2 1/3 --beta 1/7"; do
  sub=out/other/$(echo "$opts" | tr -d '-' | tr ' /' '_-')
  mkdir -p "$sub"
  # shellcheck disable=SC2086
  lake exe generate $opts rust > "$sub/wave_grid.rs"
  # shellcheck disable=SC2086
  lake exe generate $opts wesl > "$sub/wave_grid.wesl"
  bash "$checker" rust "$sub" "$sub/wave_grid.rs"
  bash "$checker" wgsl "$sub/wave_grid.wesl"
done

step "the generator refuses C² ≥ 1/2 when stability=proven is required"
# expect_refusal ARGS...: exit code exactly 1, nothing on standard output, and the unmet
# requirement stability on standard error. This asserts an expected failure; it does not
# turn an unmet requirement into a pass.
expect_refusal() {
  set +e
  lake exe generate "$@" > out/refusal.out 2> out/refusal.err
  local rc=$?
  set -e
  cat out/refusal.err
  if [ "$rc" -ne 1 ] || [ -s out/refusal.out ] \
    || ! grep -q '^  stability: required proven, actual unknown' out/refusal.err; then
    echo "generate $* did not refuse with exit code 1 and the unmet claim stability (exit code $rc)" >&2
    exit 1
  fi
}
expect_refusal --c2 3/4 --require stability=proven rust
expect_refusal --c2 1/2 --require stability=proven wesl
expect_refusal --c2 1/2 check stability=proven
# Controls: a C² just below 1/2 is accepted, and C² = 3/4 generates when nothing is required,
# so the refusal above comes from the requirement.
lake exe generate --c2 49/100 --require stability=proven rust > out/edge.rs
[ -s out/edge.rs ] || { echo "C² = 49/100 generated nothing" >&2; exit 1; }
lake exe generate --c2 3/4 rust > out/violating.rs
[ -s out/violating.rs ] || { echo "C² = 3/4 without a requirement generated nothing" >&2; exit 1; }
echo "refusal: C² = 3/4 and C² = 1/2 refused under stability=proven; C² = 49/100 accepted"

step "tested claims: the manifest states what the checks above and the record of run-wave.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt "$dir/manifest.json"
# Teeth: the manifest with a wrong count of the pairs that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^all \([0-9]*\) vectors equal to the Lean reference.*/\1/p' "$dir/vectors_cpu.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" cpu_matches_reference \
  "on the $n pairs" "on the $((n + 1)) pairs"
# and with a wrong count of the values compared under bit equality up to NaN.
m=$(sed -n 's/^reference vectors: \([0-9]*\) results compared.*/\1/p' "$dir/vectors_cpu.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" cpu_matches_reference \
  "of the $m values compared" "of the $((m + 1)) values compared"

current=""
echo "All wave-grid checks passed."

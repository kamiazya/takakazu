#!/usr/bin/env bash
# Run the checks of the heat-grid experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs, axioms of the
# theorems (none may trust Lean.ofReduceBool); then, for the default parameters with held
# ends and with reflecting ends, code generation (rust, wesl, vectors, manifest) under the
# requirement stability=proven, the static cost of the emitted functions against the
# committed cost-held.json and cost-reflecting.json (scripts/cost-check.py, with its negative
# control; and the cost of the code for 9 cells must fail that comparison), the rewrites that
# the manifest records against the declarations of the emitted code (scripts/rewrites-check.py,
# with its negative controls; and a manifest with one shared subexpression fewer in heat_step,
# or in heat_advance, must fail),
# rustc on the
# emitted Rust and naga on the emitted WESL
# (through the shared checker), the Lean reference vectors against a Python implementation,
# and the emitted Rust functions against the reference vectors; rustc and naga on the
# emitted code for grids of 1 to 4 cells; last, the refusal: with a
# step size that violates the side condition 2p <= 2^s, the generator must print nothing and
# exit with 1 when stability=proven is required, and must still generate without the
# requirement.
# Last, tested claims: the manifests must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-heat.sh (records/heat.json), by scripts/tested-claims.py
# verify with the rules in tested-claims.txt; a copy with a wrong count must fail that
# verification.
#
# Usage: bash experiments/heat-grid/check.sh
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
# What the checks observe, for the tested claims of the manifests (scripts/tested-claims.py).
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

step "lake build (checks the proofs, and that the default step size meets the side condition)"
lake build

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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 53 ]; then
  echo "expected axiom reports for 53 theorems" >&2
  exit 1
fi

require=stability=proven,program_matches_reference=proven,loop_matches_model=proven,indices_in_range=proven,rust_ast_denotes_model=proven,wgsl_ast_denotes_model=proven
for boundary in held reflecting; do
  dir=out/$boundary
  gen=(lake exe generate --boundary "$boundary" --require "$require")

  step "code generation, $boundary ends (rust, wesl, vectors, manifest; requires $require)"
  mkdir -p "$dir"
  "${gen[@]}" rust > "$dir/heat_grid.rs"
  "${gen[@]}" wesl > "$dir/heat_grid.wesl"
  "${gen[@]}" vectors > "$dir/vectors.txt"
  "${gen[@]}" manifest > "$dir/manifest.json"
  for f in "$dir/heat_grid.rs" "$dir/heat_grid.wesl" "$dir/vectors.txt" "$dir/manifest.json"; do
    [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
  done

  step "static cost, $boundary ends: the committed cost-$boundary.json equals the generator's"
  "${gen[@]}" cost > "$dir/cost.json"
  python3 ../../scripts/cost-check.py "cost-$boundary.json" "$dir/cost.json" "$dir/manifest.json"

  step "rewrites, $boundary ends: the member rewrites of the manifest names the declarations of the emitted code"
  python3 ../../scripts/rewrites-check.py "$dir/manifest.json" "$dir/heat_grid.rs" "$dir/heat_grid.wesl"

  step "rustc compiles the emitted Rust, $boundary ends (shared checker, full library build)"
  bash "$checker" rust "$dir" "$dir/heat_grid.rs"

  step "naga validates the emitted WESL as WGSL, $boundary ends (shared checker)"
  bash "$checker" wgsl "$dir/heat_grid.wesl"
  python3 "$tc" set "$rec" naga-cli "$(naga --version)"

  step "Lean reference vectors against a Python implementation, $boundary ends"
  python3 check_vectors.py "$dir/vectors.txt" | tee "$dir/check_vectors.log"
  python3 "$tc" grab "$rec" "$boundary.check_vectors.py.count" "$dir/check_vectors.log" \
    '^Lean reference vectors equal to the Python implementation [(][a-z]+[)]: ([0-9]+);'

  step "emitted Rust against the Lean reference vectors, $boundary ends"
  rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern heat_grid="$dir/libheat_grid.rlib" \
    -o "$dir/vectors_cpu"
  "./$dir/vectors_cpu" "$dir/vectors.txt" | tee "$dir/vectors_cpu.log"
  python3 "$tc" grab "$rec" "$boundary.vectors_cpu.rs.count" "$dir/vectors_cpu.log" \
    'reference vectors matched by heat_step and heat_advance: ([0-9]+)$'
done

step "static cost, negative control: the code for 9 cells, against the committed cost for 8, fails the comparison"
# A change of the generator's output (here through its parameters, which change the trip count
# of the loop and the size of heat_step) must fail scripts/cost-check.py.
lake exe generate --n 9 cost > out/cost-n9.json
lake exe generate --n 9 manifest > out/manifest-n9.json
if python3 ../../scripts/cost-check.py cost-held.json out/cost-n9.json out/manifest-n9.json > out/cost-n9.log 2>&1; then
  cat out/cost-n9.log >&2
  echo "cost-check.py accepted the cost of the code for 9 cells as the committed cost for 8" >&2
  exit 1
fi
grep -q 'differs from what the generator produces' out/cost-n9.log \
  || { cat out/cost-n9.log >&2; echo "cost-check.py failed for another reason" >&2; exit 1; }
echo "cost-check.py rejects the cost of the code for 9 cells"

step "rewrites, negative control: a manifest that records one shared subexpression fewer fails"
# The record must come from what the generator applied: a manifest edited to drop the last name
# bound in heat_step, or in heat_advance (and to count one fewer), must fail
# scripts/rewrites-check.py against the emitted code.
for fn in heat_step heat_advance; do
  python3 - out/held/manifest.json "out/rewrites-teeth-$fn.json" "$fn" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
r = m["rewrites"][sys.argv[3]]
assert r["bound"], f"{sys.argv[3]} has no shared subexpression"
r["bound"].pop()
r["share_subexpression"] -= 1
json.dump(m, open(sys.argv[2], "w"), indent=2)
PY
  if python3 ../../scripts/rewrites-check.py "out/rewrites-teeth-$fn.json" out/held/heat_grid.rs \
      out/held/heat_grid.wesl > "out/rewrites-teeth-$fn.log" 2>&1; then
    cat "out/rewrites-teeth-$fn.log" >&2
    echo "rewrites-check.py accepted a manifest that records one shared subexpression fewer in $fn" >&2
    exit 1
  fi
  grep -q "^rewrites-check: rust: $fn declares .* the manifest records" "out/rewrites-teeth-$fn.log" \
    && grep -q "^rewrites-check: wgsl: $fn declares .* the manifest records" "out/rewrites-teeth-$fn.log" \
    || { cat "out/rewrites-teeth-$fn.log" >&2; echo "rewrites-check.py failed for another reason" >&2; exit 1; }
  echo "rewrites-check.py rejects a manifest with one shared subexpression fewer in $fn"
done

step "rustc and naga accept the emitted code for grids of 1 to 4 cells, held and reflecting ends"
# Small grids take the other branches of HeatGrid.loopProgram: no loop below 3 cells, and
# with one cell both end writes of the reflecting rule are to cell 0.
for boundary in held reflecting; do
  for n in 1 2 3 4; do
    dir=out/small/$boundary-$n
    mkdir -p "$dir"
    lake exe generate --n "$n" --boundary "$boundary" rust > "$dir/heat_grid.rs"
    lake exe generate --n "$n" --boundary "$boundary" wesl > "$dir/heat_grid.wesl"
    bash "$checker" rust "$dir" "$dir/heat_grid.rs"
    bash "$checker" wgsl "$dir/heat_grid.wesl"
  done
done

step "the generator refuses a step size that violates 2p <= 2^s when stability=proven is required"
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
    || ! grep -q '^  stability: required proven, actual refuted' out/refusal.err; then
    echo "generate $* did not refuse with exit code 1 and the unmet claim stability (exit code $rc)" >&2
    exit 1
  fi
}
# p = 9, s = 4 (2p = 18 > 16), the step size of HeatGrid.violating_example; and p = 129,
# s = 8 (2p = 258 > 256), one above the largest step size that meets the side condition.
expect_refusal --p 9 --s 4 --require stability=proven rust
expect_refusal --p 129 --require stability=proven wesl
expect_refusal --p 129 --boundary reflecting check stability=proven
# Controls: the largest step size that meets the side condition (p = 128, 2p = 2^s) is
# accepted, and the violating one generates when nothing is required, so the refusal above
# comes from the requirement.
lake exe generate --p 128 --require stability=proven rust > out/edge.rs
[ -s out/edge.rs ] || { echo "p = 128 generated nothing" >&2; exit 1; }
lake exe generate --p 129 rust > out/violating.rs
[ -s out/violating.rs ] || { echo "p = 129 without a requirement generated nothing" >&2; exit 1; }
echo "refusal: p = 9, s = 4 and p = 129, s = 8 refused under stability=proven; p = 128 accepted"

step "tested claims: the manifests state what the checks above and the record of run-heat.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/held/manifest.json out/reflecting/manifest.json
# Teeth: the manifest with a wrong count of the states that vectors_cpu.rs matched must fail.
n=$(sed -n 's/.*reference vectors matched by heat_step and heat_advance: //p' out/held/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/held/manifest.json cpu_matches_reference \
  "on the $n states" "on the $((n + 1)) states"

current=""
echo "All heat-grid checks passed."

#!/usr/bin/env bash
# Run every CPU check of the integer-prng experiment (the GPU checks are not included).
# Exit code 0 means every check passed. On the first failure, print which check
# failed and exit with a nonzero code.
#
# Usage: bash experiments/integer-prng/check.sh
set -euo pipefail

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

for tool in lake rustc cmp; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

step "lake build (checks the proofs)"
lake build

step "axioms of the main theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
if echo "$axioms" | grep -q sorryAx; then
  echo "a theorem depends on sorryAx" >&2
  exit 1
fi
allowed='propext|Classical.choice|Quot.sound|Lean.ofReduceBool'
unexpected=$(echo "$axioms" | sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' | tr ',' '\n' | tr -d ' ' | grep -Ev "^($allowed)$" || true)
if [ -n "$unexpected" ]; then
  echo "unexpected axioms: $unexpected" >&2
  exit 1
fi
if [ "$(echo "$axioms" | grep -c 'depends on axioms')" -ne 2 ]; then
  echo "expected axiom reports for 2 theorems" >&2
  exit 1
fi

step "code generation (rust, rust-api, wesl, manifest)"
mkdir -p out
lake exe generate rust > out/xorshift32.rs
lake exe generate rust-api > out/xorshift32_api.rs
lake exe generate wesl > out/xorshift32.wesl
lake exe generate manifest > out/manifest.json
for f in out/xorshift32.rs out/xorshift32_api.rs out/xorshift32.wesl out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "CPU sequence against the Lean reference (seeds 1, 42, 3735928559)"
rustc --edition=2021 -O sequence_cpu.rs -o out/sequence_cpu
for s in 1 42 3735928559; do
  current="CPU sequence against the Lean reference (seed $s)"
  lake exe generate reference "$s" 1024 > "out/ref_$s.txt"
  ./out/sequence_cpu "$s" 1024 > "out/cpu_$s.txt"
  lines=$(wc -l < "out/ref_$s.txt")
  [ "$lines" -eq 1024 ] || { echo "reference for seed $s has $lines lines, expected 1024" >&2; exit 1; }
  cmp "out/cpu_$s.txt" "out/ref_$s.txt"
  echo "seed $s: 1024 outputs match"
done

step "contract: generated safe API on every nonzero input"
rustc --edition=2021 -O api_cpu.rs -o out/api_cpu
./out/api_cpu

step "full period from seed 1"
rustc --edition=2021 -O period_cpu.rs -o out/period_cpu
./out/period_cpu

current=""
echo "All CPU checks passed."

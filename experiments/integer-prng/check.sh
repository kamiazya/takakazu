#!/usr/bin/env bash
# Run the CPU checks of the integer-prng experiment (the GPU checks are not included).
# Exit code 0 means every check passed. On the first failure, print which check
# failed and exit with a nonzero code.
#
# Default: proofs, code generation, the Lean reference sequences, differential and
# property tests against the Lean oracle, and mutation testing of those tests.
# --exhaustive: additionally run the checks that enumerate all 2^32 states
# (the contract on every nonzero u32, and the full period from seed 1).
#
# Usage: bash experiments/integer-prng/check.sh [--exhaustive]
set -euo pipefail

exhaustive=0
case "${1:-}" in
  "") ;;
  --exhaustive) exhaustive=1 ;;
  *) echo "usage: check.sh [--exhaustive]" >&2; exit 2 ;;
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

step "oracle: differential and property tests against the Lean model"
lake exe generate oracle > out/oracle.txt
rustc --edition=2021 -O --crate-type=rlib --crate-name xorshift32_api \
  out/xorshift32_api.rs -o out/libxorshift32_api.rlib
rustc --edition=2021 -O oracle_cpu.rs --extern xorshift32_api=out/libxorshift32_api.rlib -o out/oracle_cpu
./out/oracle_cpu out/oracle.txt | tee out/oracle_cpu.log
if command -v sha256sum >/dev/null; then
  # Cross-check the digest printed by oracle_cpu.rs with an independent tool.
  expected=$(sha256sum out/oracle.txt | cut -d' ' -f1)
  grep -qx "oracle sha256: $expected" out/oracle_cpu.log \
    || { echo "oracle_cpu SHA-256 differs from sha256sum ($expected)" >&2; exit 1; }
fi

step "mutation testing: every mutant must fail the oracle tests"
rm -rf out/mutants
mkdir -p out/mutants
lake exe generate mutants > out/mutants/list.txt
total=0
detected=0
while IFS=$'\t' read -r idx desc; do
  total=$((total + 1))
  d="out/mutants/$idx"
  mkdir -p "$d"
  lake exe generate mutant "$idx" > "$d/xorshift32_api.rs"
  rustc --edition=2021 -O --crate-type=rlib --crate-name xorshift32_api \
    "$d/xorshift32_api.rs" -o "$d/libxorshift32_api.rlib"
  rustc --edition=2021 -O oracle_cpu.rs --extern xorshift32_api="$d/libxorshift32_api.rlib" -o "$d/oracle_cpu"
  set +e
  "./$d/oracle_cpu" out/oracle.txt > "$d/log.txt" 2>&1
  rc=$?
  set -e
  # Exit code 1 is a failed check. Any other code (bad oracle, crash) is not a detection.
  if [ "$rc" -eq 1 ]; then
    detected=$((detected + 1))
    echo "mutant $idx detected: $desc"
  else
    echo "mutant $idx NOT detected (exit code $rc): $desc"
  fi
done < out/mutants/list.txt
echo "mutants detected: $detected / $total"
[ "$total" -gt 0 ] || { echo "no mutants were generated" >&2; exit 1; }
[ "$detected" -eq "$total" ] || { echo "some mutants were not detected" >&2; exit 1; }

if [ "$exhaustive" -eq 1 ]; then
  step "exhaustive: generated safe API on every nonzero input"
  rustc --edition=2021 -O api_cpu.rs -o out/api_cpu
  ./out/api_cpu

  step "exhaustive: full period from seed 1"
  rustc --edition=2021 -O period_cpu.rs -o out/period_cpu
  ./out/period_cpu
fi

current=""
if [ "$exhaustive" -eq 1 ]; then
  echo "All CPU checks passed, including the exhaustive ones."
else
  echo "All default CPU checks passed (exhaustive checks skipped; run with --exhaustive)."
fi

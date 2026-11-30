#!/usr/bin/env bash
# Run the CPU checks of the integer-prng experiment (the GPU checks are not included).
# Exit code 0 means every check passed. On the first failure, print which check
# failed and exit with a nonzero code.
#
# Default: the shared takakazu library on its own, proofs, code generation, rustc on every
# emitted Rust file, naga on the emitted WESL, the Lean reference sequences, differential
# and property tests against the Lean oracle, layer fingerprints, the generated host
# helper, and mutation testing of those tests (including which layer fingerprints each
# mutant changes).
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

for tool in lake rustc naga cmp sha256sum; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

step "lake build of the shared takakazu library alone (repository root, no mathlib)"
# Builds the library as its own package, so it cannot use anything (such as mathlib) that
# only an experiment requires. Its #guard test vectors run during this build.
(cd ../.. && lake build)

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
if [ "$(echo "$axioms" | grep -c 'depends on axioms')" -ne 14 ]; then
  echo "expected axiom reports for 14 theorems" >&2
  exit 1
fi
# Only the bv_decide proofs may trust the compiler (Lean.ofReduceBool).
if echo "$axioms" | grep -v -e "^'IntegerPrng.step_injective'" -e "^'IntegerPrng.step_ne_zero'" \
  | grep -q 'Lean.ofReduceBool'; then
  echo "a lowering theorem depends on Lean.ofReduceBool" >&2
  exit 1
fi

step "code generation (rust, rust-api, rust-host, wesl, manifest)"
mkdir -p out
lake exe generate rust > out/xorshift32.rs
lake exe generate rust-api > out/xorshift32_api.rs
lake exe generate rust-host > out/xorshift32_host.rs
lake exe generate wesl > out/xorshift32.wesl
lake exe generate manifest > out/manifest.json
for f in out/xorshift32.rs out/xorshift32_api.rs out/xorshift32_host.rs out/xorshift32.wesl out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc parses and compiles every emitted Rust file (printed from the Rust AST)"
# A full library build, not --emit=metadata: rustc's deny-by-default arithmetic_overflow
# lint, which rejects a constant shift of 32 or more on u32 (an assumption of the Rust
# AST semantics), runs only when MIR is built.
for name in xorshift32 xorshift32_api xorshift32_host; do
  rustc --edition=2021 --crate-type lib -Dwarnings --crate-name "$name" \
    "out/$name.rs" -o "out/lib$name.rlib"
  echo "out/$name.rs: rustc --crate-type lib -Dwarnings ok"
done

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST)"
# The emitted WESL uses no WESL-only feature (no imports, no conditional compilation), so
# it is plain WGSL. naga does not recognise the .wesl extension; --input-kind wgsl makes it
# parse the file as WGSL, so any WESL-only syntax would be rejected here rather than skipped.
naga --input-kind wgsl out/xorshift32.wesl
echo "out/xorshift32.wesl: naga --input-kind wgsl ok"
# Teeth: the same file with the first shift amount replaced by 32u must be rejected.
sed -E '0,/<< [0-9]+u/s//<< 32u/' out/xorshift32.wesl > out/xorshift32_reject_shift32.wgsl
grep -q '<< 32u' out/xorshift32_reject_shift32.wgsl \
  || { echo "could not build the shift-by-32 variant: no '<< Nu' in out/xorshift32.wesl" >&2; exit 1; }
set +e
naga out/xorshift32_reject_shift32.wgsl > out/xorshift32_reject_shift32.log 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! grep -q 'Shift amount exceeds the bit width' out/xorshift32_reject_shift32.log; then
  cat out/xorshift32_reject_shift32.log >&2
  echo "naga did not reject a u32 shift by 32u" >&2
  exit 1
fi
echo "x << 32u on u32 rejected by naga: Shift amount exceeds the bit width"

step "layer fingerprints: manifest, generate fingerprints and sha256sum agree"
lake exe generate fingerprints > out/fingerprints.txt
layers=0
while read -r name hash; do
  layers=$((layers + 1))
  ext=$(lake exe generate layer "$name" | sha256sum | cut -d' ' -f1)
  [ "$ext" = "$hash" ] || { echo "layer $name: Lean SHA-256 $hash, sha256sum $ext" >&2; exit 1; }
  grep -q "\"$name\": {\"sha256\": \"$hash\"" out/manifest.json \
    || { echo "layer $name: fingerprint $hash not in out/manifest.json" >&2; exit 1; }
  echo "layer $name: $hash"
done < out/fingerprints.txt
[ "$layers" -eq 3 ] || { echo "expected 3 layers, got $layers" >&2; exit 1; }

step "host helper: generate rust-host enforces NonZeroU32"
rustc --edition=2021 -Dwarnings host_cpu.rs --extern xorshift32_host=out/libxorshift32_host.rlib -o out/host_cpu
./out/host_cpu
set +e
rustc --edition=2021 host_reject_u32.rs --extern xorshift32_host=out/libxorshift32_host.rlib \
  -o out/host_reject_u32 > out/host_reject_u32.log 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! grep -q 'E0308' out/host_reject_u32.log; then
  cat out/host_reject_u32.log >&2
  echo "gpu_seed_buffer(&[u32]) was not rejected with a type mismatch (E0308)" >&2
  exit 1
fi
echo "gpu_seed_buffer(&[u32]) rejected by rustc: E0308"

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
# Cross-check the digest printed by oracle_cpu.rs with an independent tool.
expected=$(sha256sum out/oracle.txt | cut -d' ' -f1)
grep -qx "oracle sha256: $expected" out/oracle_cpu.log \
  || { echo "oracle_cpu SHA-256 differs from sha256sum ($expected)" >&2; exit 1; }

step "mutation testing: every mutant must fail the oracle tests and change only the model layer"
rm -rf out/mutants
mkdir -p out/mutants
lake exe generate mutants > out/mutants/list.txt
base_model=$(sed -n 's/^model //p' out/fingerprints.txt)
base_contract=$(sed -n 's/^contract //p' out/fingerprints.txt)
base_mapping=$(sed -n 's/^mapping //p' out/fingerprints.txt)
total=0
detected=0
isolated=0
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
  lake exe generate mutant-fingerprints "$idx" > "$d/fingerprints.txt"
  m_model=$(sed -n 's/^model //p' "$d/fingerprints.txt")
  m_contract=$(sed -n 's/^contract //p' "$d/fingerprints.txt")
  m_mapping=$(sed -n 's/^mapping //p' "$d/fingerprints.txt")
  if [ -n "$m_model" ] && [ "$m_model" != "$base_model" ] \
    && [ "$m_contract" = "$base_contract" ] && [ "$m_mapping" = "$base_mapping" ]; then
    isolated=$((isolated + 1))
    echo "mutant $idx layers: model changed (${m_model:0:12}), contract and mapping unchanged"
  else
    echo "mutant $idx layers NOT as expected: model ${m_model:0:12} (base ${base_model:0:12}), contract ${m_contract:0:12} (base ${base_contract:0:12}), mapping ${m_mapping:0:12} (base ${base_mapping:0:12})"
  fi
done < out/mutants/list.txt
echo "mutants detected: $detected / $total"
[ "$total" -gt 0 ] || { echo "no mutants were generated" >&2; exit 1; }
[ "$detected" -eq "$total" ] || { echo "some mutants were not detected" >&2; exit 1; }
echo "mutants changing only the model layer: $isolated / $total"
[ "$isolated" -eq "$total" ] || { echo "some mutants changed a layer other than the model, or not the model" >&2; exit 1; }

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

#!/usr/bin/env bash
# Run the CPU checks of the integer-prng experiment (the GPU checks are not included).
# Exit code 0 means every check passed. On the first failure, print which check
# failed and exit with a nonzero code.
#
# Default: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs, code generation,
# rustc on every emitted Rust file and naga on the emitted WESL (through the shared
# checker, each also with a u32 shift by 32 that must be rejected), the Lean reference
# sequences, differential and property tests against the Lean oracle, layer fingerprints,
# the generated host helper, mutation testing of those tests (including which layer
# fingerprints each mutant changes), the drift check of the committed crate
# crates/xorshift32 (it must equal what generate-crate.sh produces, and cargo must build
# it), and the tests of scripts/required-bump.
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

# rustc and naga are required too; the self-test of the shared checker, the first step,
# fails with exit code 127 if either is missing.
for tool in lake cmp sha256sum diff cargo python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

# The shared checker of emitted Rust and WGSL; see its header for the modes.
checker=../../scripts/check-generated.sh

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
# The model-facing standard library, built as its own package, so it cannot use the
# generator or anything (such as mathlib) that only an experiment requires.
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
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

step "rustc compiles every emitted Rust file (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/xorshift32.rs out/xorshift32_api.rs out/xorshift32_host.rs
# Teeth: the emitted step with its first shift amount replaced by 32 must be rejected.
bash "$checker" rust-shift32 out out/xorshift32.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/xorshift32.wesl
# Teeth: the same file with its first shift amount replaced by 32u must be rejected.
bash "$checker" wgsl-shift32 out out/xorshift32.wesl

step "crate drift: crates/xorshift32 equals what generate-crate.sh produces, and cargo builds it"
crate=../../crates/xorshift32
rm -rf out/crate
bash generate-crate.sh out/crate
# Cargo.toml is written by hand; Cargo.lock and target/ are cargo's (ignored by git).
if ! diff -r --exclude=Cargo.toml --exclude=Cargo.lock --exclude=target out/crate "$crate"; then
  echo "crates/xorshift32 is out of date with the generator (diff above: regenerated, then committed)." >&2
  echo "Run: bash experiments/integer-prng/generate-crate.sh, and commit the result." >&2
  exit 1
fi
echo "crates/xorshift32 matches the generator output"
RUSTFLAGS=-Dwarnings cargo build --offline --manifest-path "$crate/Cargo.toml" --target-dir out/cargo-target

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

step "required bump: scripts/required-bump on one change per row of its table"
# Fixtures are copies of the regenerated crate (out/crate). The model case uses mutant 0's
# fingerprint and code; the contract and mapping cases are small edits of the layer texts,
# hashed with sha256sum, with the generated code edited to match.
bump=../../scripts/required-bump
b=out/bump
rm -rf "$b"
mkdir -p "$b"
set_layer() { # DIR LAYER SHA256
  sed -i "s/\"$2\": {\"sha256\": \"[0-9a-f]*\"/\"$2\": {\"sha256\": \"$3\"/" "$1/manifest.json"
  grep -q "\"$2\": {\"sha256\": \"$3\"" "$1/manifest.json" || { echo "could not set layer $2 in $1" >&2; exit 1; }
}
for c in same model contract mapping-code mapping-same unattributed; do cp -r out/crate "$b/$c"; done
set_layer "$b/model" model "$(sed -n 's/^model //p' out/mutants/0/fingerprints.txt)"
{ cat out/mutants/0/xorshift32_api.rs; printf '\npub mod host;\n'; } > "$b/model/src/lib.rs"
# Any edit of the contract text will do; appending a line keeps the fixture independent of
# how the contract is printed (namespaces, predicate names).
set_layer "$b/contract" contract "$({ lake exe generate layer contract; echo 'edited'; } | sha256sum | cut -d' ' -f1)"
set_layer "$b/mapping-code" mapping "$(lake exe generate layer mapping | sed 's/do not edit\./do not modify./' | sha256sum | cut -d' ' -f1)"
sed -i 's/do not edit\./do not modify./' "$b/mapping-code/src/lib.rs" "$b/mapping-code/src/host.rs" "$b/mapping-code/xorshift32.wgsl"
set_layer "$b/mapping-same" mapping "$({ lake exe generate layer mapping; echo; } | sha256sum | cut -d' ' -f1)"
sed -i 's/do not edit\./do not modify./' "$b/unattributed/src/lib.rs"
cases=0
while read -r c version want; do
  set +e
  got=$(python3 "$bump" --version "$version" out/crate "$b/$c" 2> "$b/$c.$version.log")
  rc=$?
  set -e
  [ "$rc" -eq 0 ] || got="exit$rc"
  [ "$got" = "$want" ] || { cat "$b/$c.$version.log" >&2; echo "required-bump $c from $version: got $got, expected $want" >&2; exit 1; }
  cases=$((cases + 1))
  echo "$c from $version: $got ($(cat "$b/$c.$version.log"))"
done <<'EOF'
same 1.2.3 none
model 1.2.3 major
model 0.4.0 minor
contract 1.2.3 major
contract 0.4.0 minor
mapping-code 1.2.3 patch
mapping-code 0.4.0 patch
mapping-same 1.2.3 none
mapping-same 0.4.0 none
model 0.0.3 patch
contract 0.0.3 patch
mapping-code 0.0.3 patch
mapping-same 0.0.3 none
unattributed 1.2.3 exit1
EOF
echo "required-bump cases passed: $cases / 14"
[ "$cases" -eq 14 ] || { echo "expected 14 required-bump cases" >&2; exit 1; }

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

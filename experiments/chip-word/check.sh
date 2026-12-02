#!/usr/bin/env bash
# Run the checks of the chip-word experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs, axioms of the
# theorems, code generation (rust, wesl, vectors), rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker, each also with a u32 shift by 32 that must
# be rejected), the known vectors and the Lean reference vectors against a Python
# implementation, the emitted Rust functions against the known vectors and the reference
# vectors, and the output of generate-crate.sh (rustc must build its src/lib.rs and pass its
# unit test, and scripts/required-bump must refuse it because its manifest has no layer
# fingerprints). experiments/evident-kernels/check.sh compares that output, moved into
# crates/evident-kernels, with the committed crate.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/chip-word/check.sh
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

# The shared checker of emitted Rust and WGSL; see its header for the modes.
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
# Its #guard test vectors run during this build.
(cd ../.. && lake build)

step "lake build (checks the proofs)"
lake build

step "axioms of the theorems"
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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 24 ]; then
  echo "expected axiom reports for 24 theorems" >&2
  exit 1
fi
# Only the bv_decide proof (wAcc_eq_chips) and the theorems built on it may trust the
# compiler (Lean.ofReduceBool); the lowering theorems and the state theorems must not.
if echo "$axioms" | grep -v -e "^'ChipWord.wAcc_eq_chips'" -e "^'ChipWord.chipWordProgram_eval'" \
  -e "^'ChipWord.chipWordRust_eval'" -e "^'ChipWord.chipWordWgsl_eval'" \
  | grep -q 'Lean.ofReduceBool'; then
  echo "a theorem other than the chip-word equivalence depends on Lean.ofReduceBool" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
mkdir -p out
lake exe generate rust > out/chip_word.rs
lake exe generate wesl > out/chip_word.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/chip_word.rs out/chip_word.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (printed from the Rust ASTs; shared checker, full library build)"
bash "$checker" rust out out/chip_word.rs
# Teeth: the emitted file with its first shift amount replaced by 32 must be rejected.
bash "$checker" rust-shift32 out out/chip_word.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL ASTs; shared checker)"
bash "$checker" wgsl out/chip_word.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
# Teeth: the same file with its first shift amount replaced by 32u must be rejected.
bash "$checker" wgsl-shift32 out out/chip_word.wesl

step "known vectors and Lean reference vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the known vectors and the Lean reference vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern chip_word=out/libchip_word.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'

step "generate-crate.sh output: rustc builds src/lib.rs and passes its unit test"
# The files that experiments/evident-kernels/generate-crate.sh moves into
# crates/evident-kernels; its check.sh compares them with the committed crate.
crate=out/crate
rm -rf "$crate"
bash generate-crate.sh "$crate"
rustc --edition=2021 -Dwarnings --crate-type lib "$crate/src/lib.rs" --out-dir out/crate-build
rustc --edition=2021 -Dwarnings --test "$crate/src/lib.rs" -o out/crate-build/unit-tests
./out/crate-build/unit-tests

step "required bump: scripts/required-bump refuses the generated files (manifest without layer fingerprints)"
set +e
python3 ../../scripts/required-bump --version 0.0.1 "$crate" "$crate" > out/required-bump.out 2> out/required-bump.log
rc=$?
set -e
if [ "$rc" -ne 2 ] || [ -s out/required-bump.out ] || ! grep -q 'no layer fingerprints' out/required-bump.log; then
  cat out/required-bump.out out/required-bump.log >&2
  echo "required-bump did not exit with code 2 and a no-layer-fingerprints message (exit code $rc)" >&2
  exit 1
fi
echo "required-bump: exit code 2 ($(cat out/required-bump.log))"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector seeds" "the $((n + 1)) vector seeds"

current=""
echo "All chip-word checks passed."

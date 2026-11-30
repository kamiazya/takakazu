#!/usr/bin/env bash
# Run the checks of the crc16 experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs, axioms of the
# theorems, code generation (rust, wesl, vectors), rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker, each also with a u32 shift by 32 that must
# be rejected), the Lean reference vectors against Python's binascii.crc_hqx, and the
# emitted Rust function against a fixed vector and the reference vectors, and the drift
# check of the committed crate crates/crc16-ccitt-false (it must equal what
# generate-crate.sh produces, cargo must build it and pass its unit test, and
# scripts/required-bump must refuse it because its manifest has no layer fingerprints).
#
# Usage: bash experiments/crc16/check.sh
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
for tool in lake python3 diff cargo; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

# The shared checker of emitted Rust and WGSL; see its header for the modes.
checker=../../scripts/check-generated.sh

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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 14 ]; then
  echo "expected axiom reports for 14 theorems" >&2
  exit 1
fi
# Only the bv_decide proofs (stepU32_eq, bytes_eq) and the theorems built on them may trust
# the compiler (Lean.ofReduceBool); the lowering theorems must not.
if echo "$axioms" | grep -v -e "^'Crc16.stepU32_eq'" -e "^'Crc16.bytes_eq'" \
  -e "^'Crc16.crcProgram_eval'" -e "^'Crc16.crcRust_eval'" -e "^'Crc16.crcWgsl_eval'" \
  | grep -q 'Lean.ofReduceBool'; then
  echo "a theorem other than the CRC equivalence depends on Lean.ofReduceBool" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
mkdir -p out
lake exe generate rust > out/crc16.rs
lake exe generate wesl > out/crc16.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/crc16.rs out/crc16.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/crc16.rs
# Teeth: the emitted function with its first shift amount replaced by 32 must be rejected.
bash "$checker" rust-shift32 out out/crc16.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/crc16.wesl
# Teeth: the same file with its first shift amount replaced by 32u must be rejected.
bash "$checker" wgsl-shift32 out out/crc16.wesl

step "Lean reference vectors against Python's binascii.crc_hqx"
python3 check_vectors.py out/vectors.txt

step "emitted Rust against a fixed vector and the Lean reference vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern crc16=out/libcrc16.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt

step "crate drift: crates/crc16-ccitt-false equals what generate-crate.sh produces, and cargo builds and tests it"
crate=../../crates/crc16-ccitt-false
rm -rf out/crate
bash generate-crate.sh out/crate
# Cargo.toml is written by hand; Cargo.lock and target/ are cargo's (ignored by git).
if ! diff -r --exclude=Cargo.toml --exclude=Cargo.lock --exclude=target out/crate "$crate"; then
  echo "crates/crc16-ccitt-false is out of date with the generator (diff above: regenerated, then committed)." >&2
  echo "Run: bash experiments/crc16/generate-crate.sh, and commit the result." >&2
  exit 1
fi
echo "crates/crc16-ccitt-false matches the generator output"
RUSTFLAGS=-Dwarnings cargo build --offline --manifest-path "$crate/Cargo.toml" --target-dir out/cargo-target
RUSTFLAGS=-Dwarnings cargo test --offline --manifest-path "$crate/Cargo.toml" --target-dir out/cargo-target

step "required bump: scripts/required-bump refuses the crate (manifest without layer fingerprints)"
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

current=""
echo "All crc16 checks passed."

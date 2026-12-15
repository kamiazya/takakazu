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
# emitted Rust function against a fixed vector and the reference vectors, and a unit test of
# the fixed vector on the emitted Rust (rustc --test).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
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
# Only the bv_decide proofs (stepU32_eq, bytes_eq) and the theorems built on them may trust
# the compiler (Lean.ofReduceBool); the lowering theorems must not.
python3 -I ../../scripts/check-axioms.py check --count 14 \
  --native Crc16.stepU32_eq \
  --native Crc16.bytes_eq \
  --native Crc16.crcProgram_eval \
  --native Crc16.crcRust_eval \
  --native Crc16.crcWgsl_eval <<<"$axioms"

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
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
# Teeth: the same file with its first shift amount replaced by 32u must be rejected.
bash "$checker" wgsl-shift32 out out/crc16.wesl

step "Lean reference vectors against Python's binascii.crc_hqx"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against a fixed vector and the Lean reference vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern crc16=out/libcrc16.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'

step "unit tests of the emitted Rust"
mkdir -p out/unit
{
  cat out/crc16.rs
  echo
  cat <<'RS'
#[cfg(test)]
mod tests {
    use super::crc16_ccitt_false_magic_id;

    /// Bytes 52 4B 00 00 00 01. The expected CRC was computed with Python's
    /// binascii.crc_hqx(data, 0xFFFF), an implementation independent of takakazu.
    #[test]
    fn magic_524b_id_1() {
        assert_eq!(crc16_ccitt_false_magic_id(0x524B, 1), 0x1872);
    }
}
RS
} > out/unit/lib.rs
rustc --edition=2021 -Dwarnings --test out/unit/lib.rs -o out/unit/unit-tests
./out/unit/unit-tests

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"

current=""
echo "All crc16 checks passed."

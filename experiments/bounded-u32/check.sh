#!/usr/bin/env bash
# Run the checks of the bounded-u32 experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs, axioms of the
# theorems (none may trust Lean.ofReduceBool), code generation (rust, wesl, vectors), rustc
# on the emitted Rust and naga on the emitted WESL (through the shared checker; each also
# with the divisor of a % made the constant 0, which must be rejected), the known values and
# the Lean reference vectors against a Python implementation, the emitted Rust function
# against the known values and the reference vectors, and unit tests on the emitted Rust
# (rustc --test): the known values, and the caller's loop.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/bounded-u32/check.sh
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
# No proof of this experiment uses bv_decide, so no theorem may trust the compiler.
python3 -I ../../scripts/check-axioms.py check --count 22 <<<"$axioms"

step "code generation (rust, wesl, vectors, manifest)"
mkdir -p out
lake exe generate rust > out/bounded_u32.rs
lake exe generate wesl > out/bounded_u32.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/bounded_u32.rs out/bounded_u32.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (printed from the Rust ASTs; shared checker, full library build)"
bash "$checker" rust out out/bounded_u32.rs
# Teeth: the same file with the divisor of its first % made the constant 0 must be rejected.
bash "$checker" rust-rem0 out out/bounded_u32.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL ASTs; shared checker)"
bash "$checker" wgsl out/bounded_u32.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
# Teeth: the same file with the divisor of its first % made the constant 0u must be rejected.
bash "$checker" wgsl-rem0 out out/bounded_u32.wesl

step "known values and Lean reference vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the known values and the Lean reference vectors"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern bounded_u32=out/libbounded_u32.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'

step "unit tests of the emitted Rust"
mkdir -p out/unit
{
  cat out/bounded_u32.rs
  echo
  cat <<'RS'
#[cfg(test)]
mod tests {
    use super::bounded_u32_try;

    /// The known values: the bound 3, whose threshold 2^32 mod 3 is 1, and the bound 0.
    #[test]
    fn known_values() {
        assert_eq!(bounded_u32_try(0, 3), [0, 0]);
        assert_eq!(bounded_u32_try(1, 3), [1, 1]);
        assert_eq!(bounded_u32_try(0xffff_ffff, 3), [0, 1]);
        assert_eq!(bounded_u32_try(12345, 0), [0, 1]);
    }

    /// The caller's loop: draw candidates until one is accepted. Every value is below the
    /// bound. A try with the bound 10 rejects only the 6 candidates below 2^32 mod 10, so
    /// the test fails, rather than loop for ever, if 64 tries in a row are rejected.
    #[test]
    fn caller_loop() {
        let mut x: u32 = 1;
        for _ in 0..1000 {
            let mut value = None;
            for _ in 0..64 {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                let [v, accepted] = bounded_u32_try(x, 10);
                if accepted == 1 {
                    value = Some(v);
                    break;
                }
            }
            assert!(value.expect("64 tries rejected") < 10);
        }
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
  "the $n vector pairs" "the $((n + 1)) vector pairs"

current=""
echo "All bounded-u32 checks passed."

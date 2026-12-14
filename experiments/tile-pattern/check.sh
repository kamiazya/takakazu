#!/usr/bin/env bash
# Run the checks of the tile-pattern experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# The same steps check the masked function tile_pattern_masked_word: its program is proven to
# realize the masked model on every input (TilePattern.programMasked_eval, in the build), its
# negative controls are refuted in the build (TilePattern.ignoresMask_refuted,
# TilePattern.noGuard_refuted, TilePattern.unboundedShift_not_checked), and its Rust, WESL and
# vectors (generate rust-masked, wesl-masked, vectors-masked) go through rustc, naga, the Python
# implementation (check_vectors.py --masked, with two negative controls) and vectors_cpu.rs.
#
# The per-pixel function tile_pattern_masked_pixel is checked the same way: its program is
# proven to realize the pixel model on every input (TilePattern.programPixel_eval) and the model
# to agree with the masked word model on every pixel (TilePattern.maskedByte_eq_pixelLane,
# TilePattern.maskedByte_highChannel), its negative controls are refuted in the build
# (TilePattern.swapsXY_refuted, TilePattern.ignoresScale_refuted), and its Rust, WESL and vectors
# (generate rust-pixel, wesl-pixel, vectors-pixel) go through rustc, naga, check_vectors.py
# --pixel (with two negative controls) and vectors_cpu.rs, which also compares a host loop over
# the pixels with the word function on pseudo-random images.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs (every Lean process under
# a bound of 3 GiB of resident memory; among them that the check rejects the program with an
# unmasked shift amount, TilePattern.unmasked_not_checked), the negative control of the known
# values (two mutated programs, with the bit order of the pattern reversed and with a wrong byte
# position, must each pass the check and be refuted on TilePattern.knownInputs by evaluation in
# the kernel, on which TilePattern.program_known proves the program right), axioms of the theorems (none may trust
# Lean.ofReduceBool), code generation (rust, wesl, vectors, manifest; `generate vectors` fails
# unless the program equals TilePattern.reference on every vector input), the static cost of the
# emitted function against the committed cost.json (scripts/cost-check.py, with its negative
# control), rustc on the emitted Rust and naga on the emitted WESL (through the shared checker,
# whose self-test also rejects a u32 shift by 32 in each), the known values and the vectors
# against a Python implementation, and the emitted Rust function against the vectors and a
# native implementation on 2^24 inputs. Then the files of generate-crate.sh (for
# crates/evident-kernels): rustc on src/lib.rs and its unit tests, naga on the WGSL, and
# scripts/required-bump, which must refuse them (no layer fingerprints).
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-tile-pattern.sh (records/tile-pattern.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/tile-pattern/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
export MALLOC_ARENA_MAX=2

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

# The memory bound of every Lean process that builds this package: resident memory, in KiB
# (scripts/lean-mem.py, which stops the command as soon as one of its processes is over it). The
# bound of virtual memory only stops a runaway allocation between two readings of the resident
# memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "the known values have teeth: two mutated programs are refuted on them (the program agrees: TilePattern.program_known)"
cat > out/teeth-mutants.lean <<'LEAN'
import TilePattern
open Evidentc Evidentc.Ir TilePattern

def mutate (f : Stmt → Stmt) : Program :=
  { program with body := program.body.map fun | .loop i n ss => .loop i n (ss.map f) | s => s }

/-- The pattern bit taken at the amount `k & 31` in place of `(!k) & 31`: the bit order of
each half of the pattern reversed. -/
def bitOrder : Program := mutate fun
  | .decl "bit" _ => .decl "bit" (.and (.shrBy (.select .lt (.var "k") (.lit 32) (.var "g0") (.var "g1"))
      (.and (.var "k") (.lit 31))) (.lit 1))
  | s => s

/-- The byte read at `(j << 3) & 16` in place of `(j << 3) & 24`. -/
def bytePos : Program := mutate fun
  | .decl "v" _ => .decl "v" (.and (.shrBy (.var "word") (.and (.shl (.var "j") 3) (.lit 16))) (.lit 0xFF))
  | s => s

example : bitOrder.checked = true := by decide
example : bytePos.checked = true := by decide
example : knownInputs.all (agreesOn bitOrder) = false := by decide +kernel
example : knownInputs.all (agreesOn bytePos) = false := by decide +kernel
LEAN
if ! $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/teeth-mutants.lean > out/teeth-mutants.log 2>&1; then
  cat out/teeth-mutants.log >&2
  echo "the mutated programs were not both refuted on the known inputs" >&2
  exit 1
fi
# The same statement for the program itself is the negation of TilePattern.program_known,
# which the build above proved by the same evaluation; it cannot be refuted.

step "axioms of the theorems"
axioms=$(lake env lean Axioms.lean)
echo "$axioms"
# Lean's three standard axioms only: no proof here may trust Lean.ofReduceBool.
python3 -I ../../scripts/check-axioms.py check --count 51 <<<"$axioms"

step "code generation (rust, wesl, vectors, the same of the masked and the pixel function, manifest)"
lake exe generate rust > out/tile_pattern.rs
lake exe generate wesl > out/tile_pattern.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate rust-masked > out/tile_pattern_masked.rs
lake exe generate wesl-masked > out/tile_pattern_masked.wesl
lake exe generate vectors-masked > out/vectors_masked.txt
lake exe generate rust-pixel > out/tile_pattern_pixel.rs
lake exe generate wesl-pixel > out/tile_pattern_pixel.wesl
lake exe generate vectors-pixel > out/vectors_pixel.txt
lake exe generate manifest > out/manifest.json
for f in out/tile_pattern.rs out/tile_pattern.wesl out/vectors.txt out/tile_pattern_masked.rs \
  out/tile_pattern_masked.wesl out/vectors_masked.txt out/tile_pattern_pixel.rs \
  out/tile_pattern_pixel.wesl out/vectors_pixel.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 "$tc" set "$rec" vectors.count "$(wc -l < out/vectors.txt | tr -d ' ')"

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/tile_pattern.rs out/tile_pattern_masked.rs out/tile_pattern_pixel.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/tile_pattern.wesl out/tile_pattern_masked.wesl out/tile_pattern_pixel.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "known values and the vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean vectors equal to .*: ([0-9]+)$'
python3 check_vectors.py --masked out/vectors_masked.txt | tee out/check_vectors_masked.log
python3 "$tc" grab "$rec" check_vectors.py.masked out/check_vectors_masked.log '^Lean masked vectors equal to .*: ([0-9]+)$'
python3 check_vectors.py --pixel out/vectors_pixel.txt | tee out/check_vectors_pixel.log
python3 "$tc" grab "$rec" check_vectors.py.pixel out/check_vectors_pixel.log '^Lean pixel vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the vectors and a native implementation"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern tile_pattern=out/libtile_pattern.rlib \
  --extern tile_pattern_masked=out/libtile_pattern_masked.rlib \
  --extern tile_pattern_pixel=out/libtile_pattern_pixel.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/vectors_masked.txt out/vectors_pixel.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.native out/vectors_cpu.log '^native comparison: ([0-9]+) inputs, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.masked out/vectors_cpu.log '^masked vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.masked_native out/vectors_cpu.log '^masked native comparison: ([0-9]+) inputs, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.all_ones out/vectors_cpu.log '^masked all ones against tile_pattern_word: ([0-9]+) inputs, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.pixel out/vectors_cpu.log '^pixel vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.pixel_native out/vectors_cpu.log '^pixel native comparison: ([0-9]+) inputs, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.host_images out/vectors_cpu.log '^host loop against tile_pattern_masked_word: ([0-9]+) images, [0-9]+ bytes, 0 differing images$'

step "generate-crate.sh output: rustc builds src/lib.rs and passes its unit tests, naga validates the WGSL"
# The files that experiments/evident-kernels/generate-crate.sh moves into
# crates/evident-kernels; its check.sh compares them with the committed crate.
crate=out/crate
rm -rf "$crate"
bash generate-crate.sh "$crate"
rustc --edition=2021 -Dwarnings --crate-type lib "$crate/src/lib.rs" --out-dir out/crate-build
rustc --edition=2021 -Dwarnings --test "$crate/src/lib.rs" -o out/crate-build/unit-tests
./out/crate-build/unit-tests
bash "$checker" wgsl "$crate/tile_pattern.wgsl"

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

step "tested claims: the manifest states what the checks above and the record of run-tile-pattern.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"

current=""
echo "All tile-pattern checks passed."

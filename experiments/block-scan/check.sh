#!/usr/bin/env bash
# Run the checks of the block-scan experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs (every Lean process of
# this package, which builds experiments/prefix-xor as a dependency, under a bound of 4 GiB of
# virtual memory), two negative controls of the statement (the program with the complement of
# the prefix mask left out, and with the outgoing state taken from bit 30, must each be refuted
# by evaluation on an input that tells it from the program, while the same refutation of the
# program itself must fail), axioms of the theorems (none may trust Lean.ofReduceBool), code
# generation (rust, wesl, vectors, manifest), the static cost of the emitted function against
# the committed cost.json (scripts/cost-check.py, with its negative control), rustc on the
# emitted Rust and naga on the emitted WESL (through the shared checker, whose self-test also
# rejects a u32 shift by 32 in each), the known values and the Lean reference vectors against
# a Python implementation, and the emitted Rust function against the reference vectors, native
# implementations on 2^24 blocks, and, chained over 8 blocks and in the parallel form, on 2^16
# texts of 256 bytes.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-block-scan.sh (records/block-scan.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/block-scan/check.sh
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
# reserves address space, which counts against the bound of ulimit -v below. Two arenas keep
# the reservation within the bound without limiting the threads.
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

# The memory bound of every Lean process that builds this package: 4 GiB of virtual memory
# (ulimit -v, in KiB).
mem_kib=4194304
step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

# teeth NAME PROGRAM INPUT: decide must refute the statement `PROGRAM.eval INPUT = some (words
# (blockRef ...))` for the mutant NAME, and must fail to refute it for the program itself.
teeth() {
  local name="$1" mutant="$2" q="$3" sep="$4" nl="$5" s="$6" which p
  for which in "$name" program; do
    if [ "$which" = program ]; then p="program"; else p="$mutant"; fi
    cat > "out/teeth-$which.lean" <<LEAN
import BlockScan
open Evidentc.Ir BlockScan in
example : $p.eval [$q, $sep, $nl, $s] ≠
    some (words (blockRef ($q : BitVec 32) ($sep : BitVec 32) ($nl : BitVec 32) (($s : BitVec 32) != 0))) := by
  decide
LEAN
  done
  if ! (ulimit -v "$mem_kib" && lake env lean "out/teeth-$name.lean") > "out/teeth-$name.log" 2>&1; then
    cat "out/teeth-$name.log" >&2
    echo "decide did not refute the mutant $name on the input ($q, $sep, $nl, $s)" >&2
    exit 1
  fi
  if (ulimit -v "$mem_kib" && lake env lean out/teeth-program.lean) > out/teeth-program.log 2>&1; then
    echo "decide refuted the program itself on the input ($q, $sep, $nl, $s); the refutation proves nothing" >&2
    exit 1
  fi
  if ! grep -q "is false" out/teeth-program.log; then
    cat out/teeth-program.log >&2
    echo "the refutation of the program failed, but not because decide found the proposition false" >&2
    exit 1
  fi
}

step "the statement has teeth: the program without the complement of the prefix mask is refuted, the program is not"
# On (1, 2, 4, 0) the quote at position 0 opens a region, so the separator at 1 and the line
# break at 2 are not structural; without the complement they would be.
teeth no-complement '(ArrayProgram.mk program.params
    (PrefixXor.scanStmts "x" "q" "s" "m" ++ [.decl "o" (.var "m")]) program.results)' 1 2 4 0

step "the statement has teeth: the program with the outgoing state from bit 30 is refuted, the program is not"
# On (0x80000000, 0, 0, 0) the only quote is at position 31, so bit 31 of the prefix mask is set
# and bit 30 is not.
teeth carry30 '(ArrayProgram.mk program.params program.body
    [.and (.var "sep") (.var "o"), .and (.var "nl") (.var "o"), .shr (.var "m") 30])' 0x80000000 0 0 0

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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 54 ]; then
  echo "expected axiom reports for 54 theorems" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/block_scan.rs
lake exe generate wesl > out/block_scan.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/block_scan.rs out/block_scan.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/block_scan.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/block_scan.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "known values and Lean reference vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the Lean reference vectors and native implementations"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern block_scan=out/libblock_scan.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.native out/vectors_cpu.log '^native comparison: ([0-9]+) blocks, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.texts out/vectors_cpu.log '^chained and in the parallel form over 8 blocks: ([0-9]+) texts, 0 mismatched$'

step "tested claims: the manifest states what the checks above and the record of run-block-scan.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "equals the reference on the $n vector inputs" "equals the reference on the $((n + 1)) vector inputs"

current=""
echo "All block-scan checks passed."

#!/usr/bin/env bash
# Run the checks of the prefix-xor experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs (every Lean process of
# this package under a bound of 4 GiB of virtual memory), the negative control of the
# statement (the program with its last shift amount changed from 16 to 15 must be refuted by
# evaluation, while the same refutation of the program itself must fail), axioms of the
# theorems (none may trust Lean.ofReduceBool), code generation (rust, wesl, vectors,
# manifest), the static cost of the emitted functions against the committed cost.json
# (scripts/cost-check.py, with its negative control), rustc on the emitted Rust and naga on the
# emitted WESL (through the shared checker, whose self-test also rejects a u32 shift by 32 in
# each), the known values and the Lean reference vectors against a Python implementation, and
# the emitted Rust functions against the reference vectors, a native implementation on 2^24
# inputs, and, chained over 8 words, on 2^16 blocks of 256 bits.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-prefix-xor.sh (records/prefix-xor.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/prefix-xor/check.sh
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

step "the statement has teeth: the program with its last shift changed is refuted, the program is not"
mutant='(ArrayProgram.mk ["q", "s"]
    ((scanStmts "x" "q" "s" "m").set 4 (.decl "x5" (.xor (.var "x4") (.shl (.var "x4") 15))))
    program.results)'
for which in mutant program; do
  if [ "$which" = mutant ]; then p="$mutant"; else p="program"; fi
  cat > "out/teeth-$which.lean" <<LEAN
import PrefixXor
open Evidentc.Ir PrefixXor in
example : $p.eval [1, 0] ≠ some (words (prefixXor (1 : BitVec 32) false)) := by
  decide
LEAN
done
if ! (ulimit -v "$mem_kib" && lake env lean out/teeth-mutant.lean) > out/teeth-mutant.log 2>&1; then
  cat out/teeth-mutant.log >&2
  echo "decide did not refute the mutated program on the input (1, 0)" >&2
  exit 1
fi
if (ulimit -v "$mem_kib" && lake env lean out/teeth-program.lean) > out/teeth-program.log 2>&1; then
  echo "decide refuted the program itself on the input (1, 0); the refutation proves nothing" >&2
  exit 1
fi
if ! grep -q "is false" out/teeth-program.log; then
  cat out/teeth-program.log >&2
  echo "the refutation of the program failed, but not because decide found the proposition false" >&2
  exit 1
fi

step "the u64 statement has teeth: program64 with its carry taken from bit 30 is refuted, program64 is not"
mutant64='(ArrayProgram.mk ["q_hi", "q_lo", "s"]
    (scanStmts "l" "q_lo" "s" "m_lo" ++ [.decl "c" (.shr (.var "m_lo") 30)] ++
      scanStmts "h" "q_hi" "c" "m_hi")
    program64.results)'
for which in mutant64 program64; do
  if [ "$which" = mutant64 ]; then p="$mutant64"; else p="program64"; fi
  cat > "out/teeth-$which.lean" <<LEAN
import PrefixXor
open Evidentc.Ir PrefixXor in
set_option maxRecDepth 100000 in
example : $p.eval [U64.hi (0xC0000000 : BitVec 64), U64.lo (0xC0000000 : BitVec 64), 0] ≠
    some (words64 (prefixXor (0xC0000000 : BitVec 64) false)) := by
  decide
LEAN
done
if ! (ulimit -v "$mem_kib" && lake env lean out/teeth-mutant64.lean) > out/teeth-mutant64.log 2>&1; then
  cat out/teeth-mutant64.log >&2
  echo "decide did not refute program64 with the carry from bit 30 on the mask 0xC0000000" >&2
  exit 1
fi
if (ulimit -v "$mem_kib" && lake env lean out/teeth-program64.lean) > out/teeth-program64.log 2>&1; then
  echo "decide refuted program64 itself on the mask 0xC0000000; the refutation proves nothing" >&2
  exit 1
fi
if ! grep -q "is false" out/teeth-program64.log; then
  cat out/teeth-program64.log >&2
  echo "the refutation of program64 failed, but not because decide found the proposition false" >&2
  exit 1
fi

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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 32 ]; then
  echo "expected axiom reports for 32 theorems" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/prefix_xor.rs
lake exe generate wesl > out/prefix_xor.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/prefix_xor.rs out/prefix_xor.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/prefix_xor.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/prefix_xor.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "known values and Lean reference vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the Lean reference vectors and a native implementation"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern prefix_xor=out/libprefix_xor.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.native out/vectors_cpu.log '^native comparison: ([0-9]+) inputs, 0 mismatched$'
python3 "$tc" grab "$rec" vectors_cpu.rs.blocks out/vectors_cpu.log '^chained over 8 words: ([0-9]+) blocks, 0 mismatched$'

step "tested claims: the manifest states what the checks above and the record of run-prefix-xor.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector inputs" "the $((n + 1)) vector inputs"

current=""
echo "All prefix-xor checks passed."

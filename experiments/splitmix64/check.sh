#!/usr/bin/env bash
# Run the checks of the splitmix64 experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh),
# evident-std and the shared evidentc library each on its own, proofs (every Lean process under
# a bound of 4 GiB of virtual memory, with the negative control that evaluating the rewrite in
# the kernel exceeds it), axioms of the
# theorems (none may trust Lean.ofReduceBool), code generation (rust, wesl, vectors,
# manifest), the static cost of the emitted function against the committed cost.json
# (scripts/cost-check.py, with its negative control), the rewrites that the manifest records
# against the declarations of the emitted code (scripts/rewrites-check.py, with its negative
# control), rustc on the emitted Rust and naga on
# the emitted WESL (through the shared checker; each also with a u32 shift by 32 that must be
# rejected), the known values and the Lean reference vectors against a Python implementation,
# and the emitted Rust function against the known values, the reference vectors and a native
# u64 implementation on 2^25 states.
# Last, tested claims: the manifest must state what these checks observe (tool versions,
# counts; out/tested-claims.json) and the committed record of
# experiments/gpu-conformance/run-splitmix64.sh (records/splitmix64.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/splitmix64/check.sh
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
# (ulimit -v, in KiB). `Splitmix64.nextRewritten` names the rewritten program and theorems
# state facts about the name; with a rewrite whose first component the kernel could only reach
# by evaluating the whole rewrite, checking those theorems ran out of 8 GB.
mem_kib=4194304
step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)
# A cached build would skip the module; elaborate it again under the same bound.
(ulimit -v "$mem_kib" && lake env lean Splitmix64/Kernel.lean)

step "memory bound has teeth: deciding nextRewritten.checked by evaluation in the kernel exceeds it"
cat > out/kernel-decide.lean <<'LEAN'
import Splitmix64
example : Splitmix64.nextRewritten.checked = true := by decide +kernel
LEAN
if (ulimit -v "$mem_kib" && lake env lean out/kernel-decide.lean) > out/kernel-decide.log 2>&1; then
  echo "decide +kernel on nextRewritten.checked succeeded within the bound; the negative control has no teeth" >&2
  exit 1
fi
if ! grep -q "out of memory" out/kernel-decide.log; then
  cat out/kernel-decide.log >&2
  echo "decide +kernel on nextRewritten.checked failed, but not by running out of memory" >&2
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
if [ "$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms')" -ne 41 ]; then
  echo "expected axiom reports for 41 theorems" >&2
  exit 1
fi

step "code generation (rust, wesl, vectors, manifest)"
lake exe generate rust > out/splitmix64.rs
lake exe generate wesl > out/splitmix64.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
for f in out/splitmix64.rs out/splitmix64.wesl out/vectors.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "static cost: the committed cost.json equals the generator's (scripts/cost-check.py)"
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json

step "rewrites: the member rewrites of the manifest names the declarations of the emitted code (scripts/rewrites-check.py)"
python3 ../../scripts/rewrites-check.py out/manifest.json out/splitmix64.rs out/splitmix64.wesl

step "rustc compiles the emitted Rust (printed from the Rust AST; shared checker, full library build)"
bash "$checker" rust out out/splitmix64.rs
# Teeth: the same file with its first shift amount replaced by 32 must be rejected.
bash "$checker" rust-shift32 out out/splitmix64.rs

step "naga validates the emitted WESL as WGSL (printed from the WGSL AST; shared checker)"
bash "$checker" wgsl out/splitmix64.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
# Teeth: the same file with its first shift amount replaced by 32u must be rejected.
bash "$checker" wgsl-shift32 out out/splitmix64.wesl

step "known values and Lean reference vectors against a Python implementation"
python3 check_vectors.py out/vectors.txt | tee out/check_vectors.log
python3 "$tc" grab "$rec" check_vectors.py.count out/check_vectors.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "emitted Rust against the known values, the Lean reference vectors and a native u64 implementation"
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern splitmix64=out/libsplitmix64.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.count out/vectors_cpu.log '^reference vectors matched.*: ([0-9]+)$'
python3 "$tc" grab "$rec" vectors_cpu.rs.native out/vectors_cpu.log '^native u64 comparison: ([0-9]+) states, 0 mismatched$'

step "tested claims: the manifest states what the checks above and the record of run-splitmix64.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vectors that vectors_cpu.rs matched must fail.
n=$(sed -n 's/^reference vectors matched.*: //p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n vector states" "the $((n + 1)) vector states"

current=""
echo "All splitmix64 checks passed."

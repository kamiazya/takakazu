#!/usr/bin/env bash
# Run the checks of the u64-native experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core and
# evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); code
# generation (the Rust functions with native u64 and with pairs, the WESL functions, the
# vectors, the manifest, and the native functions printed with four faults); rustc on both Rust
# files and naga on the WESL (through the shared checker, the pair files also with a u32 shift
# by 32 that must be rejected); the three ASTs of mix and of the seeding evaluated in Lean against the
# reference on the vectors; the compiled native and pair functions against the vectors; the
# negative controls: the native functions printed with the carry of each addition dropped,
# with the words of each literal exchanged, with the words of each parameter exchanged on entry,
# and with the bits that each shift moves between the words dropped, must each differ from the
# reference on the vectors. The kernels are SplitMix64's mix, its first two outputs and (phase
# 2) the xorshift64 step. Last, tested claims: the manifest must state what these checks observed
# (out/tested-claims.json) and the committed record of bench.sh (records/timing.json, and records/timing-phase2.json for phase 2), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; copies with a wrong
# count and a wrong ratio must fail that verification. The times themselves are not measured
# here (bench.sh, by hand).
#
# Usage: bash experiments/u64-native/check.sh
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

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 41 <<<"$axioms"

step "code generation (rust native and pairs, wesl, vectors, manifest, native with faults)"
lake exe generate rust native > out/u64_native.rs
lake exe generate rust pairs > out/u64_pairs.rs
lake exe generate wesl > out/u64_pairs.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
lake exe generate rust fault nocarry > out/nocarry.rs
lake exe generate rust fault swap > out/swap.rs
lake exe generate rust fault rotparams > out/rotparams.rs
lake exe generate rust fault splitshift > out/splitshift.rs
for f in out/u64_native.rs out/u64_pairs.rs out/u64_pairs.wesl out/vectors.txt out/manifest.json \
    out/nocarry.rs out/swap.rs out/rotparams.rs out/splitshift.rs; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rewrites: the member rewrites of the manifest names the declarations of the emitted pair code (scripts/rewrites-check.py)"
python3 ../../scripts/rewrites-check.py out/manifest.json out/u64_pairs.rs out/u64_pairs.wesl

step "rustc compiles the emitted Rust, native and pairs (shared checker, full library build)"
bash "$checker" rust out out/u64_native.rs out/u64_pairs.rs
# Teeth: the pair file with its first u32 shift amount replaced by 32 must be rejected. (The
# native file shifts u64 values, for which 32 is a valid amount.)
bash "$checker" rust-shift32 out out/u64_pairs.rs

step "naga validates the emitted WESL as WGSL (shared checker)"
bash "$checker" wgsl out/u64_pairs.wesl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
bash "$checker" wgsl-shift32 out out/u64_pairs.wesl

step "the native Rust, pair Rust and WGSL ASTs of mix and of the seeding, evaluated in Lean, against the reference"
lake exe generate check-asts | tee out/check-asts.log
python3 "$tc" grab "$rec" check-asts.mix out/check-asts.log '^mix: .* on ([0-9]+) of [0-9]+ states$'
python3 "$tc" grab "$rec" check-asts.seed out/check-asts.log '^seed: .* on ([0-9]+) of [0-9]+ states$'

step "the compiled native and pair Rust functions against the vectors"
rustc --edition=2021 -Dwarnings -C opt-level=3 vectors_cpu.rs \
  --extern u64_native=out/libu64_native.rlib --extern u64_pairs=out/libu64_pairs.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt | tee out/vectors_cpu.log
python3 "$tc" grab "$rec" vectors_cpu.rs.states out/vectors_cpu.log '^[a-z]+ [a-z]+: ([0-9]+) states, 0 mismatched$'

# A native file printed with a fault, linked into vectors_cpu.rs in place of the native crate:
# vectors_cpu must fail, and the line of each kernel is recorded.
fault() {
  local f=$1
  mkdir -p "out/fault-$f"
  rustc --edition=2021 --crate-type lib --crate-name u64_native --cap-lints allow -C opt-level=3 \
    "out/$f.rs" -o "out/fault-$f/libu64_native.rlib"
  rustc --edition=2021 -Dwarnings -C opt-level=3 vectors_cpu.rs \
    --extern u64_native="out/fault-$f/libu64_native.rlib" --extern u64_pairs=out/libu64_pairs.rlib \
    -o "out/vectors_cpu_$f"
  if "./out/vectors_cpu_$f" out/vectors.txt > "out/vectors_cpu_$f.log"; then
    cat "out/vectors_cpu_$f.log" >&2
    echo "the native functions printed with the fault $f matched every vector" >&2
    exit 1
  fi
  cat "out/vectors_cpu_$f.log"
  for k in mix seed xorshift; do
    python3 "$tc" grab "$rec" "$f.$k" "out/vectors_cpu_$f.log" "^$k native: [0-9]+ states, ([0-9]+) mismatched$"
  done
}

step "negative control: the native functions with the carry of every addition dropped differ from the reference"
fault nocarry
# mix has no addition, so this fault leaves it unchanged; the seeding function must differ.
grep -qx "mix native: [0-9]* states, 0 mismatched" out/vectors_cpu_nocarry.log
grep -q "^seed native: [0-9]* states, [1-9][0-9]* mismatched$" out/vectors_cpu_nocarry.log
grep -qx "xorshift native: [0-9]* states, 0 mismatched" out/vectors_cpu_nocarry.log

step "negative control: the native functions with the words of every literal exchanged differ from the reference"
fault swap
grep -q "^mix native: [0-9]* states, [1-9][0-9]* mismatched$" out/vectors_cpu_swap.log
grep -q "^seed native: [0-9]* states, [1-9][0-9]* mismatched$" out/vectors_cpu_swap.log
# The xorshift64 step has no literal, so this fault leaves it unchanged.
grep -qx "xorshift native: [0-9]* states, 0 mismatched" out/vectors_cpu_swap.log

for f in rotparams splitshift; do
  step "negative control: the native functions printed with the fault $f differ from the reference, each kernel"
  fault "$f"
  for k in mix seed xorshift; do
    grep -q "^$k native: [0-9]* states, [1-9][0-9]* mismatched$" "out/vectors_cpu_$f.log"
  done
done

step "tested claims: the manifest states what the checks above and the record of bench.sh observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the vector states, and with a wrong ratio of the
# timing record, must each fail.
n=$(sed -n 's/^mix native: \([0-9]*\) states.*/\1/p' out/vectors_cpu.log)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json cpu_matches_reference \
  "the $n states of each kernel" "the $((n + 1)) states of each kernel"
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json native_time "(ratio 0.97)" "(ratio 0.98)"
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json native_time_phase2 "(ratio 0.99)" "(ratio 1.00)"

current=""
echo "All u64-native checks passed."

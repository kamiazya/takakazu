#!/usr/bin/env bash
# Run the checks of the target-capabilities-models experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code; evident-std and the shared
# evidentc library each on its own; the proofs (Lean core, evidentc, target-capabilities and
# the libraries of xoshiro128-output and tile-pattern, no mathlib, every Lean process under a
# bound of 3 GiB of resident memory); no native_decide; the axioms of the theorems (none may
# trust Lean.ofReduceBool); the text that the adapters print against the text of the existing
# checked lowerings; rustc and naga on what the adapters emit; the diagnostics of a WGSL backend
# without rotation; and the tested claims of the manifest.
#
# Usage: bash experiments/target-capabilities-models/check.sh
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

# rustc and naga are required too; the self-test of the shared checker fails with exit code
# 127 if either is missing.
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
python3 -I ../../scripts/check-axioms.py check --count 8 <<<"$axioms"

step "report: the adapters' output, the existing lowerings' output, the diagnostics, the manifest"
for c in rust-adapter rust-existing wgsl-adapter wgsl-existing diagnostics manifest; do
  lake exe report "$c" > "out/$c.txt"
  [ -s "out/$c.txt" ] || { echo "empty output: report $c" >&2; exit 1; }
done
cp out/rust-adapter.txt out/adapter_models.rs
cp out/wgsl-adapter.txt out/adapter_models.wgsl

step "the adapters print the same text as the existing checked lowerings (Ir.Program.toRust?, Ir.Program.toWgsl?)"
# Both sides go through the same printers, from ASTs that the theorems of Models.lean prove
# equal: this shows that the report is wired to the adapters and to the existing lowerings, not
# more. It does not compare with the files the generators of xoshiro128-output and tile-pattern
# emit (their templates and doc comments).
diff -u out/rust-existing.txt out/rust-adapter.txt
diff -u out/wgsl-existing.txt out/wgsl-adapter.txt
functions=$(grep -c '^pub fn ' out/rust-adapter.txt)
[ "$functions" -eq "$(grep -c '^fn ' out/wgsl-adapter.txt)" ] \
  || { echo "the Rust and WGSL files have different numbers of functions" >&2; exit 1; }
python3 "$tc" set "$rec" compare.functions "$functions"

step "rustc compiles what the Rust adapter emits (shared checker)"
bash "$checker" rust out out/adapter_models.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"

step "naga validates what the WGSL adapter emits (shared checker)"
bash "$checker" wgsl out/adapter_models.wgsl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "diagnostics: the WGSL backend without rotation rejects xoshiro128++ and accepts tile-pattern"
for line in \
  'xoshiro128pp_output, WGSL without rotation: rejected: TargetCapabilities.Diagnostic.unsupported (TargetCapabilities.Target.wgsl) (TargetCapabilities.Op.rotl)' \
  'tile_pattern_word, WGSL without rotation: accepted'; do
  grep -qF -- "$line" out/diagnostics.txt || { cat out/diagnostics.txt >&2; echo "missing: $line" >&2; exit 1; }
done

step "tested claims: the manifest states what the checks above observed"
cp out/manifest.txt out/manifest.json
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong number of compared functions must fail.
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json adapters_same_text \
  "the $functions functions" "the $((functions + 1)) functions"

current=""
echo "All target-capabilities-models checks passed."

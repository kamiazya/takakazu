#!/usr/bin/env bash
# Run the checks of the target-capabilities experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code; evident-std and the shared
# evidentc library each on its own; the proofs (Lean core and evidentc, no mathlib, every Lean
# process under a bound of 3 GiB of resident memory); no native_decide; the axioms of the
# theorems (none may trust Lean.ofReduceBool); rustc and naga on what the adapters emit for the
# programs of the capability difference; the negative control on emitted source
# (the program each adapter rejects, printed through the unchecked lowering, must be rejected
# by the tool for the stated reason; and x << 40, which both adapters reject for its amount
# bound, by both tools); the diagnostics; the same for the program of no result word
# of the second family (ArrayProgram); and the tested claims of the manifest.
#
# Usage: bash experiments/target-capabilities/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 178 <<<"$axioms"

step "report: the difference programs through the adapters and the unchecked lowerings, the diagnostics, the manifest"
for c in rust-difference wgsl-difference rust-rejected wgsl-rejected diagnostics \
  array-rust-difference array-wgsl-rejected array-diagnostics shift-far-rust shift-far-wgsl \
  manifest; do
  lake exe report "$c" > "out/$c.txt"
  [ -s "out/$c.txt" ] || { echo "empty output: report $c" >&2; exit 1; }
done
cp out/rust-difference.txt out/rotl_zero.rs
cp out/rust-rejected.txt out/useless_comparison.rs
cp out/wgsl-difference.txt out/useless_comparison.wgsl
cp out/wgsl-rejected.txt out/rotl_zero.wgsl
cp out/array-rust-difference.txt out/empty_results.rs
cp out/array-wgsl-rejected.txt out/empty_results.wgsl
cp out/shift-far-rust.txt out/shift_far.rs
cp out/shift-far-wgsl.txt out/shift_far.wgsl

step "rustc compiles what the Rust adapter emits for x rotated by 0 (shared checker)"
bash "$checker" rust out out/rotl_zero.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"

step "naga validates what the WGSL adapter emits for x < 0 ? x : 1 (shared checker)"
bash "$checker" wgsl out/useless_comparison.wgsl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

# expect_rejected LOG PATTERN COMMAND...: COMMAND must fail, not for a missing tool (exit code
# 127), and write PATTERN to LOG.
expect_rejected() {
  local log="$1" pattern="$2" rc=0
  shift 2
  "$@" > "$log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] || [ "$rc" -eq 127 ] || ! grep -q -- "$pattern" "$log"; then
    cat "$log" >&2
    echo "not rejected as expected (exit code $rc, expected the message: $pattern): $*" >&2
    exit 1
  fi
}

step "negative control: the program the WGSL adapter rejects (x rotated by 0), printed through the unchecked lowering, is rejected by naga"
expect_rejected out/rotl_zero.wgsl.log "Shift amount exceeds the bit width" \
  bash "$checker" wgsl out/rotl_zero.wgsl

step "negative control: the program the Rust adapter rejects (x < 0 ? x : 1), printed through the unchecked lowering, is rejected by rustc -Dwarnings"
expect_rejected out/useless_comparison.rs.log "comparison is useless due to type limits" \
  bash "$checker" rust out out/useless_comparison.rs

step "negative control: x << 40, valid for the IR and rejected by both adapters for its amount bound (Scope.rustAndWgsl), printed through the unchecked Rust lowering, is rejected by rustc -Dwarnings"
expect_rejected out/shift_far.rs.log "attempt to shift left by \`40_u32\`, which would overflow" \
  bash "$checker" rust out out/shift_far.rs

step "negative control: the same program, printed through the unchecked WGSL lowering, is rejected by naga"
expect_rejected out/shift_far.wgsl.log "Shift amount exceeds the bit width" \
  bash "$checker" wgsl out/shift_far.wgsl

step "diagnostics: each rejection names the operation and the reason"
for line in \
  'rotl_zero, Rust: accepted' \
  'rotl_zero, WGSL: rejected: TargetCapabilities.Diagnostic.illegal' \
  'reason := TargetCapabilities.Reason.wgslRotationEmulation' \
  'useless_comparison, WGSL: accepted' \
  'useless_comparison, Rust: rejected: TargetCapabilities.Diagnostic.illegal' \
  'reason := TargetCapabilities.Reason.rustUselessComparison'; do
  grep -qF -- "$line" out/diagnostics.txt || { cat out/diagnostics.txt >&2; echo "missing: $line" >&2; exit 1; }
done

step "rustc compiles what the Rust lowering of the array family emits for the program of no result word (shared checker)"
bash "$checker" rust out out/empty_results.rs

step "negative control: the array program the WGSL lowering rejects (no result word), printed through the unchecked lowering, is rejected by naga"
expect_rejected out/empty_results.wgsl.log "array element count must be positive" \
  bash "$checker" wgsl out/empty_results.wgsl

step "array diagnostics: each rejection names the operation and the reason"
for line in \
  'empty_results, Rust: accepted' \
  'empty_results, WGSL: rejected: { op := TargetCapabilities.Op.results, reason := TargetCapabilities.Reason.wgslEmptyArray }' \
  'shadow_param, Rust: accepted' \
  'shadow_param, WGSL: rejected: { op := TargetCapabilities.Op.bindings, reason := TargetCapabilities.Reason.wgslRedeclaration }'; do
  grep -qxF -- "$line" out/array-diagnostics.txt || { cat out/array-diagnostics.txt >&2; echo "missing: $line" >&2; exit 1; }
done

step "tested claims: the manifest states what the checks above observed"
cp out/manifest.txt out/manifest.json
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another rustc version must fail.
v=$(rustc --version | cut -d' ' -f2)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json invalid_source_rejected \
  "rustc $v" "rustc $v.0"
# Teeth: the array claim with another naga version must fail.
n=$(naga --version)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json array_invalid_source_rejected \
  "naga $n" "naga $n.0"

current=""
echo "All target-capabilities checks passed."

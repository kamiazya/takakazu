#!/usr/bin/env bash
# Run the checks of the transform-composition experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code; evident-std and the shared
# evidentc library each on its own; the proofs (Lean core and evidentc, no mathlib, every Lean
# process under a bound of 3 GiB of resident memory), with the elaboration controls of
# TransformComposition/Negative.lean (#guard_msgs); a copy of those controls in which the
# mismatched composition is made to fit, which must fail; no native_decide; the axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem named by a proven claim listed
# in Axioms.lean; rustc and naga on what the checked chains emit for the sample program, its
# text equal to that of the existing route and different from the lowering without the
# rewrite; the diagnostics of the chains for x rotated by 0; and the tested claims of the
# manifest.
#
# Usage: bash experiments/transform-composition/check.sh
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
rm -rf out
mkdir -p out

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

step "lake build (checks the proofs and the elaboration controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build
python3 "$tc" grab "$rec" lean <(lake env lean --version) '^Lean \(version ([0-9.]+),'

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

step "teeth of the elaboration controls: with the mismatched composition made to fit, #guard_msgs must fail"
sed 's/(rustLower "f").comp (wgslLower "f")/rewritePass.comp (wgslLower "f")/' \
  TransformComposition/Negative.lean > out/NegativeTeeth.lean
cmp -s TransformComposition/Negative.lean out/NegativeTeeth.lean && { echo "the control changed nothing" >&2; exit 1; }
expect_rejected out/NegativeTeeth.log "does not match" \
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/NegativeTeeth.lean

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
python3 -I ../../scripts/check-axioms.py check --count 39 <<<"$axioms"

step "report: what the chains emit for the sample program, the existing route, the lowering without the rewrite, the diagnostics, the manifest"
for c in rust wgsl rust-route wgsl-route rust-unrewritten wgsl-unrewritten rejected manifest; do
  lake exe report "$c" > "out/$c.txt"
  [ -s "out/$c.txt" ] || { echo "empty output: report $c" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.txt Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(TransformComposition\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the chains emit the text of the existing route, and the rewrite changed the sample program"
cmp out/rust.txt out/rust-route.txt
cmp out/wgsl.txt out/wgsl-route.txt
if cmp -s out/rust.txt out/rust-unrewritten.txt || cmp -s out/wgsl.txt out/wgsl-unrewritten.txt; then
  echo "the rewrite changed nothing on the sample program" >&2; exit 1
fi
cp out/rust.txt out/sample.rs
cp out/wgsl.txt out/sample.wgsl

step "rustc compiles what the Rust chain emits (shared checker)"
bash "$checker" rust out out/sample.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "naga validates what the WGSL chain emits (shared checker)"
bash "$checker" wgsl out/sample.wgsl
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "diagnostics: both chains refuse x rotated by 0 with the message of the check"
for line in 'rotl_zero, Rust chain: rejected: a shift amount is 32 or more' \
  'rotl_zero, WGSL chain: rejected: a shift amount is 32 or more'; do
  grep -qF -- "$line" out/rejected.txt || { cat out/rejected.txt >&2; echo "missing: $line" >&2; exit 1; }
done

step "tested claims: the manifest states what the checks above observed"
cp out/manifest.txt out/manifest.json
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another rustc version must fail.
v=$(rustc --version | cut -d' ' -f2)
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json emitted_code \
  "rustc $v --edition" "rustc $v.0 --edition"

current=""
echo "All transform-composition checks passed."

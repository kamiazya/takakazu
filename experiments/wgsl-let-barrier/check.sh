#!/usr/bin/env bash
# Run the checks of the wgsl-let-barrier experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std, the shared evidentc library, wgsl-reassociation and the experiments it
# requires, each on its own, each build timed into out/build.json (measure.py); the proofs (Lean
# core, evidentc and wgsl-reassociation, no mathlib, every Lean process under a bound of 3 GiB
# of resident memory); no native_decide; the axioms of the theorems (none may trust
# Lean.ofReduceBool); the search for the visible set V against its committed record, with the
# inputs of V (i) against wgsl-reassociation's record; the generator (Rust, WGSL, manifest),
# naga on every printed WGSL file; the CPU checks (check_cpu.rs with the pinned rustc: Rust O
# and S, Rust and Lean on V, controls C2 and C4) against records/cpu-check.json; and the rules
# of tested-claims.txt on the manifest. It does not use a GPU.
#
# Usage: bash experiments/wgsl-let-barrier/check.sh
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

for tool in lake python3 rustc naga; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out/wgsl records
here=$(pwd)
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec" out/build.json out/wgsl/*.wgsl

# `lake build` (with no other argument) is timed: measure.py runs it and writes its cost (wall
# time, peak resident set size, exit code, toolchain, CPU, date) into out/build.json, under the
# name of the package being built. out/ is not tracked: a run does not change the committed
# records/build.json, which is the record of one run from a state with no build output. Every
# other use of lake runs it unchanged.
# The function puts the build under the memory bound (rss_kib, below), so a call of `lake build`
# alone needs no bound of its own.
lake() {
  if [ "$#" -eq 1 ] && [ "$1" = build ]; then
    $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- python3 -I "$here/measure.py" "$here/out/build.json" - . -- lake build
  else
    command lake "$@"
  fi
}

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of evident-std alone (std/, Lean core only), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../../std && lake build)

step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && lake build)

step "lake build of wgsl-reassociation and the experiments it requires, each alone, every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../two-sum && lake build)
(cd ../fixed-point && lake build)
(cd ../posterize-f32 && lake build)
(cd ../f32-transcendentals && lake build)
(cd ../dimensioned-quantities && lake build)
(cd ../wgsl-reassociation && lake build)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
lake build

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
python3 -I ../../scripts/check-axioms.py check --count 16 <<<"$axioms"

step "search for the visible set V (lake exe search) equals records/search.json"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe search > out/search.json
cmp out/search.json records/search.json
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe search text > out/visible.txt

step "the inputs of V (i) are those of ../wgsl-reassociation/records/control-search.json"
python3 -I - out/search.json ../wgsl-reassociation/records/control-search.json <<'EOF'
import json, sys
ours = {o["function"]: o["visible_i"] for o in map(json.loads, open(sys.argv[1])) if "function" in o}
theirs = json.load(open(sys.argv[2]))
want = {"cube": [theirs["C1"]["inputs"]], "cube_tenth": [theirs["C1"]["inputs"]],
        "sum_lit": [theirs["C2"]["inputs"]], "fast_two_sum_err": [theirs["C5"]["inputs"]],
        "cube_lit_diff": []}
if ours != want:
    sys.exit(f"V (i) differs from wgsl-reassociation's record: {ours} != {want}")
print("V (i) agrees with wgsl-reassociation's record")
EOF

step "generator: Rust, WGSL, manifest"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust > out/let_barrier.rs
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate wgsl out/wgsl
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate manifest > out/manifest.json

step "naga accepts every printed WGSL file"
naga --version | tee out/naga-version.txt
n=0
for f in out/wgsl/*.wgsl; do
  naga "$f" > /dev/null
  n=$((n + 1))
done
echo "naga accepted $n WGSL files"
[ "$n" -eq 20 ] || { echo "expected 20 WGSL files (O and S of 10 functions), found $n" >&2; exit 1; }

step "CPU checks (check_cpu.rs, rustc -O): Rust O and S, Rust and Lean on V, C2, C4; equal to records/cpu-check.json"
rustc --version | tee out/rustc-version.txt
rustc --edition=2021 -O -D warnings check_cpu.rs -o out/check_cpu
./out/check_cpu out/visible.txt > out/cpu-check.json
cmp out/cpu-check.json records/cpu-check.json

step "tested claims: the manifest states what the checks observed"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version > out/lean-version.txt
python3 -I "$tc" grab "$rec" lean.host out/lean-version.txt '^Lean \(version [0-9.]+, ([^,]+),'
python3 -I "$tc" grab "$rec" rustc.version out/rustc-version.txt '^rustc ([0-9.]+) '
python3 -I "$tc" set "$rec" cpu.functions "$(grep -c '^{"function"' out/cpu-check.json)"
python3 -I "$tc" grab-all "$rec" cpu. out/cpu-check.json \
  '^\{"function": "(?P<key>[a-z0-9_]+)", "v": (?P<v>[0-9]+), "g": (?P<g>[0-9]+), "r": (?P<r>[0-9]+), "compared": (?P<compared>[0-9]+), "nan": (?P<nan>[0-9]+), "nan_differ": [0-9]+, "mismatched": (?P<mismatched>[0-9]+), "lean_o_mismatched": (?P<lean_o>[0-9]+), "lean_s_mismatched": (?P<lean_s>[0-9]+)\}$'
for k in v v_differ vg_differ vg_admitted vg_contraction_candidates; do
  python3 -I "$tc" grab "$rec" "c2a.$k" out/cpu-check.json "^\\{\"control\": \"C2a\", .*\"$k\": ([0-9]+),.*\"pass_section_3_7\": true,"
done
python3 -I "$tc" grab "$rec" c2a.pass_section_5_4 out/cpu-check.json '^\{"control": "C2a", .*"pass_section_5_4": ([a-z]+)\}$'
python3 -I "$tc" grab-all "$rec" c2b. out/cpu-check.json \
  '^\{"control": "C2b(?P<key>[1-4])", "items": (?P<items>[0-9]+), "rule": "verdict: (?P<verdict>[a-z: ]+);.*"pass": true\}$'
python3 -I "$tc" grab "$rec" c4.low out/cpu-check.json '"cube_tenth_values": \["(0x[0-9a-f]{8})", "0x[0-9a-f]{8}"\].*"pass": true'
python3 -I "$tc" grab "$rec" c4.high out/cpu-check.json '"cube_tenth_values": \["0x[0-9a-f]{8}", "(0x[0-9a-f]{8})"\].*"pass": true'
python3 -I "$tc" grab "$rec" c4.tree out/cpu-check.json '"fast_two_sum_err_tree": "(0x[0-9a-f]{8})".*"pass": true'
python3 -I "$tc" grab "$rec" c4.zero out/cpu-check.json '"zero_class": "([A-Za-z]+)", "pass": true'
python3 -I "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Negative control: a manifest that states another count must fail the verification.
python3 -I "$tc" teeth "$rec" tested-claims.txt out/manifest.json let_split_cpu_bits \
  "agree on 31457474 inputs" "agree on 31457473 inputs"

current=""
echo "All wgsl-let-barrier checks passed."

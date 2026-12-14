#!/usr/bin/env bash
# Run the checks of the wgsl-reassociation experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std, the shared evidentc library and the experiments whose functions are
# examined, each on its own, each build timed into out/build.json (measure.py); the proofs
# (Lean core and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident
# memory); no native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool);
# the search for the inputs of the controls, against its committed record; the generator
# (exposure, controls, manifest) against the independent oracle check_exposure.py, whose output
# must equal the committed records/exposure.json; and the rules of tested-claims.txt on the
# manifest (the tested claim states what the checks observed).
#
# Usage: bash experiments/wgsl-reassociation/check.sh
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

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out records
here=$(pwd)
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec" out/build.json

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

step "lake build of the experiments whose functions are examined, each alone, every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../two-sum && lake build)
(cd ../fixed-point && lake build)
(cd ../posterize-f32 && lake build)
(cd ../f32-transcendentals && lake build)
(cd ../dimensioned-quantities && lake build)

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
python3 -I ../../scripts/check-axioms.py check --count 15 <<<"$axioms"

step "search for the inputs of the controls (lake exe search) equals records/control-search.json"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe search > out/control-search.json
cmp out/control-search.json records/control-search.json

step "generator: exposure, controls, manifest"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate exposure > out/exposure.jsonl
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate controls > out/controls.jsonl
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate manifest > out/manifest.json

step "the oracle check_exposure.py agrees with the generator; its output equals records/exposure.json"
python3 -I check_exposure.py out/exposure.jsonl out/controls.jsonl > out/exposure.json 2> out/oracle.log
cat out/oracle.log
cmp out/exposure.json records/exposure.json

step "tested claims: the manifest states what the checks observed"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version > out/lean-version.txt
python3 -I "$tc" grab "$rec" lean.version out/lean-version.txt '^Lean \(version ([0-9.]+),'
python3 -I "$tc" grab "$rec" lean.host out/lean-version.txt '^Lean \(version [0-9.]+, ([^,]+),'
python3 -I "$tc" grab "$rec" exposure.functions out/oracle.log '^functions ([0-9]+) agree'
python3 -I "$tc" grab "$rec" exposure.agree out/oracle.log '^functions [0-9]+ agree ([0-9]+) '
python3 -I "$tc" grab "$rec" exposure.exposed out/oracle.log ' exposed ([0-9]+) exposed_inlined'
python3 -I "$tc" grab "$rec" exposure.exposed_inlined out/oracle.log 'exposed_inlined ([0-9]+)$'
python3 -I "$tc" grab "$rec" exposure.controls out/oracle.log '^controls ([0-9]+) of 6 as expected; mutant oracle disagrees on C4: yes$'
python3 -I "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Negative control: a manifest that states another count must fail the verification.
python3 -I "$tc" teeth "$rec" tested-claims.txt out/manifest.json exposure_application \
  "agree on 12 of 12" "agree on 11 of 12"

current=""
echo "All wgsl-reassociation checks passed."

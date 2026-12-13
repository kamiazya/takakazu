#!/usr/bin/env bash
# Run the checks of the cardinality-bounds experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the manifest;
# the independent complete search of exhaustive.py and its controls; and the tested claims of
# the manifest against what the search observed.
#
# Usage: bash experiments/cardinality-bounds/check.sh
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
# reserves address space, which counts against the bound of virtual memory below. Two arenas keep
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

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it).
rss_kib=3145728
vm_kib=67108864  # 64 GiB of virtual memory: only a stop for a runaway allocation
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
python3 -I ../../scripts/check-axioms.py check --count 16 <<<"$axioms"

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -f "$rec"

step "manifest"
lake exe generate manifest > out/manifest.json
python3 -I -c 'import json, sys; json.load(open(sys.argv[1]))' out/manifest.json

step "independent complete search of the two universes (H3; exhaustive.py, not from the Lean code)"
python3 -I exhaustive.py | tee out/exhaustive.log
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" grab-all "$rec" exh. out/exhaustive.log \
  '^(?P<key>[AB]): (?P<members>[0-9]+) members, largest feasible size (?P<size>[0-9]+), witness valid, cover valid$'

step "controls of the search (C6): bad certificates rejected, a wrong expected value fails"
python3 -I exhaustive.py --controls | tee out/exhaustive-controls.log
python3 "$tc" grab "$rec" ctl.rejected out/exhaustive-controls.log \
  '^controls: ([0-9]+) of [0-9]+ bad witnesses rejected, bad cover rejected$'
if python3 -I exhaustive.py --expect A=7 > out/exhaustive-wrong.log 2>&1; then
  cat out/exhaustive-wrong.log >&2
  echo "the search accepted a wrong expected value (7 in universe A)" >&2
  exit 1
fi

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong largest size must fail.
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json exhaustive_values \
  "largest feasible size of 8 in universe A" "largest feasible size of 9 in universe A"

current=""
echo "All cardinality-bounds checks passed."

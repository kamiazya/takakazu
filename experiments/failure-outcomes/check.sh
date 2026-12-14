#!/usr/bin/env bash
# Run the checks of the failure-outcomes experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the dependency boundary
# (this package requires evidentc only, and its modules import only Lean core, evidentc and
# each other; a sample import of mathlib must be refused); the proofs (every Lean process under
# a bound of 3 GiB of resident memory), including the falsification controls of
# FailureOutcomes/Controls.lean and FailureOutcomes/DslExamples.lean, which are theorems; no
# native_decide; and the axioms of the theorems, also of the semantics that moved to evidentc
# (Evidentc.Outcomes; none may trust Lean.ofReduceBool).
#
# Usage: bash experiments/failure-outcomes/check.sh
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

mkdir -p out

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

step "dependency boundary: evidentc only, imports from Lean core, evidentc and this package"
required=$(python3 -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' lakefile.toml)
if [ "$required" != "evidentc" ]; then
  echo "lakefile.toml must require evidentc only, got: $required" >&2
  exit 1
fi
allowed_import='^import[[:space:]]+(Init|Std|Lean|Evidentc|FailureOutcomes)([.[:space:]]|$)'
imports=$(cat FailureOutcomes.lean FailureOutcomes/*.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports outside Lean core, evidentc and this package: $unexpected" >&2
  exit 1
fi
for sample in "import Mathlib.Logic.Basic" "import EvidentStd" "import Evident" "import FailureOutcomesExtra"; do
  if echo "$sample" | grep -Eq "$allowed_import"; then
    echo "the import pattern accepts $sample" >&2
    exit 1
  fi
done
# The semantics and the notation, moved to the evidentc library (Evidentc/Outcomes.lean and
# Evidentc/Outcomes/Dsl.lean), import Lean core only.
core_imports=$(cat ../../Evidentc/Outcomes.lean ../../Evidentc/Outcomes/Dsl.lean | grep -E '^import[[:space:]]' || true)
if echo "$core_imports" | grep -Ev '^import[[:space:]]+Evidentc\.Outcomes$' | grep -q .; then
  echo "Evidentc/Outcomes.lean and Evidentc/Outcomes/Dsl.lean must import only Evidentc.Outcomes: $core_imports" >&2
  exit 1
fi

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
python3 -I ../../scripts/check-axioms.py check --count 116 <<<"$axioms"

current=""
echo "All failure-outcomes checks passed."

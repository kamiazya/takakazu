#!/usr/bin/env bash
# Run the checks of the batch-failures experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the dependency boundary
# (this package requires evidentc only, and its modules import only Lean core,
# Evidentc.Outcomes and each other; a sample import of mathlib must be refused); the proofs (no mathlib, every Lean
# process under a bound of 4 GiB of virtual memory), including the falsification controls of
# BatchFailures/Controls.lean, which are theorems; no native_decide; and the axioms of the
# theorems (none may trust Lean.ofReduceBool).
#
# Usage: bash experiments/batch-failures/check.sh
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

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

mkdir -p out

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=4194304
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "dependency boundary: evidentc only; imports from Lean core, the named modules of Evidentc and this package"
required=$(python3 -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' lakefile.toml)
if [ "$required" != "evidentc" ]; then
  echo "lakefile.toml must require evidentc only, got: $required" >&2
  exit 1
fi
# The modules of the first phase import Evidentc.Outcomes only; those of the second phase
# (Layout, Lowering, LoweringControls) and the generator also the indexed IR and its lowerings,
# and the claims and JSON of the manifest.
allowed_import='^import[[:space:]]+(Init|Std|Lean|Evidentc\.(Outcomes|Ir\.Indexed|Ir\.IndexedLower|Claim|Json)|BatchFailures)([.[:space:]]|$)'
imports=$(cat BatchFailures.lean BatchFailures/*.lean Main.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports outside Lean core, the named modules of Evidentc and this package: $unexpected" >&2
  exit 1
fi
phase1_import='^import[[:space:]]+(Init|Std|Lean|Evidentc\.Outcomes|BatchFailures)([.[:space:]]|$)'
unexpected=$(cat BatchFailures/Batch.lean BatchFailures/Scope.lean BatchFailures/Laws.lean \
  BatchFailures/Aggregate.lean BatchFailures/Controls.lean | grep -E '^import[[:space:]]' | grep -Ev "$phase1_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports of the first-phase modules outside Lean core, Evidentc.Outcomes and this package: $unexpected" >&2
  exit 1
fi
for sample in "import Mathlib.Logic.Basic" "import MonoidScan.Scan" "import FailureOutcomes.Semantics" "import Evidentc.Ir" "import Evidentc.Ir.IndexedRewrite" "import Evidentc.OutcomesExtra" "import BatchFailuresExtra" "import ConformanceHarness.Verdict"; do
  if echo "$sample" | grep -Eq "$allowed_import"; then
    echo "the import pattern accepts $sample" >&2
    exit 1
  fi
done

step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 138 <<<"$axioms"

current=""
echo "All batch-failures checks passed."

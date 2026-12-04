#!/usr/bin/env bash
# Run the checks of the contract-vacuity experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std on its own (Lean core only); the dependency boundary (this package
# requires evident-std only, and its modules import only Lean core, evident-std and each
# other; a sample import of the shared evidentc library must be refused); the proofs (every
# Lean process under a bound of 4 GiB of virtual memory), including the negative controls
# of ContractVacuity/Controls.lean, which are theorems; the axioms of the theorems (none may
# trust Lean.ofReduceBool); and the mutants of mutants.py, each of which must be rejected by
# Lean inside the declarations that it is meant to break, while the same file unmutated
# compiles.
#
# Usage: bash experiments/contract-vacuity/check.sh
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

# The memory bound of every Lean process: 4 GiB of virtual memory (ulimit -v, in KiB).
mem_kib=4194304

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && ulimit -v "$mem_kib" && lake build)

step "dependency boundary: evident-std only, imports from Lean core, evident-std and this package"
# The requirements of lakefile.toml: evident-std only.
required=$(python3 -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' lakefile.toml)
if [ "$required" != "evident-std" ]; then
  echo "lakefile.toml must require evident-std only, got: $required" >&2
  exit 1
fi
# An import outside Lean core (Init, Std, Lean), evident-std and this package is refused.
allowed_import='^import[[:space:]]+(Init|Std|Lean|EvidentStd|ContractVacuity)([.[:space:]]|$)'
imports=$(cat ContractVacuity.lean ContractVacuity/*.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports outside Lean core, evident-std and this package: $unexpected" >&2
  exit 1
fi
# The pattern must refuse an import of the shared evidentc library and of mathlib.
for sample in "import Evidentc" "import Mathlib.Logic.Basic" "import EvidentcExtra"; do
  if echo "$sample" | grep -Eq "$allowed_import"; then
    echo "the import pattern accepts $sample" >&2
    exit 1
  fi
done

step "lake build (checks the proofs and the negative controls), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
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
reports=$(echo "$axioms" | grep -c -e 'depends on axioms' -e 'does not depend on any axioms' || true)
if [ "$reports" -ne 65 ]; then
  echo "expected axiom reports for 65 theorems, got $reports" >&2
  exit 1
fi

step "mutants: each rejected by Lean inside the declarations it is meant to break"
(ulimit -v "$mem_kib" && python3 mutants.py out/mutants) | tee out/mutants.log
grep -qx 'all 10 mutants rejected' out/mutants.log

current=""
echo "All contract-vacuity checks passed."

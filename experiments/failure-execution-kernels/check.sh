#!/usr/bin/env bash
# Run the checks of the failure-execution-kernels experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the dependency boundary
# (this package requires evidentc, failure-execution and failure-outcomes only, and its modules
# import only Lean core, evidentc, FailureExecution, FailureOutcomes and each other; a sample
# import of mathlib must be refused); the proofs (every Lean process of this package, which
# builds experiments/failure-execution and experiments/failure-outcomes as dependencies, under
# a bound of 3 GiB of resident memory), including the falsification controls of
# FailureExecutionKernels/Controls.lean, which are theorems; no native_decide; and the axioms
# of the theorems of this package (none may trust Lean.ofReduceBool); the manifest (`lake exe
# report manifest`): every theorem a proven claim names is listed in Axioms.lean, and the tested
# claim states what the axioms step observed (scripts/tested-claims.py, with a negative control).
# The theorems of failure-execution itself are checked by experiments/failure-execution/check.sh.
#
# Usage: bash experiments/failure-execution-kernels/check.sh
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

# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -rf out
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

step "dependency boundary: evidentc, failure-execution and failure-outcomes only, imports from Lean core, evidentc, FailureExecution, FailureOutcomes and this package"
required=$(python3 -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' lakefile.toml)
if [ "$required" != "evidentc failure-execution failure-outcomes" ]; then
  echo "lakefile.toml must require evidentc, failure-execution and failure-outcomes only, got: $required" >&2
  exit 1
fi
allowed_import='^import[[:space:]]+(Init|Std|Lean|Evidentc|FailureOutcomes|FailureExecution|FailureExecutionKernels)([.[:space:]]|$)'
imports=$(cat FailureExecutionKernels.lean FailureExecutionKernels/*.lean Main.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports outside Lean core, evidentc, FailureExecution, FailureOutcomes and this package: $unexpected" >&2
  exit 1
fi
for sample in "import Mathlib.Logic.Basic" "import EvidentStd" "import FailureExecutionExtra" \
    "import FailureOutcomesExtra" "import FailureExecutionKernelsExtra"; do
  if echo "$sample" | grep -Eq "$allowed_import"; then
    echo "the import pattern accepts $sample" >&2
    exit 1
  fi
done

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build
python3 "$tc" grab "$rec" lean <(lake env lean --version) '^Lean \(version ([0-9.]+),'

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
python3 -I ../../scripts/check-axioms.py check --count 84 <<<"$axioms" | tee out/axioms-check.txt
python3 "$tc" grab "$rec" axiom_reports out/axioms-check.txt '^check-axioms: ([0-9]+) reports accepted;'

step "report: the manifest"
lake exe report manifest > out/manifest.json
[ -s out/manifest.json ] || { echo "empty output: report manifest" >&2; exit 1; }

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(FailureExecutionKernels\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with one report more than were accepted must fail.
n=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["axiom_reports"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json axiom_reports \
  "$n reports accepted" "$((n + 1)) reports accepted"

current=""
echo "All failure-execution-kernels checks passed."

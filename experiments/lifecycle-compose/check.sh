#!/usr/bin/env bash
# Run the checks of the lifecycle-compose experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the dependency boundary
# (this package requires evidentc, stateful-lifecycle, derived-reuse and failure-transitions only,
# and its modules import only Lean core, evidentc, those experiments, heat-grid, tile-pattern and
# each other; a sample import of mathlib must be refused); the proofs (every Lean process of this
# package, which builds the four experiments as dependencies, under a bound of 3 GiB of resident
# memory), including the refuted controls of LifecycleCompose/Controls.lean and the checks of
# LifecycleCompose/FTCheck.lean, which elaborate only if each re-proven theorem has the statement
# of the original; no native_decide; the axioms of the theorems of this package (none may trust
# Lean.ofReduceBool); the rejected controls (each file of negative/ must fail to elaborate, with
# every error on its line marked `rejected:`); the code lines of section 8 of PREREGISTRATION.md
# (count_lines.py, with its self-test), which must equal the table of README.md; the manifest
# (`lake exe report manifest`): every theorem a proven claim names is listed in Axioms.lean, and
# the tested claim states what the axioms step observed (scripts/tested-claims.py, with a negative
# control).
#
# Usage: bash experiments/lifecycle-compose/check.sh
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

step "dependency boundary: evidentc, stateful-lifecycle, derived-reuse and failure-transitions only, imports from Lean core, evidentc, those experiments, heat-grid, tile-pattern and this package"
required=$(python3 -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' lakefile.toml)
if [ "$required" != "evidentc stateful-lifecycle derived-reuse failure-transitions" ]; then
  echo "lakefile.toml must require evidentc, stateful-lifecycle, derived-reuse and failure-transitions only, got: $required" >&2
  exit 1
fi
allowed_import='^import[[:space:]]+(Init|Std|Lean|Evidentc|StatefulLifecycle|DerivedReuse|FailureTransitions|HeatGrid|TilePattern|LifecycleCompose)([.[:space:]]|$)'
imports=$(cat LifecycleCompose.lean LifecycleCompose/*.lean Main.lean negative/*.lean | grep -E '^import[[:space:]]' || true)
unexpected=$(echo "$imports" | grep -Ev "$allowed_import" || true)
if [ -n "$unexpected" ]; then
  echo "imports outside Lean core, evidentc, the four experiments and this package: $unexpected" >&2
  exit 1
fi
for sample in "import Mathlib.Logic.Basic" "import EvidentStd" "import StatefulLifecycleExtra" \
    "import FailureTransitionsExtra" "import LifecycleComposeExtra"; do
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
python3 -I ../../scripts/check-axioms.py check --count 137 <<<"$axioms" | tee out/axioms-check.txt
python3 "$tc" grab "$rec" axiom_reports out/axioms-check.txt '^check-axioms: ([0-9]+) reports accepted;'

step "rejected controls: each file of negative/ fails to elaborate, every error on its line marked rejected:"
found=0
for f in negative/*.lean; do
  found=$((found + 1))
  line=$(grep -n -- '-- rejected:' "$f" | cut -d: -f1)
  if [ -z "$line" ] || [ "$(echo "$line" | wc -l)" -ne 1 ]; then
    echo "$f must mark exactly one line with '-- rejected:'" >&2
    exit 1
  fi
  if out=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean "$f" 2>&1); then
    echo "$f elaborated, but must be rejected" >&2
    exit 1
  fi
  errors=$(echo "$out" | grep -E "^$f:[0-9]+:[0-9]+: error" || true)
  if [ -z "$errors" ]; then
    echo "$f failed without an error of Lean:" >&2
    echo "$out" >&2
    exit 1
  fi
  elsewhere=$(echo "$errors" | grep -Ev "^$f:$line:" || true)
  if [ -n "$elsewhere" ]; then
    echo "$f has errors outside its marked line $line: $elsewhere" >&2
    exit 1
  fi
  echo "$f: rejected at line $line ($(grep -- '-- rejected:' "$f" | sed 's/.*-- rejected: //'))"
done
if [ "$found" -ne 2 ]; then
  echo "expected 2 files in negative/, found $found" >&2
  exit 1
fi

step "code lines (section 8 of PREREGISTRATION.md) equal the table of README.md"
python3 -I count_lines.py --self-test
counts=$(python3 -I count_lines.py LifecycleCompose/*.lean ../failure-transitions/FailureTransitions/Compose.lean \
  ../failure-transitions/FailureTransitions/Parts.lean)
echo "$counts"
while read -r n f; do
  if ! grep -qF "| \`$f\` | $n |" README.md; then
    echo "README.md does not record $n code lines for $f" >&2
    exit 1
  fi
done <<<"$counts"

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
    for name in re.findall(r"(LifecycleCompose\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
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
echo "All lifecycle-compose checks passed."

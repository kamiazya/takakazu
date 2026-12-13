#!/usr/bin/env bash
# Run the checks of the batch-failures experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the dependency boundary
# (this package requires evidentc only, and its modules import only Lean core,
# Evidentc.Outcomes and each other; a sample import of mathlib must be refused); the proofs (no mathlib, every Lean
# process under a bound of 3 GiB of resident memory), including the falsification controls of
# BatchFailures/Controls.lean, which are theorems; no native_decide; and the axioms of the
# theorems (none may trust Lean.ofReduceBool). The second phase (PREREGISTRATION.md, addendum
# B): the generated Rust (rustc) and WGSL (naga, validation only); the reference vectors against
# check_vectors.py, with its negative controls; driver.rs, written here, on the Rust of the batch program and of the
# controls (verdicts pass and fail); and the tested claims of the manifest, with a teeth check.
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

checker=../../scripts/check-generated.sh
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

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
python3 -I ../../scripts/check-axioms.py check --count 145 <<<"$axioms"

step "code generation (rust, wgsl, vectors, manifest)"
gen=out/gen
mkdir -p "$gen"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust > "$gen/batch_failures.rs"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate wgsl > "$gen/batch_failures.wgsl"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate vectors > "$gen/vectors.txt"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate manifest > "$gen/manifest.json"
for f in "$gen/batch_failures.rs" "$gen/batch_failures.wgsl" "$gen/vectors.txt" "$gen/manifest.json"; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash "$checker" rust "$gen" "$gen/batch_failures.rs"

step "naga validates the emitted WGSL (shared checker)"
bash "$checker" wgsl "$gen/batch_failures.wgsl"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"

step "Lean reference vectors against the Python implementation"
python3 -I check_vectors.py "$gen/vectors.txt" | tee "$gen/check_vectors.log"
python3 "$tc" grab "$rec" check_vectors.count "$gen/check_vectors.log" \
  '^Lean reference vectors equal to the Python implementation: ([0-9]+)$'
for k in 0 1 2 3; do
  python3 "$tc" grab "$rec" "check_vectors.mask$k" "$gen/check_vectors.log" \
    "^batches with the mask word $k: ([0-9]+)\$"
done

step "check_vectors.py, negative controls: one changed expected word fails; no vectors fails"
# On the first batch whose mask word is 1 (overflow only), each of the expected words 16 (first
# operand), 24 (second operand), 32 and 33 (status), 40 (value), 48 (mask) and 49 (sentinel) of
# the line with its lowest bit flipped, and the mask word set to 3 (a limit failure reported
# that did not occur), must each make check_vectors.py fail; so must a file with no batch.
python3 - "$gen/vectors.txt" "$gen" <<'PY'
import sys
lines = open(sys.argv[1]).read().splitlines()
no = next(k for k in range(1, len(lines)) if lines[k].split()[48] == "1")
for name, pos, value in [("16", 16, None), ("24", 24, None), ("32", 32, None), ("33", 33, None),
                         ("40", 40, None), ("48", 48, None), ("49", 49, None), ("mask3", 48, 3)]:
    words = lines[no].split()
    words[pos] = str(int(words[pos]) ^ 1 if value is None else value)
    out = lines[:no] + [" ".join(words)] + lines[no + 1:]
    open(f"{sys.argv[2]}/vectors-cv-{name}.txt", "w").write("\n".join(out) + "\n")
PY
head -1 "$gen/vectors.txt" > "$gen/vectors-cv-empty.txt"
for name in 16 24 32 33 40 48 49 mask3 empty; do
  rc=0
  python3 -I check_vectors.py "$gen/vectors-cv-$name.txt" > "$gen/check_vectors-$name.log" 2>&1 || rc=$?
  if [ "$rc" -ne 1 ]; then
    cat "$gen/check_vectors-$name.log"
    echo "check_vectors.py accepted the changed vectors $name (exit code $rc)" >&2
    exit 1
  fi
  echo "check_vectors.py refuses the changed vectors $name: $(head -1 "$gen/check_vectors-$name.log")"
done

step "driver.rs on the emitted Rust: the batch program passes, the controls fail"
rustc --edition=2021 -Dwarnings -O driver.rs --extern batch_failures="$gen/libbatch_failures.rlib" \
  -o "$gen/driver"
# run FUNCTION CONTRACT VERDICT: the driver on the vectors must give VERDICT (exit code 0 for
# pass, 1 for fail); its counts and verdict are recorded under driver.FUNCTION.
run() {
  local rc=0
  "$gen/driver" "$gen/vectors.txt" "$1" "$2" > "$gen/driver-$1.log" || rc=$?
  cat "$gen/driver-$1.log"
  local want=0
  [ "$3" = pass ] || want=1
  if [ "$rc" -ne "$want" ] || ! grep -qx "verdict: $3" "$gen/driver-$1.log"; then
    echo "driver on $1: exit code $rc, the verdict $3 was expected" >&2
    exit 1
  fi
  python3 "$tc" grab "$rec" "driver.$1.cases" "$gen/driver-$1.log" '^cases: ([0-9]+) passed'
  python3 "$tc" grab "$rec" "driver.$1.passed" "$gen/driver-$1.log" ' passed: ([0-9]+) failed'
  python3 "$tc" grab "$rec" "driver.$1.verdict" "$gen/driver-$1.log" '^verdict: ([a-z]+)$'
}
run batch words pass
run batch_reverse words pass
run first_forward first-identity pass
run batch_lost words fail
run batch_sentinel words fail
run first_reverse first-identity fail

step "driver.rs, negative controls: one expected word changed fails; no vectors is incomplete"
python3 - "$gen/vectors.txt" "$gen/vectors-changed.txt" <<'PY'
import sys
lines = open(sys.argv[1]).read().splitlines()
words = lines[1].split()
words[-1] = str(int(words[-1]) + 1)
lines[1] = " ".join(words)
open(sys.argv[2], "w").write("\n".join(lines) + "\n")
PY
rc=0
"$gen/driver" "$gen/vectors-changed.txt" batch words > "$gen/driver-changed.log" || rc=$?
cat "$gen/driver-changed.log"
[ "$rc" -eq 1 ] && grep -qx "verdict: fail" "$gen/driver-changed.log" \
  || { echo "the driver accepted a changed expected word (exit code $rc)" >&2; exit 1; }
head -1 "$gen/vectors.txt" > "$gen/vectors-empty.txt"
rc=0
"$gen/driver" "$gen/vectors-empty.txt" batch words > "$gen/driver-empty.log" || rc=$?
cat "$gen/driver-empty.log"
[ "$rc" -eq 3 ] && grep -qx "verdict: incomplete" "$gen/driver-empty.log" \
  || { echo "the driver did not report incomplete without vectors (exit code $rc)" >&2; exit 1; }

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt "$gen/manifest.json"
n=$(sed -n 's/^Lean reference vectors equal to the Python implementation: //p' "$gen/check_vectors.log")
python3 "$tc" teeth "$rec" tested-claims.txt "$gen/manifest.json" reference_matches_python \
  "on the $n batches" "on the $((n + 1)) batches"

current=""
echo "All batch-failures checks passed."

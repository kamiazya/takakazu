#!/usr/bin/env bash
# Run the checks of the typed-failure-request experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc and the experiments end-to-end-request, model-frontend, target-capabilities,
# transform-composition, conformance-harness and failure-outcomes, no mathlib, every Lean
# process under a bound of 3 GiB of resident memory); no native_decide; the axioms of the
# theorems (none may trust Lean.ofReduceBool), and every theorem named by a proven claim listed
# in Axioms.lean. Then the vectors of the independent oracle (oracle.py) for a / b and
# (a / b) / c; for each suite (the request of each model, and the four controls): the Rust
# text (lake exe report source), rustc (scripts/check-generated.sh), the Rust runner
# runner/div.rs or runner/divdiv.rs, the judgement of its outcomes (lake exe report judge); the
# WGSL text, naga (scripts/check-generated.sh), the WGSL ASTs evaluated in Lean (lake exe
# report lean-run) and judged; the two dumps must be equal. The requests must pass and the
# controls fail. Last, tested claims: the manifest must state what these checks observe
# (out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash experiments/typed-failure-request/check.sh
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
python3 -I ../../scripts/check-axioms.py check --count 43 <<<"$axioms"

step "report: the manifest"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report manifest > out/manifest.json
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
    # The theorems of this package; those after "citing" are other experiments' and checked there.
    own = c["evidence"].split(", citing ")[0]
    for name in re.findall(r"([A-Z][A-Za-z0-9]*\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", own):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the vectors of the independent oracle"
python3 oracle.py div > out/div.txt
python3 oracle.py divdiv > out/divdiv.txt
python3 "$tc" set "$rec" vectors.div "$(grep -c . out/div.txt)"
python3 "$tc" set "$rec" vectors.divdiv "$(grep -c . out/divdiv.txt)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

# record LOG KEY: the counts and the verdict of a judgement, under KEY.
record() {
  python3 "$tc" grab "$rec" "$2.cases" "$1" '^op [a-z_]+ \(typed-outcome\): ([0-9]+) cases: '
  python3 "$tc" grab "$rec" "$2.passed" "$1" '^op [a-z_]+ \(typed-outcome\): [0-9]+ cases: ([0-9]+) passed'
  python3 "$tc" grab "$rec" "$2.failed" "$1" '^op [a-z_]+ \(typed-outcome\): [0-9]+ cases: [0-9]+ passed, ([0-9]+) failed'
  python3 "$tc" grab "$rec" "$2.verdict" "$1" '^verdict: ([a-z]+)$'
}

# run SUITE RUNNER VECTORS EXPECTED: the suite for Rust and WGSL, each judged with the verdict
# EXPECTED, and the agreement of the two dumps.
run() {
  local s="$1" runner="$2" vectors="$3" expected="$4" d="out/$1"
  mkdir -p "$d"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report source "$s.rust" > "$d/${s}_rs.rs"
  bash ../../scripts/check-generated.sh rust "$d" "$d/${s}_rs.rs"
  rustc --edition=2021 -Dwarnings -O "runner/$runner.rs" --extern "typed_$runner=$d/lib${s}_rs.rlib" \
    -o "$d/runner"
  "$d/runner" "$vectors" > "$d/rust.dump"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report judge "$s.rust" "$vectors" "$d/rust.dump" | tee "$d/rust.log"
  grep -qx "verdict: $expected" "$d/rust.log" || { echo "verdict $expected expected" >&2; exit 1; }
  record "$d/rust.log" "$s.rust"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report source "$s.wgsl" > "$d/artifact.wgsl"
  bash ../../scripts/check-generated.sh wgsl "$d/artifact.wgsl"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report lean-run "$s.wgsl" "$vectors" > "$d/wgsl.dump"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report judge "$s.wgsl" "$vectors" "$d/wgsl.dump" | tee "$d/wgsl.log"
  grep -qx "verdict: $expected" "$d/wgsl.log" || { echo "verdict $expected expected" >&2; exit 1; }
  record "$d/wgsl.log" "$s.wgsl"
  cmp "$d/rust.dump" "$d/wgsl.dump"
  python3 "$tc" set "$rec" "$s.agree" "$(grep -c . "$d/rust.dump")"
}

step "a / b and (a / b) / c: the requests for Rust (runner) and WGSL (naga, AST in Lean)"
run div div out/div.txt pass
run divdiv divdiv out/divdiv.txt pass

step "negative controls: a select that hides the zero divisor, Lean's zero, always an error, reordered failures"
run hide div out/div.txt fail
run leanzero div out/div.txt fail
run alwayserr div out/div.txt fail
run reversed divdiv out/divdiv.txt fail

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another count of cases must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["div.rust.cases"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json rust_execution \
  "a / b: $n cases" "a / b: $((n + 1)) cases"
rm -f out/*/runner out/*/*.rlib

current=""
echo "All typed-failure-request checks passed."

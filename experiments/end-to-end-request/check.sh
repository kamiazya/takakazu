#!/usr/bin/env bash
# Run the checks of the end-to-end-request experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc and the experiments model-frontend, model-frontend-models, target-capabilities,
# transform-composition and conformance-harness, no mathlib, every Lean process under a bound
# of 3 GiB of resident memory), with the elaboration controls of EndToEndRequest/Negative.lean
# (#guard_msgs); no native_decide; the axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem named by a proven claim listed in Axioms.lean; a copy of
# the controls in which the target's pass and bridge fit, which must fail. Then the vectors of
# xoshiro128-output and swar-byte-eq, each accepted first by its own oracle (check_vectors.py);
# for each model, and for the mutant of xoshiro128++: the specification and the Rust text that
# the requests give (lake exe report spec, source), rustc (scripts/check-generated.sh), the
# conformance runner of conformance-harness with the adapter runner/rust_*.rs, the record of the
# run checked by verify_record.py of conformance-harness; the WGSL text, naga
# (scripts/check-generated.sh), the WGSL ASTs evaluated in Lean on the same vectors (lake exe
# report lean-run) and their agreement with the Rust run (the runner's agree). The mutant's
# verdicts must be fail. Then the counts of reuse.txt (count.py). Last, tested claims: the
# manifest must state what these checks observe (out/tested-claims.json), by
# scripts/tested-claims.py verify with the rules in tested-claims.txt; a copy with a wrong count
# must fail that verification.
#
# Usage: bash experiments/end-to-end-request/check.sh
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

for tool in lake python3 rustc naga sha256sum; do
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
python3 -I ../../scripts/check-axioms.py check --count 28 <<<"$axioms"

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

# expect_rejected LOG PATTERN COMMAND...: COMMAND must fail, not for a missing tool (exit code
# 127), and write PATTERN to LOG.
expect_rejected() {
  local log="$1" pattern="$2" rc=0
  shift 2
  "$@" > "$log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] || [ "$rc" -eq 127 ] || ! grep -q -- "$pattern" "$log"; then
    cat "$log" >&2
    echo "not rejected as expected (exit code $rc, expected the message: $pattern): $*" >&2
    exit 1
  fi
}

step "teeth of the elaboration control: with a pass whose postcondition fits the WGSL adapter, #guard_msgs must fail"
sed -e 's/^  pass := TransformComposition.Negative.idPass$/  pass := rewritePass/' \
  -e 's/^  exact := Pass.exact_exact _ _ _ _ _$/  exact := rewritePass_exact/' \
  -e 's/^  decPre := fun _ => instDecidableTrue$/  decPre := inferInstance/' \
  -e 's/^  bridge _ h := h$/  bridge _ h := legalFor_of_checked .wgsl h/' \
  EndToEndRequest/Negative.lean > out/NegativeTeeth.lean
[ "$(diff EndToEndRequest/Negative.lean out/NegativeTeeth.lean | grep -c '^>')" -eq 4 ] \
  || { echo "the control did not change the four lines of the target" >&2; exit 1; }
expect_rejected out/NegativeTeeth.log "does not match" \
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/NegativeTeeth.lean

step "the vectors of xoshiro128-output and swar-byte-eq, accepted first by their own oracles"
# lake build prints its progress on standard output: send it to standard error.
mkdir -p out/xoshiro128-output out/swar-byte-eq
(cd ../xoshiro128-output && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build generate >&2)
(cd ../swar-byte-eq && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build generate >&2)
(cd ../xoshiro128-output && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate vectors) > out/xoshiro128-output/vectors.txt
(cd ../swar-byte-eq && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate vectors) > out/swar-byte-eq/vectors.txt
python3 ../xoshiro128-output/check_vectors.py out/xoshiro128-output/vectors.txt > out/xoshiro128-output/oracle.log
python3 ../swar-byte-eq/check_vectors.py out/swar-byte-eq/vectors.txt > out/swar-byte-eq/oracle.log
python3 "$tc" grab "$rec" xoshiro.oracle.count out/xoshiro128-output/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'
python3 "$tc" grab "$rec" swar.oracle.count out/swar-byte-eq/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

# record LOG PREFIX MODEL: the counts of a report of the runner, or of lean-run, under PREFIX.
record() {
  local log="$1" p="$2" model="$3"
  python3 "$tc" grab-all "$rec" "${p}op." "$log" \
    '^op (?P<key>[a-z0-9_]+) \((?P<contract>[a-z0-9:-]+)\): (?P<cases>[0-9]+) cases: (?P<passed>[0-9]+) passed, (?P<failed>[0-9]+) failed, (?P<unsupported>[0-9]+) unsupported, (?P<skipped>[0-9]+) skipped, (?P<unavailable>[0-9]+) unavailable$'
  python3 "$tc" grab "$rec" "${p}cases" "$log" '^cases: ([0-9]+): '
  python3 "$tc" grab "$rec" "${p}verdict" "$log" '^verdict: ([a-z]+)$'
  python3 "$tc" grab "$rec" "${p}lines" "$log" "^model $model: ([0-9]+) vectors lines"
}

# rust_run SUITE DIR CRATE ADAPTER MODEL ORACLE KEY EXPECTED: the Rust text of the suite's requests,
# rustc, the runner on the model's vectors (its verdict must be EXPECTED), the record of the run
# under KEY.rust., checked by verify_record.py of conformance-harness.
rust_run() {
  local suite="$1" d="$2" crate="$3" adapter="$4" model="$5" oracle="$6" key="$7" expected="$8" rc=0
  local p="$key.rust."
  mkdir -p "$d"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report spec "$suite" > "$d/spec.txt"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report source "$suite" > "$d/$crate.rs"
  bash ../../scripts/check-generated.sh rust "$d" "$d/$crate.rs"
  rustc --edition=2021 -Dwarnings -O "$adapter" --extern "$crate=$d/lib$crate.rlib" -o "$d/runner"
  "$d/runner" run "$d/spec.txt" "out/$model/vectors.txt" --name rust --dump "$d/rust.dump" > "$d/rust.log" || rc=$?
  cat "$d/rust.log"
  if { [ "$expected" = pass ] && [ "$rc" -ne 0 ]; } || { [ "$expected" = fail ] && [ "$rc" -ne 1 ]; }; then
    echo "the runner exited with $rc, the verdict $expected was expected" >&2; exit 1
  fi
  grep -qx "verdict: $expected" "$d/rust.log" || { echo "verdict $expected expected" >&2; exit 1; }
  record "$d/rust.log" "$p" "$model"
  python3 "$tc" set "$rec" "${p}sha256.spec" "$(sha256sum "$d/spec.txt" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.vectors" "$(sha256sum "out/$model/vectors.txt" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.oracle" "$(sha256sum "$oracle" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.artifact" "$(sha256sum "$d/$crate.rs" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.harness" "$(sha256sum ../conformance-harness/runner/harness.rs | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.adapter" "$(sha256sum "$adapter" | cut -d' ' -f1)"
  local req=()
  [ "$expected" = pass ] && req=(--require-pass)
  python3 ../conformance-harness/verify_record.py "$rec" "$p" "$d/spec.txt" "${req[@]}" \
    --file "spec=$d/spec.txt" --file "vectors=out/$model/vectors.txt" \
    --file "oracle=$oracle" --file "artifact=$d/$crate.rs" \
    --file harness=../conformance-harness/runner/harness.rs --file "adapter=$adapter"
}

# wgsl_run SUITE DIR MODEL KEY EXPECTED: the WGSL text of the suite's requests, naga, the ASTs
# evaluated in Lean on the model's vectors (verdict EXPECTED), recorded under KEY.wgsl.; and the
# agreement of its observations with those of the Rust run in DIR.
wgsl_run() {
  local suite="$1" d="$2" model="$3" key="$4" expected="$5"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report source "$suite" > "$d/artifact.wgsl"
  bash ../../scripts/check-generated.sh wgsl "$d/artifact.wgsl"
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe report lean-run "$suite" "out/$model/vectors.txt" "$d/wgsl.dump" > "$d/wgsl.log"
  cat "$d/wgsl.log"
  grep -qx "verdict: $expected" "$d/wgsl.log" || { echo "verdict $expected expected" >&2; exit 1; }
  record "$d/wgsl.log" "$key.wgsl." "$model"
  "$d/runner" agree "$d/spec.txt" "$d/rust.dump" "$d/wgsl.dump" | tee "$d/agree.log"
  python3 "$tc" grab "$rec" "$key.agree" "$d/agree.log" '^targets compared with each other: ([0-9]+) cases in both, 0 differ, 0 in one only$'
}

step "xoshiro128-output: the requests for Rust (runner) and WGSL (naga, AST in Lean)"
rust_run xoshiro128-output.rust out/xoshiro xoshiro128_output_e2e runner/rust_xoshiro128_output.rs xoshiro128-output \
  ../xoshiro128-output/check_vectors.py xoshiro pass
wgsl_run xoshiro128-output.wgsl out/xoshiro xoshiro128-output xoshiro pass

step "swar-byte-eq: the requests for Rust (runner) and WGSL (naga, AST in Lean)"
rust_run swar-byte-eq.rust out/swar swar_byte_eq_e2e runner/rust_swar_byte_eq.rs swar-byte-eq \
  ../swar-byte-eq/check_vectors.py swar pass
wgsl_run swar-byte-eq.wgsl out/swar swar-byte-eq swar pass

step "negative control: the mutant of xoshiro128++ compiles for both targets, which agree, and fails against the model"
rust_run mutant.rust out/mutant xoshiro128_output_e2e runner/rust_xoshiro128_output.rs xoshiro128-output \
  ../xoshiro128-output/check_vectors.py mutant fail
wgsl_run mutant.wgsl out/mutant xoshiro128-output mutant fail

step "reuse: the lines and theorems of the declarations of reuse.txt, and of the runner adapters"
python3 count.py reuse.txt | tee out/count.log
python3 "$tc" grab-all "$rec" count. out/count.log \
  '^group (?P<key>[a-z0-9.]+): (?P<decls>[0-9]+) declarations, (?P<lines>[0-9]+) lines, (?P<theorems>[0-9]+) theorems$'
for a in xoshiro128_output swar_byte_eq; do
  python3 "$tc" set "$rec" "count.runner.$a" "$(grep -v '^[[:space:]]*//' "runner/rust_$a.rs" | grep -c .)"
done

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another count of lines must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["count.before.xoshiro128.lines"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json reuse_counts \
  "before $n lines" "before $((n + 1)) lines"

current=""
echo "All end-to-end-request checks passed."

#!/usr/bin/env bash
# Run the checks of the end-to-end-reuse experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc, the experiments model-frontend, end-to-end-request and the layers it requires, and the
# model experiments integer-prng, crc16, splitmix64 and two-sum; no mathlib; every Lean process
# under a bound of 4 GiB of virtual memory), with the refusals of EndToEndReuse/Refused.lean
# (#guard_msgs); no native_decide; the axioms of the theorems (only the three crc16 theorems that
# cite bv_decide lemmas of crc16 may trust Lean.ofReduceBool), and every theorem named by a proven
# claim listed in Axioms.lean; a copy of the refusals in which the two-sum definition is in the
# fragment, which must fail. Then the vectors: integer-prng's oracle file, checked line by line
# against xorshift32 in Python and turned into the runner's format (xorshift_vectors.py); crc16's
# vectors, accepted first by its check_vectors.py. For each model, and for the mutant of the
# xorshift32 step: the specification and the Rust text that the requests give (lake exe report
# spec, source), rustc (scripts/check-generated.sh), the conformance runner of conformance-harness
# with the adapter runner/rust_*.rs, the record of the run checked by verify_record.py of
# conformance-harness; the WGSL text, naga (scripts/check-generated.sh). The mutant's verdict
# must be fail. Then the counts of reuse.txt (count.py of end-to-end-request), of the runner
# adapters and of the targets defined here. Last, tested claims: the manifest
# must state what these checks observe (out/tested-claims.json), by scripts/tested-claims.py
# verify with the rules in tested-claims.txt; a copy with a wrong count must fail.
#
# Usage: bash experiments/end-to-end-reuse/check.sh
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

for tool in lake python3 rustc naga sha256sum; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
rm -rf out
mkdir -p out

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process (ulimit -v, in KiB).
mem_kib=4194304
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(cd ../.. && ulimit -v "$mem_kib" && lake build)

step "lake build (checks the proofs), every process under $((mem_kib / 1048576)) GiB of virtual memory"
(ulimit -v "$mem_kib" && lake build)
python3 "$tc" grab "$rec" lean <(lake env lean --version) '^Lean \(version ([0-9.]+),'

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. Only the crc16 theorems that
# cite Crc16.stepU32_eq and Crc16.bytes_eq (bv_decide) may trust the compiler.
python3 -I ../../scripts/check-axioms.py check --count 13 \
  --native EndToEndReuse.crc_eq_reference \
  --native EndToEndReuse.crcRust_e2e \
  --native EndToEndReuse.crcWgsl_e2e <<<"$axioms"

step "report: the manifest"
(ulimit -v "$mem_kib" && lake exe report manifest) > out/manifest.json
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

step "teeth of the refusals: with the two-sum definition in the fragment, #guard_msgs must fail"
sed -e 's/^def twoSumErrRne (a b : BitVec 32) : BitVec 32 := TwoSum.twoSumErr Binary32.rne a b$/def twoSumErrRne (a b : BitVec 32) : BitVec 32 := a + b/' \
  EndToEndReuse/Refused.lean > out/RefusedTeeth.lean
[ "$(diff EndToEndReuse/Refused.lean out/RefusedTeeth.lean | grep -c '^>')" -eq 1 ] \
  || { echo "the control did not change the definition of two-sum" >&2; exit 1; }
expect_rejected out/RefusedTeeth.log "does not match" \
  bash -c "ulimit -v $mem_kib && lake env lean out/RefusedTeeth.lean"

step "the vectors of integer-prng (checked against xorshift32 in Python) and crc16 (accepted first by its check_vectors.py)"
# lake build prints its progress on standard output: send it to standard error.
mkdir -p out/integer-prng out/crc16
(cd ../integer-prng && ulimit -v "$mem_kib" && lake build generate >&2)
(cd ../crc16 && ulimit -v "$mem_kib" && lake build generate >&2)
(cd ../integer-prng && ulimit -v "$mem_kib" && lake exe generate oracle) > out/integer-prng/oracle.txt
(cd ../crc16 && ulimit -v "$mem_kib" && lake exe generate vectors) > out/crc16/vectors.txt
python3 xorshift_vectors.py out/integer-prng/oracle.txt out/integer-prng/vectors.txt > out/integer-prng/oracle.log
python3 ../crc16/check_vectors.py out/crc16/vectors.txt > out/crc16/oracle.log
python3 "$tc" grab "$rec" xorshift.oracle.count out/integer-prng/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'
for h in boundary random seed; do
  python3 "$tc" grab "$rec" "xorshift.oracle.$h" out/integer-prng/oracle.txt "^# $h ([0-9]+)\$"
done
python3 "$tc" grab "$rec" crc.oracle.count out/crc16/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" naga-cli "$(naga --version)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

# record LOG PREFIX MODEL: the counts of a report of the runner under PREFIX.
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
  (ulimit -v "$mem_kib" && lake exe report spec "$suite") > "$d/spec.txt"
  (ulimit -v "$mem_kib" && lake exe report source "$suite") > "$d/$crate.rs"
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

# wgsl_check SUITE DIR: the WGSL text of the suite's requests, validated by naga.
wgsl_check() {
  local suite="$1" d="$2"
  (ulimit -v "$mem_kib" && lake exe report source "$suite") > "$d/artifact.wgsl"
  bash ../../scripts/check-generated.sh wgsl "$d/artifact.wgsl"
}

step "integer-prng: the requests for Rust (runner) and WGSL (naga)"
rust_run integer-prng.rust out/xorshift integer_prng_e2e runner/rust_integer_prng.rs integer-prng \
  xorshift_vectors.py xorshift pass
wgsl_check integer-prng.wgsl out/xorshift

step "crc16: the requests for Rust (runner) and WGSL (naga)"
rust_run crc16.rust out/crc crc16_e2e runner/rust_crc16.rs crc16 \
  ../crc16/check_vectors.py crc pass
wgsl_check crc16.wgsl out/crc

step "negative control: the mutant of the xorshift32 step compiles for both targets and fails against the model"
rust_run mutant.rust out/mutant integer_prng_e2e runner/rust_integer_prng.rs integer-prng \
  xorshift_vectors.py mutant fail
wgsl_check mutant.wgsl out/mutant

step "reuse: the declarations of reuse.txt, the runner adapters, the targets defined here"
python3 ../end-to-end-request/count.py reuse.txt | tee out/count.log
python3 "$tc" grab-all "$rec" count. out/count.log \
  '^group (?P<key>[a-z0-9.-]+): (?P<decls>[0-9]+) declarations, (?P<lines>[0-9]+) lines, (?P<theorems>[0-9]+) theorems$'
for a in integer_prng crc16; do
  python3 "$tc" set "$rec" "count.runner.$a" "$(grep -v '^[[:space:]]*//' "runner/rust_$a.rs" | grep -c .)"
done
python3 "$tc" set "$rec" count.vectors.integer-prng "$(grep -c . xorshift_vectors.py)"
# A target is a value of EndToEndRequest.Target; none is defined here.
python3 "$tc" set "$rec" count.targets "$(cat EndToEndReuse/*.lean Main.lean | grep -cE '^(def|abbrev) [^ ]+ : (EndToEndRequest\.)?Target\b' || true)"

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another count of lines must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["count.before.integer-prng.lines"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json reuse_counts \
  "before $n lines" "before $((n + 1)) lines"

current=""
echo "All end-to-end-reuse checks passed."

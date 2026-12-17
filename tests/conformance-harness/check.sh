#!/usr/bin/env bash
# Run the checks of the conformance-harness test suite.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory); no
# native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the table of the
# Lean decisions and the manifest (lake exe generate table, manifest), and every theorem that a
# proven or refuted claim names listed in Axioms.lean. Then, for the models two-sum and splitmix64: their generators'
# emitted Rust and vectors, rustc on the emitted Rust (scripts/check-generated.sh), the
# experiments' own independent oracles (check_vectors.py) on the vectors, the Rust adapters'
# self-test against the Lean table (and a table with one decision changed, which it must
# reject), the runs of the specifications on the emitted Rust, the same counts from the
# experiments' own vectors_cpu.rs, and the records of the runs (scripts/tested-claims.py)
# checked by verify_record.py. Last, the negative controls of PREREGISTRATION.md: a stale
# record, fabricated records, a changed comparator, skipped cases, a wrong encoding, missing
# coverage, an unavailable target, and mutants that two targets agree on and the model rejects.
# Last, tested claims: the manifest must state what these checks observe (tool versions, counts;
# out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
#
# Usage: bash tests/conformance-harness/check.sh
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

for tool in lake python3 rustc sha256sum; do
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
python3 -I ../../scripts/check-axioms.py check --count 21 <<<"$axioms"

step "the decisions of the Lean definitions on fixed inputs, and the manifest (lake exe generate)"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate table > out/table.txt
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate manifest > out/manifest.json
for f in out/table.txt out/manifest.json; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "every theorem named by a proven or refuted claim is listed in Axioms.lean"
python3 - out/manifest.json Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] not in ("proven", "refuted"):
        continue
    for name in re.findall(r"(ConformanceHarness\.[A-Za-z0-9_.']+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven or refuted claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven or refuted claims, all in Axioms.lean: {named}")
PY

step "the generators of two-sum and splitmix64: emitted Rust and vectors"
mkdir -p out/two-sum out/splitmix64
# lake build prints its progress on standard output: send it to standard error.
(cd ../../experiments/two-sum && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build generate >&2)
(cd ../../experiments/two-sum && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust) > out/two-sum/two_sum.rs
(cd ../../experiments/two-sum && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate vectors) > out/two-sum/vectors.txt
(cd ../../experiments/splitmix64 && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build generate >&2)
(cd ../../experiments/splitmix64 && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate rust) > out/splitmix64/splitmix64.rs
(cd ../../experiments/splitmix64 && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe generate vectors) > out/splitmix64/vectors.txt
for f in out/two-sum/two_sum.rs out/two-sum/vectors.txt out/splitmix64/splitmix64.rs out/splitmix64/vectors.txt; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done

step "rustc compiles the emitted Rust (shared checker, full library build)"
bash ../../scripts/check-generated.sh rust out/two-sum out/two-sum/two_sum.rs
bash ../../scripts/check-generated.sh rust out/splitmix64 out/splitmix64/splitmix64.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "the independent oracles: each experiment's check_vectors.py accepts the vectors"
python3 ../../experiments/two-sum/check_vectors.py out/two-sum/vectors.txt > out/two-sum/oracle.log
python3 ../../experiments/splitmix64/check_vectors.py out/splitmix64/vectors.txt > out/splitmix64/oracle.log
python3 "$tc" grab "$rec" two-sum.oracle.count out/two-sum/oracle.log '^Lean vectors equal to the Python implementation: ([0-9]+)$'
python3 "$tc" grab "$rec" splitmix64.oracle.count out/splitmix64/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'
grep -E '^Lean (reference )?vectors equal' out/two-sum/oracle.log out/splitmix64/oracle.log

step "the Rust adapters, and their decisions against the Lean table"
bash ../../scripts/check-generated.sh harness runner/rust_two_sum.rs -o out/two-sum/runner --extern two_sum=out/two-sum/libtwo_sum.rlib
bash ../../scripts/check-generated.sh harness runner/rust_splitmix64.rs -o out/splitmix64/runner --extern splitmix64=out/splitmix64/libsplitmix64.rlib
./out/two-sum/runner self-test out/table.txt | tee out/self-test.log
./out/splitmix64/runner self-test out/table.txt
python3 "$tc" grab "$rec" table.rows out/self-test.log '^self-test: ([0-9]+) rows of the Lean table decided alike'
# Teeth: the table with the decision of nan-equal on a NaN against +inf changed to 1.
sed 's/^word nan-equal 0x7fc00000 0x7f800000 0$/word nan-equal 0x7fc00000 0x7f800000 1/' out/table.txt > out/table-teeth.txt
cmp -s out/table.txt out/table-teeth.txt && { echo "the table control changed nothing" >&2; exit 1; }
if ./out/two-sum/runner self-test out/table-teeth.txt 2> out/table-teeth.log; then
  echo "the self-test accepted a changed table" >&2; exit 1
fi
grep -q 'word nan-equal 0x7fc00000 0x7f800000 1: this runner decides false' out/table-teeth.log \
  || { cat out/table-teeth.log >&2; echo "the self-test failed for another reason" >&2; exit 1; }
echo "the self-test rejects a table with one decision changed"

# Records the run of MODEL (its log LOG) under the prefix MODEL.rust., with the digests of the
# files it used: the emitted source ARTIFACT, the ADAPTER and the ORACLE.
record_run() {
  local model="$1" log="$2" artifact="$3" adapter="$4" oracle="$5"
  local p="$model.rust."
  python3 "$tc" grab-all "$rec" "${p}op." "$log" \
    '^op (?P<key>[a-z0-9_]+) \((?P<contract>[a-z0-9:-]+)\): (?P<cases>[0-9]+) cases: (?P<passed>[0-9]+) passed, (?P<failed>[0-9]+) failed, (?P<unsupported>[0-9]+) unsupported, (?P<skipped>[0-9]+) skipped, (?P<unavailable>[0-9]+) unavailable$'
  python3 "$tc" grab "$rec" "${p}cases" "$log" '^cases: ([0-9]+): '
  python3 "$tc" grab "$rec" "${p}verdict" "$log" '^verdict: ([a-z]+)$'
  python3 "$tc" set "$rec" "${p}sha256.spec" "$(sha256sum "specs/$model.spec" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.vectors" "$(sha256sum "out/$model/vectors.txt" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.oracle" "$(sha256sum "$oracle" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.artifact" "$(sha256sum "$artifact" | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.harness" "$(sha256sum runner/harness.rs | cut -d' ' -f1)"
  python3 "$tc" set "$rec" "${p}sha256.adapter" "$(sha256sum "$adapter" | cut -d' ' -f1)"
}

# The files that the record of MODEL names, as arguments of verify_record.py.
record_files() {
  local model="$1" artifact="$2" adapter="$3" oracle="$4" vectors="${5:-out/$1/vectors.txt}"
  echo --file "spec=specs/$model.spec" --file "vectors=$vectors" --file "oracle=$oracle" \
    --file "artifact=$artifact" --file harness=runner/harness.rs --file "adapter=$adapter"
}

step "runs: the specifications of two-sum and splitmix64 on the emitted Rust"
./out/two-sum/runner run specs/two-sum.spec out/two-sum/vectors.txt --name rust --dump out/two-sum/dump.txt | tee out/two-sum/run.log
./out/splitmix64/runner run specs/splitmix64.spec out/splitmix64/vectors.txt --name rust --dump out/splitmix64/dump.txt | tee out/splitmix64/run.log
record_run two-sum out/two-sum/run.log out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py
record_run splitmix64 out/splitmix64/run.log out/splitmix64/splitmix64.rs runner/rust_splitmix64.rs ../../experiments/splitmix64/check_vectors.py
python3 "$tc" grab "$rec" two-sum.rust.words.compared out/two-sum/run.log '^reference vector words: ([0-9]+) results compared'
python3 "$tc" grab "$rec" two-sum.rust.words.nan out/two-sum/run.log '^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN'
python3 "$tc" grab "$rec" two-sum.rust.words.nan_differ out/two-sum/run.log '^reference vector words: .* both NaN \(([0-9]+) of them'
python3 "$tc" grab "$rec" two-sum.rust.words.mismatched out/two-sum/run.log '^reference vector words: .*, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" two-sum.rust.lines out/two-sum/run.log '^model two-sum: ([0-9]+) vectors lines'
python3 "$tc" grab "$rec" splitmix64.rust.lines out/splitmix64/run.log '^model splitmix64: ([0-9]+) vectors lines'
python3 "$tc" grab "$rec" splitmix64.rust.words.compared out/splitmix64/run.log '^exact words: ([0-9]+) results compared'
python3 "$tc" grab "$rec" splitmix64.rust.words.mismatched out/splitmix64/run.log '^exact words: [0-9]+ results compared, ([0-9]+) mismatched$'
# shellcheck disable=SC2046
python3 verify_record.py "$rec" two-sum.rust. specs/two-sum.spec --require-pass \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py)
# shellcheck disable=SC2046
python3 verify_record.py "$rec" splitmix64.rust. specs/splitmix64.spec --require-pass \
  $(record_files splitmix64 out/splitmix64/splitmix64.rs runner/rust_splitmix64.rs ../../experiments/splitmix64/check_vectors.py)

step "the same counts from the experiments' own vectors_cpu.rs on the same vectors"
bash ../../scripts/check-generated.sh harness ../../experiments/two-sum/vectors_cpu.rs -o out/two-sum/vectors_cpu --extern two_sum=out/two-sum/libtwo_sum.rlib
bash ../../scripts/check-generated.sh harness ../../experiments/splitmix64/vectors_cpu.rs -o out/splitmix64/vectors_cpu --extern splitmix64=out/splitmix64/libsplitmix64.rlib
# Without random pairs (count 0) two-sum's program fails its own negative controls of the
# relations, which need random pairs, so its exit code is not read; its line of the compared
# vector words is. Those relations are checked by experiments/two-sum/check.sh.
./out/two-sum/vectors_cpu out/two-sum/vectors.txt 0 > out/two-sum/vectors_cpu.log 2>&1 || true
./out/splitmix64/vectors_cpu out/splitmix64/vectors.txt > out/splitmix64/vectors_cpu.log
python3 "$tc" grab "$rec" two-sum.vectors_cpu.words.compared out/two-sum/vectors_cpu.log '^reference vector words: ([0-9]+) results compared'
python3 "$tc" grab "$rec" two-sum.vectors_cpu.words.nan out/two-sum/vectors_cpu.log '^reference vector words: [0-9]+ results compared, ([0-9]+) both NaN'
python3 "$tc" grab "$rec" two-sum.vectors_cpu.words.nan_differ out/two-sum/vectors_cpu.log '^reference vector words: .* both NaN \(([0-9]+) of them'
python3 "$tc" grab "$rec" two-sum.vectors_cpu.words.mismatched out/two-sum/vectors_cpu.log '^reference vector words: .*, ([0-9]+) mismatched$'
python3 "$tc" grab "$rec" splitmix64.vectors_cpu.matched out/splitmix64/vectors_cpu.log '^reference vectors matched by splitmix64_next: ([0-9]+)$'
python3 - "$rec" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
same = [("two-sum.rust.words." + k, "two-sum.vectors_cpu.words." + k) for k in ("compared", "nan", "mismatched")]
same += [("splitmix64.rust.op.next_state.passed", "splitmix64.vectors_cpu.matched"),
         ("splitmix64.rust.op.output.passed", "splitmix64.vectors_cpu.matched")]
bad = [(a, r[a], b, r[b]) for a, b in same if r[a] != r[b]]
for a, va, b, vb in bad:
    print(f"{a} = {va}, but {b} = {vb}")
if bad:
    sys.exit(1)
for a, b in same:
    print(f"{a} = {b} = {r[a]}")
# The refuted claim nan_bits_reproduced: the counts of NaN words with different bits differ.
# The bits of NaN results depend on code generation (scripts/f32_results.rs), and the adapter
# calls the functions from other code. When they become equal, the claim is no longer refuted
# by this check and must be changed.
a, b = r["two-sum.rust.words.nan_differ"], r["two-sum.vectors_cpu.words.nan_differ"]
print(f"NaN words with different bits: adapter {a}, vectors_cpu.rs {b}")
if a == b:
    sys.exit("the counts of NaN words with different bits are now equal: revise the claim nan_bits_reproduced")
PY

# Runs the command after NAME and PATTERN, expecting exit code 1, and requires that its output
# has a line matching PATTERN. Writes the output to out/control-NAME.log.
expect_reject() {
  local name="$1" pattern="$2"; shift 2
  local code=0
  "$@" > "out/control-$name.log" 2>&1 || code=$?
  if [ "$code" -ne 1 ] || ! grep -qE "$pattern" "out/control-$name.log"; then
    cat "out/control-$name.log" >&2
    echo "control $name: exit code $code, expected 1 with a line matching: $pattern" >&2
    exit 1
  fi
  grep -E "$pattern" "out/control-$name.log" | head -n 3
}

step "negative control: a stale record (the vectors changed by one word after the run)"
awk 'NR == 2 { $3 = $3 + 1 } { print }' out/two-sum/vectors.txt > out/vectors-stale.txt
# shellcheck disable=SC2046
expect_reject stale ': stale: the digest of vectors differs' \
  python3 verify_record.py "$rec" two-sum.rust. specs/two-sum.spec --require-pass \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py out/vectors-stale.txt)

step "negative control: a record checked without the digests of its files"
code=0
python3 verify_record.py "$rec" two-sum.rust. specs/two-sum.spec --require-pass > out/control-no-files.log 2>&1 || code=$?
[ "$code" -eq 2 ] && grep -q '^usage error: --file must name each of' out/control-no-files.log \
  || { cat out/control-no-files.log >&2; echo "verify_record.py without --file: exit code $code, expected 2" >&2; exit 1; }
code=0
# shellcheck disable=SC2046
python3 verify_record.py "$rec" two-sum.rust. specs/two-sum.spec \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py | sed 's# --file harness=runner/harness.rs##') \
  > out/control-one-file-less.log 2>&1 || code=$?
[ "$code" -eq 2 ] || { cat out/control-one-file-less.log >&2; echo "verify_record.py without the harness digest: exit code $code, expected 2" >&2; exit 1; }
echo "verify_record.py refuses to verify without every digest (exit code 2)"

step "negative control: fabricated records"
python3 - "$rec" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
k = "two-sum.rust.op.two_sum_err."
a = dict(r); a[k + "passed"] = str(int(a[k + "passed"]) + 1)
json.dump(a, open("out/fabricated-count.json", "w"), indent=1, sort_keys=True)
b = dict(r); b[k + "passed"] = str(int(b[k + "passed"]) - 1); b[k + "failed"] = "1"
json.dump(b, open("out/fabricated-verdict.json", "w"), indent=1, sort_keys=True)
PY
# shellcheck disable=SC2046
expect_reject fabricated-count ': counts: two_sum_err has [0-9]+ cases and [0-9]+ outcomes$' \
  python3 verify_record.py out/fabricated-count.json two-sum.rust. specs/two-sum.spec \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py)
# shellcheck disable=SC2046
expect_reject fabricated-verdict ': verdict: recorded pass, the counts give fail$' \
  python3 verify_record.py out/fabricated-verdict.json two-sum.rust. specs/two-sum.spec \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py)
# A changed record compared with the fresh one of this run.
if python3 "$tc" same "$rec" out/fabricated-verdict.json > out/control-same.log 2>&1; then
  echo "tested-claims.py same accepted a changed record" >&2; exit 1
fi
echo "tested-claims.py same: a record with changed counts differs from the fresh record"

step "negative control: a changed comparator"
sed 's/^op two_sum_err nan-equal 4$/op two_sum_err exact-bits 4/' specs/two-sum.spec > out/spec-exact.spec
cmp -s specs/two-sum.spec out/spec-exact.spec && { echo "the comparator control changed nothing" >&2; exit 1; }
# The record against the changed specification: its contract and its digest differ.
# shellcheck disable=SC2046
expect_reject comparator-record ': comparator: two_sum_err recorded with nan-equal, the specification has exact-bits$' \
  python3 verify_record.py "$rec" two-sum.rust. out/spec-exact.spec \
  $(record_files two-sum out/two-sum/two_sum.rs runner/rust_two_sum.rs ../../experiments/two-sum/check_vectors.py | sed 's#spec=specs/two-sum.spec#spec=out/spec-exact.spec#')
grep -q 'stale: the digest of spec' out/control-comparator-record.log \
  || { echo "the changed specification was not reported as a changed digest" >&2; exit 1; }
# Exact bits are too strict for these results: the NaNs of rustc's arithmetic have other bits.
expect_reject comparator-exact '^op two_sum_err words: [0-9]+ results compared, [1-9][0-9]* mismatched$' \
  ./out/two-sum/runner run out/spec-exact.spec out/two-sum/vectors.txt --name rust

step "negative control: skipped cases (every second case selected)"
expect_reject skipped '^cases: [0-9]+: [0-9]+ passed, 0 failed, 0 unsupported, [1-9][0-9]* skipped, 0 unavailable$' \
  ./out/two-sum/runner run specs/two-sum.spec out/two-sum/vectors.txt --name rust --select-every 2
grep -qx 'verdict: incomplete' out/control-skipped.log
python3 "$tc" grab "$rec" control.skipped out/control-skipped.log '^cases: [0-9]+: [0-9]+ passed, 0 failed, 0 unsupported, ([0-9]+) skipped'

step "negative control: a wrong encoding (operands exchanged; halves of the state exchanged)"
expect_reject encoding-two-sum '^op fast_two_sum_err \(nan-equal\): [0-9]+ cases: [0-9]+ passed, [1-9][0-9]* failed' \
  ./out/two-sum/runner run specs/two-sum.spec out/two-sum/vectors.txt --name rust --control wrong-encoding
expect_reject encoding-splitmix64 '^cases: [0-9]+: [0-9]+ passed, [1-9][0-9]* failed' \
  ./out/splitmix64/runner run specs/splitmix64.spec out/splitmix64/vectors.txt --name rust --control wrong-encoding
grep -qx 'verdict: fail' out/control-encoding-two-sum.log
grep -qx 'verdict: fail' out/control-encoding-splitmix64.log
python3 "$tc" grab "$rec" control.encoding.two-sum out/control-encoding-two-sum.log '^op fast_two_sum_err \(nan-equal\): [0-9]+ cases: [0-9]+ passed, ([0-9]+) failed'
python3 "$tc" grab "$rec" control.encoding.splitmix64 out/control-encoding-splitmix64.log '^cases: [0-9]+: [0-9]+ passed, ([0-9]+) failed'

step "negative control: missing coverage (an operation the target lacks; no vectors)"
expect_reject coverage-drop '^not covered: fma_err has no passed case$' \
  ./out/two-sum/runner run specs/two-sum.spec out/two-sum/vectors.txt --name rust --drop fma_err
: > out/vectors-empty.txt
expect_reject coverage-empty '^not covered: no case$' \
  ./out/splitmix64/runner run specs/splitmix64.spec out/vectors-empty.txt --name rust
grep -qx 'verdict: incomplete' out/control-coverage-drop.log
grep -qx 'verdict: incomplete' out/control-coverage-empty.log

step "negative control: an unavailable target"
expect_reject unavailable '^target rust: unavailable: no device$' \
  ./out/splitmix64/runner run specs/splitmix64.spec out/splitmix64/vectors.txt --name rust --unavailable "no device"
grep -qx 'verdict: incomplete' out/control-unavailable.log

step "negative control: mutants that two targets agree on and the model rejects"
# two-sum: FastTwoSum with z = s - b; splitmix64: the carry of the lower sum dropped. Each
# mutant is built twice, unoptimized and optimized, as two targets.
mutate() {
  local model="$1" crate="$2" from="$3" to="$4" adapter="$5"
  mkdir -p "out/mutant-$model"
  sed "s/$from/$to/" "out/$model/$crate.rs" > "out/mutant-$model/$crate.rs"
  cmp -s "out/$model/$crate.rs" "out/mutant-$model/$crate.rs" && { echo "the mutation of $model did not apply" >&2; exit 1; }
  for opt in 0 3; do
    mkdir -p "out/mutant-$model/o$opt"
    rustc --edition=2021 -Dwarnings -C opt-level=$opt --crate-type lib "out/mutant-$model/$crate.rs" -o "out/mutant-$model/o$opt/lib$crate.rlib"
    rustc --edition=2021 -Dwarnings -C opt-level=$opt "$adapter" --extern "$crate=out/mutant-$model/o$opt/lib$crate.rlib" -o "out/mutant-$model/o$opt/runner"
  done
}
mutate two-sum two_sum 'let z: f32 = (s) - (a);' 'let z: f32 = (s) - (b);' runner/rust_two_sum.rs
mutate splitmix64 splitmix64 'if cse_6 < s_lo { 1u32 }' 'if cse_6 < s_lo { 0u32 }' runner/rust_splitmix64.rs
for m in two-sum splitmix64; do
  for opt in 0 3; do
    expect_reject "mutant-$m-o$opt" '^verdict: fail$' \
      "out/mutant-$m/o$opt/runner" run "specs/$m.spec" "out/$m/vectors.txt" --name "rust-o$opt" --dump "out/mutant-$m/o$opt/dump.txt"
  done
  # The two targets agree with each other on every case: agreement is no check against the model.
  "out/mutant-$m/o0/runner" agree "specs/$m.spec" "out/mutant-$m/o0/dump.txt" "out/mutant-$m/o3/dump.txt" \
    | tee "out/mutant-$m/agree.log"
  grep -qE '^targets compared with each other: [1-9][0-9]* cases in both, 0 differ, 0 in one only$' "out/mutant-$m/agree.log"
  python3 "$tc" grab "$rec" "$m.mutant.agree" "out/mutant-$m/agree.log" '^targets compared with each other: ([0-9]+) cases in both, 0 differ'
  # And the comparison of targets reports a difference where there is one.
  if "out/mutant-$m/o3/runner" agree "specs/$m.spec" "out/$m/dump.txt" "out/mutant-$m/o3/dump.txt" > "out/mutant-$m/disagree.log"; then
    echo "agree: the mutant and the emitted code compared as equal" >&2; exit 1
  fi
  cat "out/mutant-$m/disagree.log"
done
python3 "$tc" grab "$rec" two-sum.mutant.failed out/control-mutant-two-sum-o3.log '^cases: [0-9]+: [0-9]+ passed, ([0-9]+) failed'
python3 "$tc" grab "$rec" splitmix64.mutant.failed out/control-mutant-splitmix64-o3.log '^cases: [0-9]+: [0-9]+ passed, ([0-9]+) failed'
# A comparator too weak for the model hides most of the mutant: a tolerance of 2^32 steps,
# which accepts any two values that are not NaNs.
sed 's/^op fast_two_sum_err nan-equal 3$/op fast_two_sum_err ulps:4294967296 3/' specs/two-sum.spec > out/spec-weak.spec
./out/mutant-two-sum/o3/runner run out/spec-weak.spec out/two-sum/vectors.txt --name rust-o3 > out/control-weak.log || true
python3 "$tc" grab "$rec" two-sum.mutant.weak.failed out/control-weak.log '^op fast_two_sum_err \([^)]*\): [0-9]+ cases: [0-9]+ passed, ([0-9]+) failed'
python3 "$tc" grab "$rec" two-sum.mutant.declared.failed out/control-mutant-two-sum-o3.log '^op fast_two_sum_err \([^)]*\): [0-9]+ cases: [0-9]+ passed, ([0-9]+) failed'
python3 - "$rec" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
weak, declared = int(r["two-sum.mutant.weak.failed"]), int(r["two-sum.mutant.declared.failed"])
print(f"fast_two_sum_err of the mutant: {declared} cases failed under nan-equal, {weak} under the weak tolerance")
if not weak < declared:
    sys.exit("the weak tolerance did not hide any failure of the mutant")
PY

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with a wrong count of the cases of two-sum must fail.
n=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["two-sum.rust.cases"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json two_sum_rust \
  "$n cases in six operations" "$((n + 1)) cases in six operations"

current=""
echo "All conformance-harness checks passed."

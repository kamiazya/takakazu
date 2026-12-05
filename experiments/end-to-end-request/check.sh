#!/usr/bin/env bash
# Run the checks of the end-to-end-request experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core,
# evidentc and the experiments model-frontend, model-frontend-models, target-capabilities,
# transform-composition and conformance-harness, no mathlib, every Lean process under a bound
# of 4 GiB of virtual memory); no native_decide; the axioms of the theorems (none may trust
# Lean.ofReduceBool), and every theorem named by a proven claim listed in Axioms.lean. Then, for
# the requests of xoshiro128-output for Rust: the vectors of xoshiro128-output, accepted first
# by its own oracle (check_vectors.py); the specification and the Rust text that the requests
# give (lake exe report spec, source); rustc on that text (scripts/check-generated.sh); the
# conformance runner of conformance-harness with the adapter runner/rust_xoshiro128_output.rs;
# the record of the run (scripts/tested-claims.py), checked by verify_record.py of
# conformance-harness. Last, tested claims: the manifest must state what these checks observe
# (out/tested-claims.json), by scripts/tested-claims.py verify with the rules in
# tested-claims.txt; a copy with a wrong count must fail that verification.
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

for tool in lake python3 rustc sha256sum; do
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
python3 -I ../../scripts/check-axioms.py check --count 10 <<<"$axioms"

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

step "xoshiro128-output: its vectors, accepted first by its own oracle"
mkdir -p out/xoshiro
# lake build prints its progress on standard output: send it to standard error.
(cd ../xoshiro128-output && ulimit -v "$mem_kib" && lake build generate >&2)
(cd ../xoshiro128-output && ulimit -v "$mem_kib" && lake exe generate vectors) > out/xoshiro/vectors.txt
[ -s out/xoshiro/vectors.txt ] || { echo "empty vectors" >&2; exit 1; }
python3 ../xoshiro128-output/check_vectors.py out/xoshiro/vectors.txt > out/xoshiro/oracle.log
python3 "$tc" grab "$rec" xoshiro.oracle.count out/xoshiro/oracle.log '^Lean reference vectors equal to .*: ([0-9]+)$'

step "xoshiro128-output for Rust: the specification and the Rust text that the requests give, and rustc"
(ulimit -v "$mem_kib" && lake exe report spec xoshiro128-output.rust) > out/xoshiro/spec.txt
(ulimit -v "$mem_kib" && lake exe report source xoshiro128-output.rust) > out/xoshiro/xoshiro128_output_e2e.rs
bash ../../scripts/check-generated.sh rust out/xoshiro out/xoshiro/xoshiro128_output_e2e.rs
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "xoshiro128-output for Rust: the conformance runner on the compiled text"
rustc --edition=2021 -Dwarnings -O runner/rust_xoshiro128_output.rs \
  --extern xoshiro128_output_e2e=out/xoshiro/libxoshiro128_output_e2e.rlib -o out/xoshiro/runner
./out/xoshiro/runner run out/xoshiro/spec.txt out/xoshiro/vectors.txt --name rust | tee out/xoshiro/run.log
p=xoshiro.rust.
python3 "$tc" grab-all "$rec" "${p}op." out/xoshiro/run.log \
  '^op (?P<key>[a-z0-9_]+) \((?P<contract>[a-z0-9:-]+)\): (?P<cases>[0-9]+) cases: (?P<passed>[0-9]+) passed, (?P<failed>[0-9]+) failed, (?P<unsupported>[0-9]+) unsupported, (?P<skipped>[0-9]+) skipped, (?P<unavailable>[0-9]+) unavailable$'
python3 "$tc" grab "$rec" "${p}cases" out/xoshiro/run.log '^cases: ([0-9]+): '
python3 "$tc" grab "$rec" "${p}verdict" out/xoshiro/run.log '^verdict: ([a-z]+)$'
python3 "$tc" grab "$rec" "${p}lines" out/xoshiro/run.log '^model xoshiro128-output: ([0-9]+) vectors lines'
python3 "$tc" grab "$rec" "${p}words.mismatched" out/xoshiro/run.log '^exact words: [0-9]+ results compared, ([0-9]+) mismatched$'
python3 "$tc" set "$rec" "${p}sha256.spec" "$(sha256sum out/xoshiro/spec.txt | cut -d' ' -f1)"
python3 "$tc" set "$rec" "${p}sha256.vectors" "$(sha256sum out/xoshiro/vectors.txt | cut -d' ' -f1)"
python3 "$tc" set "$rec" "${p}sha256.oracle" "$(sha256sum ../xoshiro128-output/check_vectors.py | cut -d' ' -f1)"
python3 "$tc" set "$rec" "${p}sha256.artifact" "$(sha256sum out/xoshiro/xoshiro128_output_e2e.rs | cut -d' ' -f1)"
python3 "$tc" set "$rec" "${p}sha256.harness" "$(sha256sum ../conformance-harness/runner/harness.rs | cut -d' ' -f1)"
python3 "$tc" set "$rec" "${p}sha256.adapter" "$(sha256sum runner/rust_xoshiro128_output.rs | cut -d' ' -f1)"
python3 ../conformance-harness/verify_record.py "$rec" "$p" out/xoshiro/spec.txt --require-pass \
  --file spec=out/xoshiro/spec.txt --file vectors=out/xoshiro/vectors.txt \
  --file oracle=../xoshiro128-output/check_vectors.py --file artifact=out/xoshiro/xoshiro128_output_e2e.rs \
  --file harness=../conformance-harness/runner/harness.rs --file adapter=runner/rust_xoshiro128_output.rs

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another count of passed cases must fail.
n=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["xoshiro.rust.op.total.passed"])' "$rec")
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json xoshiro128_rust_run \
  "$n passed" "$((n + 1)) passed"

current=""
echo "All end-to-end-request checks passed."

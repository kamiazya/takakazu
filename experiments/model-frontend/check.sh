#!/usr/bin/env bash
# Run the checks of the model-frontend experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs (Lean core
# and evidentc, no mathlib, every Lean process under a bound of 3 GiB of resident memory), with
# the elaboration controls of ModelFrontend/Negative.lean (#guard_msgs); a copy of those
# controls in which the call of another function is replaced by a supported term, which must
# fail; no native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool), and
# every theorem named by a proven claim listed in Axioms.lean; the program generated for the
# sample model; and the tested claims of the manifest.
#
# Usage: bash experiments/model-frontend/check.sh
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

step "lake build (checks the proofs and the elaboration controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build
python3 "$tc" grab "$rec" lean <(lake env lean --version) '^Lean \(version ([0-9.]+),'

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

step "teeth of the elaboration controls: with the call of another function replaced by a supported term, #guard_msgs must fail"
sed 's/^def callsRotl (x : BitVec 32) : BitVec 32 := rotl x 7$/def callsRotl (x : BitVec 32) : BitVec 32 := x.rotateLeft 7/' \
  ModelFrontend/Negative.lean > out/NegativeTeeth.lean
cmp -s ModelFrontend/Negative.lean out/NegativeTeeth.lean && { echo "the control changed nothing" >&2; exit 1; }
expect_rejected out/NegativeTeeth.log "does not match" \
  $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean out/NegativeTeeth.lean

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
python3 -I ../../scripts/check-axioms.py check --count 25 <<<"$axioms"

step "report: the manifest and the program generated for the sample model"
for c in manifest sample; do
  lake exe report "$c" > "out/$c.txt"
  [ -s "out/$c.txt" ] || { echo "empty output: report $c" >&2; exit 1; }
done

step "every theorem named by a proven claim is listed in Axioms.lean"
python3 - out/manifest.txt Axioms.lean <<'PY'
import json, re, sys
manifest, axioms = sys.argv[1:]
listed = set(re.findall(r"^#print axioms (\S+)$", open(axioms).read(), re.M))
missing, named = [], 0
for c in json.load(open(manifest))["claims"]:
    if c["status"] != "proven":
        continue
    for name in re.findall(r"(ModelFrontend\.[A-Za-z0-9_.'?]+?)(?=[,; )]|$)", c["evidence"]):
        named += 1
        if name not in listed:
            missing.append(name)
if missing or named == 0:
    sys.exit(f"theorems named by proven claims but not in Axioms.lean: {missing} (named: {named})")
print(f"theorems named by proven claims, all in Axioms.lean: {named}")
PY

step "the sample model a - b gives the program with its parameters in order"
grep -qF 'result := Evidentc.Ir.Expr.sub (Evidentc.Ir.Expr.var "a") (Evidentc.Ir.Expr.var "b")' out/sample.txt \
  || { cat out/sample.txt >&2; echo "unexpected sample program" >&2; exit 1; }

step "tested claims: the manifest states what the checks above observed"
cp out/manifest.txt out/manifest.json
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
# Teeth: the manifest with another Lean version must fail.
v=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean --version | sed -n 's/^Lean (version \([0-9.]*\),.*/\1/p')
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json elaboration_controls \
  "(Lean $v)" "(Lean $v.0)"

current=""
echo "All model-frontend checks passed."

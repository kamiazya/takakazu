#!/usr/bin/env bash
# Run the checks of the evidence-basis experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the adapter, the cases and
# the pinned controls (Lean core and evidentc, no mathlib, every Lean process under a bound of
# 3 GiB of resident memory); no native_decide, sorry or bv_decide; the axioms of the theorems
# (none may trust Lean.ofReduceBool); nothing declared in the namespaces of the modules under
# test; the printed function of the method and its measurement records written by Lean
# (Emit.lean); the subject of each record compared with the subject of the printed text; the
# text compiled with the driver main.rs and run on the inputs of each record against oracle.py,
# which computes 7 * x // 10 itself and checks the record's count. Negative controls: the text
# with one constant changed is rejected by the oracle (NC-oracle); a copy of the cases with one
# predicted outcome changed does not elaborate (NC7); a copy of the controls with one word of a
# pinned statement changed does not elaborate (NC8).
#
# Usage: bash experiments/evidence-basis/check.sh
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
# reserves address space. Two arenas keep the reservation small without limiting the threads.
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

for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

here=$(pwd)
rm -rf out
mkdir -p out

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it).
rss_kib=3145728
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" -- lake build)

step "lake build (checks the proofs, the cases and the pinned controls), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" -- lake build

step "no native_decide, bv_decide or sorry in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rnwE "native_decide|bv_decide|sorry" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide, bv_decide and sorry are not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 34 <<<"$axioms"

step "nothing is declared in the namespaces of the modules under test (P8)"
if grep -rnE "^\s*namespace\s+(Evident|Evidentc)\b" --include='*.lean' --exclude-dir=.lake .; then
  echo "the adapter must not declare anything in Evident or Evidentc" >&2
  exit 1
fi

step "the printed function and the measurement records, written by Lean"
$lean_mem "$rss_kib" -- lake env lean --run Emit.lean "$here/out"
cat out/direct.rs

step "the subject of each record is the subject of the printed text"
for label in e1 e2; do
  python3 -I - out/direct.rs "out/$label.subject" <<'PY'
import sys
code = open(sys.argv[1], encoding="utf-8").read().removesuffix("\n")
stated = open(sys.argv[2], encoding="utf-8").read()
if stated != "rust: " + code:
    print(f"the record {sys.argv[2]} states another subject than the printed text", file=sys.stderr)
    sys.exit(1)
PY
done

step "toolchain"
rustc --version | tee out/rustc-version.txt

# run LABEL SOURCE COUNT INPUTS...: SOURCE with the driver, compiled and run on INPUTS; the
# oracle reads its outputs and checks the count.
run() {
  local label=$1 source=$2 count=$3
  shift 3
  cat "$source" main.rs > "out/$label-main.rs"
  rustc --edition=2021 -Dwarnings -O "out/$label-main.rs" -o "out/$label-main"
  "out/$label-main" "$@" | python3 -I oracle.py "$count" "$@"
}

step "E2: the printed text on every input of its record, exact"
# shellcheck disable=SC2046
run e2 out/direct.rs "$(cat out/e2.count)" $(cat out/e2.inputs)

step "E1: the printed text on the points of its record, exact"
# shellcheck disable=SC2046
run e1 out/direct.rs "$(cat out/e1.count)" $(cat out/e1.inputs)

step "NC-oracle: the text with one constant changed is rejected by the oracle"
sed '0,/7u32/s//8u32/' out/direct.rs > out/mutant.rs
! cmp -s out/direct.rs out/mutant.rs || { echo "the mutation changed nothing" >&2; exit 1; }
# shellcheck disable=SC2046
if run mutant out/mutant.rs "$(cat out/e2.count)" $(cat out/e2.inputs) 2> out/mutant.log; then
  echo "the oracle accepted the changed function" >&2
  exit 1
fi
grep -q '^oracle: scale(' out/mutant.log || { cat out/mutant.log >&2; exit 1; }
cat out/mutant.log

step "NC7: the cases with one predicted outcome changed do not elaborate"
sed '0,/^  \[\[false, false, false\],   -- E0/s//  [[true, false, false],   -- E0/' \
  EvidenceBasis/Cases.lean > out/CasesMutant.lean
! cmp -s EvidenceBasis/Cases.lean out/CasesMutant.lean || {
  echo "the mutation changed nothing" >&2; exit 1; }
if $lean_mem "$rss_kib" -- lake env lean out/CasesMutant.lean > out/CasesMutant.log 2>&1; then
  echo "the changed prediction was accepted" >&2
  exit 1
fi
grep -q 'did not evaluate to .true.' out/CasesMutant.log || { cat out/CasesMutant.log >&2; exit 1; }

step "NC8: the controls with one word of the pinned statement of Fit.meets changed do not elaborate"
sed '0,/^        need.accuracy.Holds (m (need.interface.readIn x))/s//        need.accuracy.Holds (m x)/' \
  EvidenceBasis/Controls.lean > out/ControlsMutant.lean
! cmp -s EvidenceBasis/Controls.lean out/ControlsMutant.lean || {
  echo "the mutation changed nothing" >&2; exit 1; }
if $lean_mem "$rss_kib" -- lake env lean out/ControlsMutant.lean > out/ControlsMutant.log 2>&1; then
  echo "the changed statement was accepted" >&2
  exit 1
fi
grep -q 'Docstring on `#guard_msgs` does not match' out/ControlsMutant.log || {
  cat out/ControlsMutant.log >&2; exit 1; }

current=""
echo "All evidence-basis checks passed."

#!/usr/bin/env bash
# Run the checks of the assurance-reverify experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own; the proofs, the scenarios
# with their pinned code and records, and the added cases (Lean core and evidentc, no mathlib,
# every Lean process under a bound of 3 GiB of resident memory); no native_decide, sorry or
# bv_decide; the axioms of the theorems (none may trust Lean.ofReduceBool); the code and the
# record of every scenario written by Lean (Emit.lean); a scenario expected to refuse wrote no
# code; each printed Rust function compiled with the driver main.rs and run against oracle.py,
# which computes 7 * x // 10 itself: S1-A on every input below 2^20 and on boundary inputs,
# every other scenario on every input below 65536, within the tolerance of its need. Negative
# controls: the S1-A function with one constant changed is rejected by the oracle (NC1), and a
# copy of the cases with one predicted verdict changed does not elaborate (NC4).
#
# Usage: bash experiments/assurance-reverify/check.sh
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
# reserves address space, which counts against the bound of virtual memory below. Two arenas keep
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

for tool in lake python3 rustc; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

here=$(pwd)
rm -rf out
mkdir -p out

refused="S1-E S7a S8 C1ii C4c2 C4c3 C4c4 C6 L3a E1 C4c6 C4c7 H2 L4"
exact="C1i C1iii"
within2="S1-B R S2 S3a S3b S4a S4b S5 S6a S6b S7b S7c C3c C4c1 C4c5 F L3b"

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it).
rss_kib=3145728
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" -- lake build)

step "lake build (checks the proofs), every process under $((rss_kib / 1048576)) GiB of resident memory"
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
python3 -I ../../scripts/check-axioms.py check --count 159 <<<"$axioms"

step "the code and the record of every scenario, written by Lean"
$lean_mem "$rss_kib" -- lake env lean --run Emit.lean "$here/out"
for label in S1-A $within2 $exact $refused; do
  [ -s "out/$label.txt" ] || { echo "no record for scenario $label" >&2; exit 1; }
  echo "--- scenario $label"
  if [ -f "out/$label.rs" ]; then cat "out/$label.rs"; else echo "no code"; fi
  cat "out/$label.txt"
done

step "the scenarios expected to refuse wrote no code"
for label in $refused; do
  [ ! -e "out/$label.rs" ] || { echo "scenario $label wrote code" >&2; exit 1; }
done

step "toolchain"
rustc --version | tee out/rustc-version.txt

# compare LABEL SOURCE TOLERANCE BELOW [POINT...]: SOURCE with the driver, compiled and run;
# the oracle reads its outputs.
compare() {
  local label=$1 source=$2 tolerance=$3
  shift 3
  cat "$source" main.rs > "out/$label-main.rs"
  rustc --edition=2021 -Dwarnings -O "out/$label-main.rs" -o "out/$label-main"
  "out/$label-main" "$@" | python3 -I oracle.py "$tolerance" "$@"
}

step "S1-A against the model: exact on x < 2^20 and on boundary inputs up to 2^32 - 1"
compare S1-A out/S1-A.rs 0 1048576 613566756 613566757 613566758 2147483647 2147483648 \
  4294967286 4294967294 4294967295

step "the scenarios with an exact need against the model: exact on every x < 65536"
for label in $exact; do
  compare "$label" "out/$label.rs" 0 65536
done

step "the scenarios with a need within 2 against the model: within 2 on every x < 65536"
for label in $within2; do
  compare "$label" "out/$label.rs" 2 65536
done

step "F prints the code of direct on main (P0.2)"
cmp -s out/F.rs out/R.rs || { echo "F does not print the code of direct" >&2; exit 1; }

step "NC1: S1-A with one constant changed is rejected by the oracle"
sed '0,/7u32/s//8u32/' out/S1-A.rs > out/S1-A-mutant.rs
! cmp -s out/S1-A.rs out/S1-A-mutant.rs || { echo "the mutation changed nothing" >&2; exit 1; }
if compare S1-A-mutant out/S1-A-mutant.rs 0 1048576 4294967295 2> out/S1-A-mutant.log; then
  echo "the oracle accepted the changed function" >&2
  exit 1
fi
grep -q '^oracle: scale(' out/S1-A-mutant.log || { cat out/S1-A-mutant.log >&2; exit 1; }
cat out/S1-A-mutant.log

step "NC4: the cases with one predicted verdict changed do not elaborate"
sed '0,/^  \[true, true, false,/s//  [false, true, false,/' AssuranceReverify/Cases.lean \
  > out/CasesMutant.lean
! cmp -s AssuranceReverify/Cases.lean out/CasesMutant.lean || {
  echo "the mutation changed nothing" >&2; exit 1; }
if $lean_mem "$rss_kib" -- lake env lean out/CasesMutant.lean > out/CasesMutant.log 2>&1; then
  echo "the changed prediction was accepted" >&2
  exit 1
fi
grep -q 'did not evaluate to .true.' out/CasesMutant.log || { cat out/CasesMutant.log >&2; exit 1; }

current=""
echo "All assurance-reverify checks passed."

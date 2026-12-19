#!/usr/bin/env bash
# Run the checks of the assured-selection experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: evident-std and the shared evidentc library each on its own (the adapter, the path,
# its theorems, the scenarios and their pinned code and records are modules of evidentc:
# Evidentc/Realization/AssuranceAdapter.lean, Assured.lean and AssuredScenarios.lean, so that
# build checks them, with the controls that must not elaborate); the code and the record of
# every scenario written by Lean (Emit.lean); a scenario expected to refuse must have written
# no code; each printed Rust function compiled with the driver main.rs and run, its outputs
# compared with the model by oracle.py, which computes 7 * x // 10 itself: S1-A on every
# input below 2^20 and on boundary inputs, every other scenario on every input below 65536,
# within the tolerance of its need. Last, teeth (C7): the printed function of S1-A with one
# constant changed must be rejected by the oracle.
#
# Usage: bash experiments/assured-selection/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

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

step "lake build of the shared evidentc library alone (the path, its theorems, the scenarios)"
(cd ../.. && lake build)

step "the code and the record of every scenario, written by Lean"
(cd ../.. && lake env lean --run "$here/Emit.lean" "$here/out")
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

step "teeth (C7): S1-A with one constant changed is rejected by the oracle"
sed '0,/7u32/s//8u32/' out/S1-A.rs > out/S1-A-mutant.rs
! cmp -s out/S1-A.rs out/S1-A-mutant.rs || { echo "the mutation changed nothing" >&2; exit 1; }
if compare S1-A-mutant out/S1-A-mutant.rs 0 1048576 4294967295 2> out/S1-A-mutant.log; then
  echo "the oracle accepted the changed function" >&2
  exit 1
fi
grep -q '^oracle: scale(' out/S1-A-mutant.log || { cat out/S1-A-mutant.log >&2; exit 1; }
cat out/S1-A-mutant.log

current=""
echo "All assured-selection checks passed."

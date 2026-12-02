#!/usr/bin/env bash
# Run the fuzz of the checked lowerings of the IR.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the shared evidentc library on its own (its #guard tests run during the build), the
# fuzz generator, the teeth (programs that the checks reject for scope, printed without the
# check, which rustc and naga must reject: an assignment to a parameter, to a loop counter and
# to a loaded value, and reads of unbound names, each in a loop of count 0), and the fuzz:
# ROUNDS rounds from a fixed seed, each with a random program of every kind (Ir.Program,
# Ir.ArrayProgram as an array and in place, Ir.F32Program, Ir.IndexedProgram,
# Ir.F32IndexedProgram); the Rust and WGSL printed for every program that the checks accept
# must compile with rustc -D warnings and validate with naga, apart from the allowances listed
# in compile.py (an unread parameter or loop counter), and every kind must have at least
# MIN_ACCEPTED accepted programs. Every accepted Ir.Program and Ir.ArrayProgram that the
# rewrites of Evidentc.Ir.Rewrite (constant folding, shared subexpressions) change is written
# once more, rewritten, and must pass the same way; at least MIN_ACCEPTED of each must have been
# rewritten. The run is deterministic: the same seed gives the same
# programs.
#
# Usage: bash experiments/ir-fuzz/check.sh
set -euo pipefail

ROUNDS=60000
SEED=1
MIN_ACCEPTED=100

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

for tool in lake python3 rustc naga; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done
rustc --version
echo "naga $(naga --version)"

step "lake build of the shared evidentc library alone (repository root, no mathlib)"
(cd ../.. && lake build)

step "lake build (the fuzz generator)"
lake build

step "teeth: rustc and naga reject programs that the checks reject for scope"
rm -rf out/teeth
mkdir -p out/teeth
lake exe fuzz --teeth out/teeth
python3 compile.py teeth out/teeth

step "fuzz: $ROUNDS rounds from seed $SEED, every accepted program through rustc and naga"
rm -rf out/fuzz
mkdir -p out/fuzz
lake exe fuzz out/fuzz "$ROUNDS" "$SEED" | tee out/accepted.txt
python3 compile.py check out/fuzz

step "fuzz: at least $MIN_ACCEPTED accepted programs of every kind"
counts=$(sed -n 's/^accepted: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$counts" | wc -l)" -eq 6 ] || { echo "expected six counts" >&2; exit 1; }
for c in $counts; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "a kind has $c accepted programs" >&2; exit 1; }
done

step "fuzz: at least $MIN_ACCEPTED rewritten programs and arrays, through rustc and naga above"
rewritten=$(sed -n 's/^rewritten: //p' out/accepted.txt | grep -o ' [0-9][0-9]*' | tr -d ' ')
[ "$(echo "$rewritten" | wc -l)" -eq 2 ] || { echo "expected two counts of rewritten programs" >&2; exit 1; }
for c in $rewritten; do
  [ "$c" -ge "$MIN_ACCEPTED" ] || { echo "only $c programs of a kind were rewritten" >&2; exit 1; }
done

current=""
echo "All ir-fuzz checks passed."

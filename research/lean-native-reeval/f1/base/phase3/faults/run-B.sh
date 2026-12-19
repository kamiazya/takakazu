#!/usr/bin/env bash
# Fault injection of B (PHASE3.md section 3, K2). For the baseline (0) and each fault k, copies
# LeanNativeFrontend/B/Walk.lean to a scratch directory, applies phase3/faults/B-F<k>.diff to the
# copy, joins it with B/Models.lean and B-eval.lean into one file, and runs `lean` on it. The
# module code is never changed. Usage: phase3/faults/run-B.sh <scratch dir> [k ...]
set -u
pkg="$(cd "$(dirname "$0")/../.." && pwd)"
out="${1:?scratch directory}"; shift
mkdir -p "$out"
cd "$pkg"
faults=("$@"); [ $# -eq 0 ] && faults=(0 1 2 3 4 5 6)
for k in "${faults[@]}"; do
  cp LeanNativeFrontend/B/Walk.lean "$out/Walk.lean"
  if [ "$k" != 0 ]; then patch -s "$out/Walk.lean" < "phase3/faults/B-F$k.diff" || exit 1; fi
  {
    grep '^import' "$out/Walk.lean"
    grep '^import' LeanNativeFrontend/B/Models.lean | grep -v 'LeanNativeFrontend.B.Walk'
    grep -v '^import' "$out/Walk.lean"
    grep -v '^import' LeanNativeFrontend/B/Models.lean
    cat phase3/faults/B-eval.lean
  } > "$out/F$k.lean"
  lake env lean "$out/F$k.lean" > "$out/F$k.out" 2>&1
  echo "F$k: exit $?, $(grep -c ': error' "$out/F$k.out") errors"
done

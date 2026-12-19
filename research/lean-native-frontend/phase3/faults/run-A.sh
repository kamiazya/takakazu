#!/usr/bin/env bash
# Fault injection of A (PHASE3.md section 3, K2). For the baseline (0) and each fault k, builds a
# scratch Lake package in <scratch dir> that requires the repository root by path, copies
# LeanNativeFrontend/A into it, inserts the F6 decoys (A-decoys.lean) into the copy of Models.lean,
# applies phase3/faults/A-F<k>.diff, runs the probe (A-probe.lean), and builds the copies of the
# pinned modules (Models, AxiomLaw, Axioms). The module code is never changed.
# Usage: phase3/faults/run-A.sh <scratch dir> [k ...]   (k in 0 1 2 3 4 5 5prime 5imp 6)
set -u
pkg="$(cd "$(dirname "$0")/../.." && pwd)"
root="$(cd "$pkg/../.." && pwd)"
out="$(mkdir -p "${1:?scratch directory}" && cd "$1" && pwd)"; shift
faults=("$@"); [ $# -eq 0 ] && faults=(0 1 2 3 4 5 5prime 5imp 6)
cp "$pkg/lean-toolchain" "$out/"
cat > "$out/lakefile.toml" <<TOML
name = "faultA"
[[require]]
name = "evidentc"
path = "$root"
[[lean_lib]]
name = "LeanNativeFrontend"
globs = ["LeanNativeFrontend.A.+"]
TOML
cd "$out"
for k in "${faults[@]}"; do
  rm -rf LeanNativeFrontend && mkdir -p LeanNativeFrontend && cp -r "$pkg/LeanNativeFrontend/A" LeanNativeFrontend/
  python3 - "$pkg/phase3/faults/A-decoys.lean" <<'PY'
import sys
p = 'LeanNativeFrontend/A/Models.lean'; s = open(p).read()
s = s.replace("/-! ## M1 -/", open(sys.argv[1]).read() + "/-! ## M1 -/", 1)
open(p, 'w').write(s)
PY
  if [ "$k" != 0 ]; then patch -s -p1 < "$pkg/phase3/faults/A-F$k.diff" || exit 1; fi
  lake build LeanNativeFrontend.A.Reify > "F$k.reify.out" 2>&1 || { echo "F$k: the faulted Reify does not build"; continue; }
  lake env lean "$pkg/phase3/faults/A-probe.lean" > "F$k.probe.out" 2>&1
  lake build LeanNativeFrontend.A.Axioms > "F$k.pins.out" 2>&1
  echo "F$k: probe $(grep -c 'L3: correct' "F$k.probe.out") correct, $(grep -c 'L3: WRONG' "F$k.probe.out") wrong, $(grep -c '(kernel)' "F$k.probe.out") kernel errors, $(grep -c 'error: a_frontend \[' "F$k.probe.out") refusals; pins: $(grep -c '^error: LeanNativeFrontend' "F$k.pins.out") errors"
done

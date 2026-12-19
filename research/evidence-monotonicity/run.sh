#!/usr/bin/env bash
# Reruns the measurement of README.md: the collector variants B (base), A (#708),
# C (#708 plus the manifest fix of #710) and D (C plus proposed-fixes.diff, a proposal that is
# not applied to scripts/), each against the same seeded evidence sets; then the minimal
# reproductions and the Lean sketch.
# Needs `lake build assess policy-table` in governance/ first. Writes results/*.json and
# results/summary.txt. Needs lake on PATH. Usage: research/evidence-monotonicity/run.sh [N] [SEED]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
n=${1:-80}
seed=${2:-711}
assess="$root/governance/.lake/build/bin/assess"
[ -x "$assess" ] || { echo "build governance first: cd governance && lake build assess policy-table" >&2; exit 2; }
base=c47bd755a7246327f014a7da9099247ad1c4014c
fix708=94345c0888cf5cf6f57c5e82ba5ce8c2b02d779c   # head of PR #708 (refs/pull/708/head)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" show "$base:scripts/placement-collect.py" > "$work/B.py"
git -C "$root" show "$fix708:scripts/placement-collect.py" > "$work/A.py"
# C: the #708 condition plus `and not missing` (the one-line fix of #710).
python3 -I - "$work/A.py" "$work/C.py" <<'EOF'
import sys
src = open(sys.argv[1]).read()
old = 'if "common.semantic-assurance" in required and axioms is not None:'
assert src.count(old) == 1, "the #708 condition is not where it was expected"
open(sys.argv[2], "w").write(src.replace(old, old[:-1] + " and not missing:"))
EOF
cp "$work/C.py" "$work/D.py"
patch -s "$work/D.py" < "$here/proposed-fixes.diff"
mkdir -p "$here/results"
: > "$here/results/summary.txt"
for v in B A C D; do
  sha256sum "$work/$v.py" | sed "s|$work/||" >> "$here/results/summary.txt"
  python3 -I "$here/monotonicity.py" --collector "$work/$v.py" --assess "$assess" --label "$v" \
    --out "$here/results/$v.json" --n "$n" --seed "$seed" | tee -a "$here/results/summary.txt"
done
# Minimal reproductions of each finding, per variant.
: > "$here/results/repro.tsv"
for v in B A C D; do
  python3 -I "$here/repro.py" --collector "$work/$v.py" --assess "$assess" --label "$v" \
    | tee -a "$here/results/repro.tsv"
done
# The Lean sketch (README section 6): Monotone.lean must check, NegativeControl.lean must not.
(cd "$root/governance" && lake env lean "$here/lean/Monotone.lean") | tee "$here/results/lean.txt"
if (cd "$root/governance" && lake env lean "$here/lean/NegativeControl.lean") >/dev/null 2>&1; then
  echo "negative control checked: unexpected" | tee -a "$here/results/lean.txt"; exit 1
else
  echo "negative control rejected, as expected" | tee -a "$here/results/lean.txt"
fi

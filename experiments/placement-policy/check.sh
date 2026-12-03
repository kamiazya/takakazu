#!/usr/bin/env bash
# Run the checks of the placement policy: docs/placement-policy.md and its machine form, the
# package governance/.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the toolchains agree; the dependency boundary (governance requires evident-std
# only, its modules import only Lean core, evident-std and each other, and nothing in
# Evidentc, evident-std or an experiment requires or imports it); the build of governance
# (every Lean process under a bound of 4 GiB of virtual memory), which proves that the policy
# is well formed; the axioms of that theorem (it may not trust Lean.ofReduceBool); the
# tables of the document against the data (`lake exe policy-table`), which must classify
# every requirement as one of the kinds the document states; the negative controls of that
# comparison (a flipped cell, a changed status, a moved kind, a reworded criterion, a changed
# admission mode and a removed section must each be caught); and the references to the
# document from AGENTS.md and experiments/README.md.
#
# Usage: bash experiments/placement-policy/check.sh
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

for tool in lake python3 diff; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

root=../..
governance="$root/governance"
doc="$root/docs/placement-policy.md"
mkdir -p out

# The memory bound of every Lean process: 4 GiB of virtual memory (ulimit -v, in KiB).
mem_kib=4194304

step "toolchains: governance, this experiment, evident-std and the root package agree"
for file in lean-toolchain "$governance/lean-toolchain" "$root/std/lean-toolchain"; do
  if ! cmp -s "$file" "$root/lean-toolchain"; then
    echo "$file differs from $root/lean-toolchain" >&2
    exit 1
  fi
done

step "dependency boundary: governance requires evident-std only and nothing requires governance"
required=$(python3 -I -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' "$governance/lakefile.toml")
if [ "$required" != "evident-std" ]; then
  echo "governance/lakefile.toml must require evident-std only, got: $required" >&2
  exit 1
fi
# Every import of governance's own modules names Lean core, evident-std or governance.
bad=$(find "$governance" -path "$governance/.lake" -prune -o -name '*.lean' -print0 \
  | xargs -0 grep -hE '^import ' \
  | grep -vE '^import (Init|Std|Lean|EvidentStd|Governance|PolicyTable)(\.|$| )' || true)
if [ -n "$bad" ]; then
  echo "governance imports outside Lean core, evident-std and itself:" >&2
  echo "$bad" >&2
  exit 1
fi
# No lakefile in the repository requires governance, and no source outside it imports it.
users=$(find "$root" -path "$root/.git" -prune -o -path '*/.lake' -prune -o -name lakefile.toml -print \
  | xargs grep -lE '^name = "governance"|path = "(\.\./)*governance"' \
  | grep -v "^$governance/lakefile.toml$" || true)
if [ -n "$users" ]; then
  echo "these packages require governance, which nothing may depend on:" >&2
  echo "$users" >&2
  exit 1
fi
importers=$(grep -rlE '^import Governance' --include='*.lean' "$root/Evidentc" "$root/std" "$root/experiments" || true)
if [ -n "$importers" ]; then
  echo "these files import governance, which nothing may depend on:" >&2
  echo "$importers" >&2
  exit 1
fi

step "lake build of governance (proves Governance.V0.policy_wellFormed)"
(cd "$governance" && ulimit -v "$mem_kib" && lake build)

step "axioms of Governance.V0.policy_wellFormed"
# The file imports Governance, so it is written under governance/.lake, outside the trees
# that the dependency boundary scans.
axioms_file="$governance/.lake/placement-policy/Axioms.lean"
mkdir -p "$(dirname "$axioms_file")"
cat > "$axioms_file" <<'LEAN'
import Governance
#print axioms Governance.V0.policy_wellFormed
LEAN
axioms=$(cd "$governance" && ulimit -v "$mem_kib" && lake env lean .lake/placement-policy/Axioms.lean)
echo "$axioms"
if grep -q 'ofReduceBool' <<<"$axioms"; then
  echo "the theorem trusts Lean.ofReduceBool" >&2
  exit 1
fi

step "the tables of docs/placement-policy.md match the policy data"
(cd "$governance" && ulimit -v "$mem_kib" && lake exe policy-table) | sort > out/policy.tsv
python3 -I doc_tables.py "$doc" | sort > out/doc.tsv
if [ "$(grep -c '^applies' out/policy.tsv)" -ne 133 ]; then
  echo "expected 133 applicability facts (19 criteria by 7 destinations)" >&2
  exit 1
fi
if grep -E '^kind	[^	]*	(mixed|other)$' out/policy.tsv >&2; then
  echo "requirements above are of no kind that the document states" >&2
  exit 1
fi
diff -u out/doc.tsv out/policy.tsv

step "negative controls: a changed document must be caught"
# Each control edits a copy of the document; the comparison (or the parser) must fail.
control() {
  local name="$1" script="$2"
  python3 -I -c "$script" "$doc" out/control.md
  if cmp -s "$doc" out/control.md; then
    echo "control $name did not change the document" >&2
    exit 1
  fi
  if python3 -I doc_tables.py out/control.md 2>/dev/null | sort | diff -q - out/policy.tsv >/dev/null; then
    echo "control $name was not caught" >&2
    exit 1
  fi
  echo "caught: $name"
}
control "flipped applicability cell" '
import sys
s = open(sys.argv[1]).read()
old = "| `common.generality` | R | R | R | n/a |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `common.generality` | R | R | R | R |", 1))'
control "changed assurance status" '
import sys
s = open(sys.argv[1]).read()
old = "| `model-kernel` | tested |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `model-kernel` | proven |", 1))'
control "moved requirement kind" '
import sys
s = open(sys.argv[1]).read()
old = "- **Observed** (`common.reproducible`, "
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "- **Observed** (", 1).replace("- **Judged** (", "- **Judged** (`common.reproducible`, ", 1))'
control "reworded criterion" '
import sys
s = open(sys.argv[1]).read()
old = "| `test.limits` | States what it does not detect |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `test.limits` | States its limits |", 1))'
control "changed admission mode" '
import sys
import re
s = open(sys.argv[1]).read()
t, n = re.subn(r"^(\| `shared-math` \|.*\| )Incubation \|$", r"\1Direct or incubation |", s, count=1, flags=re.M)
assert n == 1
open(sys.argv[2], "w").write(t)'
control "removed section" '
import sys
s = open(sys.argv[1]).read()
assert "\n## Applicability\n" in s
open(sys.argv[2], "w").write(s.replace("\n## Applicability\n", "\n## Where criteria apply\n", 1))'

step "references: AGENTS.md and experiments/README.md point to the policy"
for file in "$root/AGENTS.md" "$root/experiments/README.md"; do
  if ! grep -q 'docs/placement-policy.md' "$file"; then
    echo "$file does not refer to docs/placement-policy.md" >&2
    exit 1
  fi
done

echo "OK: placement policy"

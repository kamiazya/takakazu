#!/usr/bin/env bash
# Self-test of StmtDiff.lean.
#
# Usage: bash selftest.sh ENV_A ENV_B EXPECTED_DIFF MODULE...
#   ENV_A, ENV_B   roots of two Lake projects (for example two worktrees) in
#                  which the modules are built; the script runs there with
#                  `lake env lean --run`.
#   EXPECTED_DIFF  a file with exactly the differing lines expected between
#                  ENV_A and ENV_B, in the format below.
#   MODULE...      the module names passed to the script.
#
# Checks, in order (exit 0 only when all pass):
#   1. ENV_A twice: both runs exit 0 and give byte-identical output.
#   2. That output is not empty, is sorted in byte order (LC_ALL=C), every
#      line has a tab after the name, and there are exactly 22 value lines
#      (name, tab, "value", tab, value), one per constant of the fixed list.
#   3. Negative control: ENV_A with the single module `Init` (which does not
#      contain the fixed list) exits non-zero, prints nothing on standard
#      output, and names a missing constant on standard error.
#   4. ENV_A against ENV_B: the differing lines, each line only in ENV_A
#      prefixed by "- " and each line only in ENV_B prefixed by "+ ", the "- "
#      lines first, each group in byte order, equal EXPECTED_DIFF byte for byte.
set -euo pipefail
if [ "$#" -lt 4 ]; then
  sed -n '2,12p' "$0" >&2
  exit 2
fi
env_a="$(cd "$1" && pwd)"; env_b="$(cd "$2" && pwd)"; expected="$3"; shift 3
script="$(cd "$(dirname "$0")" && pwd)/StmtDiff.lean"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LC_ALL=C
fail=0

stmtdiff() { # ENV OUT ERR MODULE...
  local env="$1" out="$2" err="$3"; shift 3
  (cd "$env" && lake env lean --run "$script" "$@") > "$out" 2> "$err"
}

# 1. Determinism.
if stmtdiff "$env_a" "$tmp/a1" "$tmp/a1.err" "$@" && stmtdiff "$env_a" "$tmp/a2" "$tmp/a2.err" "$@"; then
  if cmp -s "$tmp/a1" "$tmp/a2"; then echo "ok   1 two runs on ENV_A are identical"
  else echo "FAIL 1 two runs on ENV_A differ"; fail=1; fi
else
  echo "FAIL 1 the script failed on ENV_A:"; cat "$tmp/a1.err" "$tmp/a2.err" >&2; exit 1
fi

# 2. Shape.
if [ -s "$tmp/a1" ] && sort -c "$tmp/a1" 2>/dev/null \
   && ! grep -qv $'\t' "$tmp/a1" \
   && [ "$(awk -F'\t' 'NF >= 3 && $2 == "value"' "$tmp/a1" | wc -l)" -eq 22 ]; then
  echo "ok   2 output is sorted, tabbed, with 22 value lines"
else
  echo "FAIL 2 output shape (empty, unsorted, missing tab, or not 22 value lines)"; fail=1
fi

# 3. Missing constants stop the script with nothing printed.
if stmtdiff "$env_a" "$tmp/init" "$tmp/init.err" Init; then
  echo "FAIL 3 the script succeeded without the fixed list"; fail=1
elif [ -s "$tmp/init" ]; then
  echo "FAIL 3 the script printed on standard output before failing"; fail=1
elif ! grep -q 'Evidentc.Realization.admitted' "$tmp/init.err"; then
  echo "FAIL 3 the error does not name a missing constant"; fail=1
else
  echo "ok   3 missing constants: error naming them, empty output"
fi

# 4. The expected difference between ENV_A and ENV_B.
if ! stmtdiff "$env_b" "$tmp/b" "$tmp/b.err" "$@"; then
  echo "FAIL 4 the script failed on ENV_B:"; cat "$tmp/b.err" >&2; exit 1
fi
{ comm -23 "$tmp/a1" "$tmp/b" | sed 's/^/- /'
  comm -13 "$tmp/a1" "$tmp/b" | sed 's/^/+ /'; } > "$tmp/diff"
if cmp -s "$tmp/diff" "$expected"; then
  echo "ok   4 ENV_A vs ENV_B gives exactly the expected lines"
else
  echo "FAIL 4 ENV_A vs ENV_B differs from EXPECTED_DIFF:"; diff "$expected" "$tmp/diff" || true; fail=1
fi

exit "$fail"

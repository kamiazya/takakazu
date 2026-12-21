#!/usr/bin/env bash
# The reported run: every step of check.sh in the registered order (PREREGISTRATION.md,
# "Reproduction and resources"), logged to results/<commit>.log.
#
#   RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<dir with .lake> \
#     [TRIAL_TMPDIR=<dir for temporary copies>] ./run.sh
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"

commit=$(git rev-parse --short=7 HEAD)
mkdir -p results
dirty=no
[ -n "$(git status --porcelain -- . ':!results')" ] && dirty=yes
# A run from a working tree with uncommitted trial code is named after HEAD with `+worktree`;
# the SHA-256 of every trial file is then printed at its head (deviation D2).
log="results/$commit.log"
[ "$dirty" = yes ] && log="results/$commit+worktree.log"

step() { echo; echo "### check.sh $*  ($(date -u +%H:%M:%SZ))"; ./check.sh "$@"; }

{
  echo "trial commit: $(git rev-parse HEAD)"
  [ "$dirty" = yes ] && echo "note: the working tree under this directory is not clean (trial code not committed); see DEVIATIONS"
  date -u +%Y-%m-%dT%H:%M:%SZ
  echo "== the trial files of this run (SHA-256)"
  git ls-files --others --cached --exclude-standard -- . ':!results' | sort | xargs sha256sum
  step integrity
  step tool-e-selftest
  step classifier-selftest
  step comb main
  step comb E
  step p2c
  step p41
  step p1
  step p1b
  for l in L6 L7 L8; do step mutation "$l"; done
  step rule-f
  step extra-axiom
  step u C2 H2
  step u C6a H3
  step u3
  step cache-return
  echo
  echo "### summary"
} 2>&1 | sed -e "s#$here#<trial>#g" -e "s#${TRIAL_CACHE_HOME:-/nonexistent}#<cache>#g" -e "s#${TRIAL_TMPDIR:-/nonexistent}#<tmp>#g" -e "s#$HOME#~#g" \
  | tee "$log.tmp"
{
  cat "$log.tmp"
  echo "PASS: $(grep -c '^PASS ' "$log.tmp")  FAIL: $(grep -c '^FAIL ' "$log.tmp")  INCOMPLETE: $(grep -c '^INCOMPLETE ' "$log.tmp")"
  grep -E '^(FAIL|INCOMPLETE) ' "$log.tmp"
} > "$log"
rm -f "$log.tmp"
tail -n 1 "$log"

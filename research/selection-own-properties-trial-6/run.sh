#!/usr/bin/env bash
# The reported run: every step of check.sh in order (PREREGISTRATION.md, "Resources"), logged to
# results/<commit>.log. The registered run is run 1, from the committed trial commit with
# `git status --porcelain` empty; a run from another tree is logged as results/<commit>+worktree.log
# and is not run 1.
#
#   LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<dir with .lake> [TRIAL_TMPDIR=<dir>] ./run.sh
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"

commit=$(git rev-parse --short=7 HEAD)
mkdir -p results
dirty=no
[ -n "$(git status --porcelain)" ] && dirty=yes
log="results/$commit.log"
[ "$dirty" = yes ] && log="results/$commit+worktree.log"

# check.sh exits 3 when free disk is under 350 MB before a build: the run stops there.
step() {
  echo; echo "### check.sh $*  ($(date -u +%H:%M:%SZ))"
  ./check.sh "$@"
  local rc=$?
  [ "$rc" -eq 3 ] && { echo "STOPPED at check.sh $* (disk)"; exit 3; }
  return 0
}

{
  echo "trial commit: $(git rev-parse HEAD)"
  [ "$dirty" = yes ] && echo "note: git status --porcelain is not empty; this is not the registered run"
  date -u +%Y-%m-%dT%H:%M:%SZ
  echo "== the trial files of this run (SHA-256)"
  git -c core.quotePath=false ls-files -z --others --cached --exclude-standard -- . ':!results' | sort -z | xargs -0 sha256sum
  step integrity
  step tool-e-selftest
  step classifier-selftest
  step es-selftest
  step mutate-selftest
  step comb main
  step comb Ep
  step p2c
  step p41
  step p1
  step p1b
  for k in L6 L7 L8 K1 K2 K3; do step mutation "$k"; done
  step extra-axiom
  step pairs
  step cache-return
  echo
  echo "### summary"
} 2>&1 | sed -e "s#$here#<trial>#g" -e "s#${TRIAL_CACHE_HOME:-/nonexistent}#<cache>#g" -e "s#${TRIAL_TMPDIR:-/nonexistent}#<tmp>#g" -e "s#$HOME#~#g" \
  | tee "$log.tmp"
{
  cat "$log.tmp"
  echo "PASS: $(grep -c '^PASS ' "$log.tmp")  FAIL: $(grep -c '^FAIL ' "$log.tmp")  INCOMPLETE: $(grep -c '^INCOMPLETE ' "$log.tmp")"
  grep -E '^(FAIL|INCOMPLETE|STOP|STOPPED) ' "$log.tmp"
} > "$log"
rm -f "$log.tmp"
tail -n 1 "$log"

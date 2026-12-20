#!/usr/bin/env bash
# The reported run: every step of check.sh in the registered order, logged to
# results/<commit>.log. Run from a clean working tree at the trial commit, with the tags of the
# combinations the trial creates present (see README.md).
#
#   RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<dir with .lake> ./run.sh [phase]
#
# phase: all (default), S, O, F, I. A phase run alone writes results/<commit>-<phase>.log.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"

phase=${1:-all}
commit=$(git rev-parse --short=7 HEAD)
mkdir -p results
log="results/$commit.log"
[ "$phase" = all ] || log="results/$commit-$phase.log"
if [ -n "$(git status --porcelain -- .)" ]; then
  echo "note: the working tree under this directory is not clean; this run is not the reported one"
fi

step() { echo; echo "### check.sh $*"; ./check.sh "$@"; }

phase_s() {
  step comb main
  step comb C1
  step p2c
  step tool-e-selftest
  step p1
  for k in S O axiom; do step extra-axiom C1 "$k"; done
  for m in M6 M7 M8; do step mutation "$m"; done
}

phase_o() {
  step comb C2
  step comb C6a
  for c in C2 C6a; do for k in S O axiom; do step extra-axiom "$c" "$k"; done; done
  for m in M1 M2; do step mutation "$m"; done
}

phase_f() {
  step extra-axiom C6a F
  for m in M3 M4 M5; do step mutation "$m"; done
}

phase_i() {
  for c in C3-raw C3-min C3-fix C4-raw C4-min C4-fix C5-raw C5-fix C6b-raw C6b-fix C6c; do
    step comb "$c"
  done
  step p32
}

{
  echo "trial commit: $(git rev-parse HEAD)"
  echo "phase: $phase"
  date -u +%Y-%m-%dT%H:%M:%SZ
  step integrity
  case "$phase" in
    all) phase_s; phase_o; phase_f; phase_i ;;
    S) phase_s ;;
    O) phase_o ;;
    F) phase_f ;;
    I) phase_i ;;
    *) echo "unknown phase $phase"; exit 2 ;;
  esac
  step cache-return
  echo
  echo "### summary"
} 2>&1 | tee "$log.tmp"
{
  cat "$log.tmp"
  echo "PASS: $(grep -c '^PASS ' "$log.tmp")  FAIL: $(grep -c '^FAIL ' "$log.tmp")  INCOMPLETE: $(grep -c '^INCOMPLETE ' "$log.tmp")"
  grep -E '^(FAIL|INCOMPLETE) ' "$log.tmp"
} > "$log"
rm -f "$log.tmp"
tail -n 1 "$log"

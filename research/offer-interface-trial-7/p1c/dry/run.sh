#!/usr/bin/env bash
# The P1c dry run (PROBLEMS.md 5.2): the harness of section 9 with a dummy grid and a dummy
# printer that read no declaration of F. Usage: run.sh MAIN_WORKTREE COMPARE_PY OUTDIR
# Start detached: setsid nohup bash run.sh ... > log 2>&1 < /dev/null &
set -u
for v in $(env | cut -d= -f1); do
  case "$v" in GIT_*|LAKE_*|ELAN_*) echo "STOP: the caller set $v (I7)"; exit 2;; esac
done
here="$(cd "$(dirname "$0")" && pwd)"
main_wt=$1; compare=$2; out=$3
export LC_ALL=C LEAN_NUM_THREADS=1 PATH="$HOME/.elan/bin:/usr/bin:/bin"
export TRIAL_TMPDIR="${TRIAL_TMPDIR:?TRIAL_TMPDIR must be set}"
mkdir -p "$out"
log() { echo "$(date -u +%FT%TZ) $*"; }
disk() { # FLOOR_MB
  local free; free=$(df -B1M --output=avail "$TRIAL_TMPDIR" | tail -1 | tr -d ' ')
  log "disk: $free MB free (floor $1 MB)"
  [ "$free" -ge "$1" ] || { log "STOP: free disk under the floor"; return 3; }
}
step() { # NAME LIMIT_S COMMAND...: run with a wall limit, log the wall time
  local name=$1 limit=$2; shift 2
  disk 350 || exit 3
  local t0 t1 rc; t0=$(date +%s.%N)
  timeout --signal=KILL "$limit" "$@"; rc=$?
  t1=$(date +%s.%N)
  [ "$rc" -eq 137 ] && log "step $name: TIME LIMIT ($limit s) reached"
  log "step $name rc=$rc wall_s=$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.3f", b-a}')"
  return "$rc"
}
log "dry run start; LC_ALL=$LC_ALL LEAN_NUM_THREADS=$LEAN_NUM_THREADS TRIAL_TMPDIR=$TRIAL_TMPDIR"
for n in 1 1000 20000 100000; do
  step "printer-$n" 600 bash -c "cd '$main_wt' && lake env lean --run '$here/Dummy.lean' $n > '$out/printer-$n.jsonl'"
  step "reference-$n" 600 bash -c "python3 -I '$here/dummy_ref.py' $n > '$out/reference-$n.jsonl'"
  log "printer-$n: $(wc -l < "$out/printer-$n.jsonl") lines, sha256 $(sha256sum < "$out/printer-$n.jsonl" | cut -c1-64)"
  log "reference-$n: $(wc -l < "$out/reference-$n.jsonl") lines, sha256 $(sha256sum < "$out/reference-$n.jsonl" | cut -c1-64)"
  step "compare-$n" 600 bash -c "python3 -I '$compare' '$out/reference-$n.jsonl' '$out/printer-$n.jsonl' > '$out/compare-$n.txt'"
  log "compare-$n (expected rc=0): $(tail -1 "$out/compare-$n.txt")"
  # negative control: one cell's `out` changed
  python3 -I -c "
import sys, json
ls = open(sys.argv[1]).read().splitlines()
k = len(ls) // 2
o = json.loads(ls[k]); o['out'] = -1
ls[k] = json.dumps(o, sort_keys=True, separators=(',', ':'))
open(sys.argv[2], 'w').write('\n'.join(ls) + '\n')" "$out/printer-$n.jsonl" "$out/changed-$n.jsonl"
  step "compare-changed-$n" 600 bash -c "python3 -I '$compare' '$out/reference-$n.jsonl' '$out/changed-$n.jsonl' > '$out/compare-changed-$n.txt'"
  log "compare-changed-$n (expected rc=1, one DIFF): $(grep -c '^DIFF' "$out/compare-changed-$n.txt") DIFF lines; $(tail -1 "$out/compare-changed-$n.txt")"
done
step "wall-limit-check" 5 sleep 30
log "wall-limit-check: expected a TIME LIMIT line above"
free=$(df -B1M --output=avail "$TRIAL_TMPDIR" | tail -1 | tr -d ' ')
( disk $((free + 1)) ) && log "disk-floor-check: FAIL (did not stop)" || log "disk-floor-check: stopped as expected"
log "dry run end"

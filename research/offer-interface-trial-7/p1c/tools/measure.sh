#!/usr/bin/env bash
# Measure one P1c step (PROBLEMS.md 5.4): wall time, peak memory, free disk before, every 30 s
# during, and after. Memory is capped at 8 GiB by a child cgroup (v1 memory controller) of this
# shell's cgroup: systemd-run has no bus on this machine, and `ulimit -v 8G` made Lean fail to
# create threads (logs/BM-cold.attempt1.log). The peak is the cgroup's memory.max_usage_in_bytes
# (it includes page cache) and the sampled RSS sum of the step's session.
# Usage: measure.sh [--build] LABEL -- COMMAND...   (--build: refuse under 350 MB free disk)
set -u
build=0; [ "${1:-}" = "--build" ] && { build=1; shift; }
label=$1; shift; [ "$1" = "--" ] && shift
free_mb() { df -B1M --output=avail "${TRIAL_TMPDIR:-/}" | tail -1 | tr -d ' '; }
echo "[$label] start $(date -u +%FT%TZ) disk_free_mb=$(free_mb)"
if [ "$build" = 1 ] && [ "$(free_mb)" -lt 350 ]; then
  echo "[$label] STOP: free disk under 350 MB before a build"; exit 3; fi
base=/sys/fs/cgroup/memory$(awk -F: '$2=="memory" {print $3}' /proc/self/cgroup)
cg="$base/p1c-$label-$$"
mkdir "$cg" || { echo "[$label] STOP: cannot create the memory cgroup"; exit 4; }
echo 8589934592 > "$cg/memory.limit_in_bytes"
echo 8589934592 > "$cg/memory.memsw.limit_in_bytes" 2>/dev/null || true
echo "[$label] memory limit $(cat "$cg/memory.limit_in_bytes") bytes ($cg)"
t0=$(date +%s.%N)
setsid bash -c 'echo $$ > "$0/cgroup.procs"; exec "$@"' "$cg" "$@" &
pid=$!
peak=0; n=0
while kill -0 "$pid" 2>/dev/null; do
  rss=$(ps -o rss= -s "$pid" 2>/dev/null | awk '{s+=$1} END {print s+0}')
  [ "$rss" -gt "$peak" ] && peak=$rss
  n=$((n+1)); [ $((n % 30)) -eq 0 ] && echo "[$label] sample $(date -u +%FT%TZ) disk_free_mb=$(free_mb) rss_kb=$rss"
  sleep 1
done
wait "$pid"; rc=$?
t1=$(date +%s.%N)
wall=$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.1f", b-a}')
cgpeak=$(( $(cat "$cg/memory.max_usage_in_bytes") / 1048576 ))
fail=$(cat "$cg/memory.failcnt")
rmdir "$cg" 2>/dev/null || true
echo "[$label] end $(date -u +%FT%TZ) rc=$rc wall_s=$wall peak_rss_mb=$((peak/1024)) cgroup_peak_mb=$cgpeak cgroup_failcnt=$fail disk_free_mb=$(free_mb)"
exit "$rc"

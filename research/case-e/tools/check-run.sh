#!/usr/bin/env bash
# tool: e1 — check one generated run: cargo check (3 feature sets), CPU tests, dependency trees, naga
# usage: tools/check-run.sh <run> [<gen-dir>]   (prints a log; never builds wgpu beyond `cargo check`)
set -u
E="$(cd "$(dirname "$0")/.." && pwd)"
source "$E/tools/env.sh"
free=$(df -m "$E" | awk 'NR==2{print $4}')
[ "$free" -lt 150 ] && { echo "STOP: only ${free} MB free"; exit 9; }
B="$E/$("$E/tools/assemble.sh" "$1" "${2:-gen}")"
cd "$B"
echo "== run $1 (free ${free} MB)"
for f in "" "--features gpu" "--features blocking"; do
  out=$(c check --workspace $f 2>&1); rc=$?
  echo "check --workspace ${f:-(default)}: exit $rc, warnings $(grep -c '^warning' <<<"$out")"
  [ $rc -ne 0 ] && grep -E '^error' -A12 <<<"$out" | head -40
done
out=$(c test -p cpu_only -p app -- --nocapture 2>&1); rc=$?
echo "test cpu_only app: exit $rc; $(grep -E '^test result|^cases ' <<<"$out" | tr '\n' ' ')"
for spec in "cpu_only:" "app:" "app:--features gpu" "app:--features blocking"; do
  p=${spec%%:*}; f=${spec#*:}
  tree=$(c tree -e normal -p $p $f 2>&1); trc=$?
  if [ $trc -ne 0 ]; then echo "tree -e normal -p $p ${f:-(default)}: cargo tree FAILED (exit $trc)"; continue; fi
  echo "tree -e normal -p $p ${f:-(default)}: $("$E/tools/gpu-deps.sh" <<<"$tree")"
done
if [ -f pipe_gpu/kernel.wgsl ]; then
  naga pipe_gpu/kernel.wgsl >/dev/null 2>&1; echo "naga kernel.wgsl: exit $?"
fi

#!/usr/bin/env bash
# tool: p3 — type-check the GPU code with the REAL traced runtimes (cargo check only; nothing is run, no wgpu rlib),
# the mutated real-runtime controls, E1's unchanged consumers, and the dependency trees (H4, H8)
# usage: CARGO_TARGET_DIR=<shared target dir outside this directory> tools/check-types.sh
set -u
P="$(cd "$(dirname "$0")/.." && pwd)"
source "$P/tools/env.sh"
cd "$P"; mkdir -p out/types
space() { local f; f=$(df -m "$P" | awk 'NR==2{print $4}'); [ "$f" -lt 150 ] && { echo "STOP: only ${f} MB free"; exit 9; }; echo "free ${f} MB"; }
chk() { local ws=$1; shift; local out rc; out=$(cd "$ws" && c check "$@" 2>&1); rc=$?
  echo "check $ws $*: exit $rc, warnings $(grep -c '^warning:' <<<"$out")"; [ $rc -ne 0 ] && grep -E '^error' -A8 <<<"$out" | head -30
  grep -E '^warning:' -A3 <<<"$out" | grep -v 'generated [0-9]* warning' | head -8; }
for fx in E-kernel E-prekernel; do
  space; ws=$(tools/assemble.sh $fx device)
  chk "$ws" --workspace; chk "$ws" --workspace --features app/gpu; chk "$ws" --workspace --features app/blocking
  for spec in "cpu_only:" "app:" "app:--features gpu" "app:--features blocking"; do
    p=${spec%%:*}; f=${spec#*:}
    echo "tree -e normal -p $p ${f:-(default)}: $(cd "$ws" && c tree -e normal -p $p $f 2>/dev/null | grep -oE '(wgpu[a-z_-]*|naga[a-z_-]*|pollster) v[0-9.]+' | sort -u | tr '\n' ' ')"
  done
  echo "tree -e normal -p cpu_only (all): $(cd "$ws" && c tree -e normal -p cpu_only --prefix none 2>/dev/null | sed 's/ (.*//' | sort -u | tr '\n' ' ')"
done
space; ws=$(tools/assemble.sh X1-Bfb device); chk "$ws" --workspace
for ctl in N1a N1b N2a N2b N4b; do space; ws=$(tools/assemble.sh E-kernel device $ctl 2>/dev/null) || { echo "$ctl NOT RUN"; continue; }; chk "$ws" -p run_e; done
space; ws=$(tools/assemble.sh X1-Bfb device N3 2>/dev/null) && chk "$ws" -p run_x1
# E1's consumers and CPU tests, unchanged, against the P3 crates (double workspace: no wgpu at all)
space; ws=$(tools/assemble.sh E-kernel double); out=$(cd "$ws" && c test -p cpu_only -p app 2>&1); echo "test cpu_only app (E-kernel): exit $?; $(grep -E '^test result' <<<"$out" | tr '\n' ' ')"
for f in kernel.wgsl; do for fx in E-kernel E-prekernel; do naga gen/$fx/pipe_gpu/$f >/dev/null 2>&1; echo "naga $fx $f: exit $?"; done; done
naga gen/X1-Bfb/pipe/kernel.wgsl >/dev/null 2>&1; echo "naga X1-Bfb kernel.wgsl: exit $?"
space

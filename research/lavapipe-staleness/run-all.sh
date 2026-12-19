#!/usr/bin/env bash
# Rerun the nine hand-run GPU conformance scripts, unmodified, in a disposable copy of the tree,
# and collect their fresh records and logs. Nothing outside research/lavapipe-staleness/ is
# written (apart from the cargo, elan and lake caches in $HOME).
#
# Usage: bash research/lavapipe-staleness/run-all.sh [NAME...]
#   NAME is a record name (conversions exp fixed-point overflow-policy prefix-xor scalar-params
#   splitmix64 two-sum wave); default: all nine.
#
# Steps per NAME: `lake build generate` in the experiment of the copy, the `lake exe generate`
# subcommands that the run script needs (the same commands as the experiment's check.sh), then
# `bash tests/gpu-conformance/run-NAME.sh` of the copy with rustc pinned to 1.97.1 (the rustc of
# the committed records). The run script's own exit code is recorded: it is nonzero when the
# fresh record differs from the committed one, which compare.py then breaks down per key.
# Afterwards: python3 -I research/lavapipe-staleness/compare.py report ...
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
work="$here/work/repo"
base=07e05fe
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH" MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3
export CARGO_BUILD_JOBS=3 RUSTUP_TOOLCHAIN=1.97.1

if [ ! -d "$work" ]; then
  mkdir -p "$work"
  git -C "$repo" archive "$base" | tar -x -C "$work"
fi
mkdir -p "$here/results/fresh" "$here/results/logs"

wait_heavy() {
  while pgrep -f 'lean |lake |cargo |rustc ' > /dev/null; do sleep 30; done
}

# Deviation, in the copy only: exp-f32 and wave-grid require mathlib (and exp-f32 binary32_real,
# which requires mathlib) for their proofs, but their generators import no mathlib module
# (Main.lean imports ExpF32.Kernel or WaveGrid, and Evidentc). This machine has too little free
# disk for a mathlib checkout, so the copy's lakefile drops those requires before building the
# generator only. The proofs are not built or checked here; the committed records are the check
# that the generated code is the one that was run (README.md, Limitations).
strip_mathlib() {
  python3 -I - "$1/lakefile.toml" <<'PY'
import re, sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
blocks = re.split(r"(?m)^(?=\[\[)", s)
keep = [b for b in blocks
        if not (b.startswith("[[require]]") and re.search(r'(?m)^name = "(mathlib|binary32_real)"', b))]
open(p, "w", encoding="utf-8").write("".join(keep))
PY
  rm -f "$1/lake-manifest.json"
}

# generate NAME: the generated inputs of run-NAME.sh, in the copy.
generate() {
  local e d
  case "$1" in
    exp) e=exp-f32 ;; wave) e=wave-grid ;; *) e="$1" ;;
  esac
  d="$work/experiments/$e"
  case "$1" in exp | wave) strip_mathlib "$d" ;; esac
  wait_heavy
  (cd "$d" && lake build generate) || return 1
  (
    cd "$d" && mkdir -p out && set -e
    case "$1" in
      conversions) lake exe generate vectors > out/vectors.txt ;;
      exp)
        lake exe generate rust > out/exp_f32.rs
        lake exe generate wesl > out/exp_f32.wesl
        lake exe generate vectors > out/vectors.txt ;;
      fixed-point | overflow-policy | prefix-xor | splitmix64 | two-sum)
        stem=$(echo "$1" | tr '-' '_')
        lake exe generate rust > "out/$stem.rs"
        lake exe generate wesl > "out/$stem.wesl"
        lake exe generate vectors > out/vectors.txt ;;
      scalar-params)
        lake exe generate rust > out/scalar_params.rs
        lake exe generate wesl > out/scalar_params.wesl
        lake exe generate vectors > out/vectors.txt
        for m in swap as_element; do
          mkdir -p "out/mutants/$m"
          lake exe generate mutant wesl "$m" > "out/mutants/$m/scalar_params.wesl"
        done ;;
      wave)
        req=stability=proven,program_matches_stencil=proven,indices_in_range_rust=proven,indices_in_range_wesl=proven,rust_ast_denotes_model=proven,wgsl_ast_denotes_model=proven
        mkdir -p out/default
        lake exe generate --require "$req" rust > out/default/wave_grid.rs
        lake exe generate --require "$req" wesl > out/default/wave_grid.wesl
        lake exe generate --require "$req" vectors > out/default/vectors.txt ;;
    esac
  )
}

names=("$@")
[ ${#names[@]} -gt 0 ] || names=(conversions exp fixed-point overflow-policy prefix-xor scalar-params splitmix64 two-sum wave)
for n in "${names[@]}"; do
  log="$here/results/logs/$n.log"
  echo "== $n" | tee "$log"
  if ! generate "$n" >> "$log" 2>&1; then
    echo "$n: generation failed (not run)" | tee -a "$log"
    continue
  fi
  wait_heavy
  (cd "$work/tests/gpu-conformance" && bash "./run-$n.sh") >> "$log" 2>&1
  code=$?
  echo "run-$n.sh exit code: $code" | tee -a "$log"
  g="$work/tests/gpu-conformance/out"
  [ -f "$g/$n-record.json" ] && cp "$g/$n-record.json" "$here/results/fresh/$n.json"
  mkdir -p "$here/results/program-output/$n" && cp "$g"/"$n"*.txt "$here/results/program-output/$n/" 2> /dev/null
done

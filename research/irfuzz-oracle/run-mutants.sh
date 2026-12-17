#!/usr/bin/env bash
# Re-apply the mutants of research/irfuzz-power (PR #697) and measure them with the oracle of
# tests/ir-fuzz (research/irfuzz-oracle/RESULTS.md).
#
# Usage: bash research/irfuzz-oracle/run-mutants.sh SCRATCH PHASE [args...]
#
#   prepare            SCRATCH/tree := this working tree (git ls-files, with the uncommitted
#                      changes of tests/ir-fuzz) as a git repository of its own; SCRATCH/mutants
#                      := the patches of the branch research/irfuzz-power (POWER, a commit).
#   build ID...        per mutant: the tree reset to the base, the patch applied, `lake build` of
#                      tests/ir-fuzz; if only #guard tests fail, every #guard of each file with a
#                      failing one is turned into #eval and the build repeated (at most six
#                      times), as #697's run.sh does. The binary goes to SCRATCH/bins/ID.
#   eval SEED ID...    eval-one.sh for each binary at SEED, three at a time.
#
# Logs: results/build-ID.log (build), results/ID.sSEED (verdicts), .log, .outcomes; in RES
# instead of results/ when RES is set (phase 2: RES=.../results-phase2).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
scratch=${1:?usage: run-mutants.sh SCRATCH PHASE [args...]}
phase=${2:?usage: run-mutants.sh SCRATCH PHASE [args...]}
shift 2
POWER=${POWER:-f8bf873a58550255ccc6fb28bd4db982acd14613}
tree=$scratch/tree
bins=$scratch/bins
res=${RES:-$here/results}
mkdir -p "$scratch" "$bins" "$res"
export PATH="$HOME/.elan/bin:$PATH" MALLOC_ARENA_MAX=2 TMPDIR="$scratch"

normalise() {
  local f lean_home
  lean_home=$(lean --print-prefix 2>/dev/null || true)
  for f in "$@"; do
    [ -f "$f" ] || continue
    sed -i -e "s#$scratch#\$SCRATCH#g" -e "s#$repo#\$REPO#g" "$f"
    if [ -n "$lean_home" ]; then sed -i -e "s#$lean_home#\$LEAN_HOME#g" "$f"; fi
  done
}

prepare() {
  rm -rf "$tree" "$scratch/mutants"
  mkdir -p "$tree" "$scratch/mutants"
  (cd "$repo" && git ls-files -z | xargs -0 tar -c) | tar -x -C "$tree"
  git -C "$tree" init -q
  git -C "$tree" add -A
  git -C "$tree" -c user.name=study -c user.email=study@localhost commit -qm base
  for f in $(git -C "$repo" ls-tree --name-only "$POWER" research/irfuzz-power/mutants/ | grep '\.patch$'); do
    git -C "$repo" show "$POWER:$f" > "$scratch/mutants/$(basename "$f")"
  done
}

build_one() {  # name -> 0 if built
  local name=$1 log=$res/build-$1.log ok=0
  (cd "$tree/tests/ir-fuzz" && lake build) > "$log" 2>&1 || ok=1
  normalise "$log"
  if [ "$ok" -eq 0 ]; then cp "$tree/tests/ir-fuzz/.lake/build/bin/fuzz" "$bins/$name"; fi
  return "$ok"
}

build() {
  [ -f "$res/build.tsv" ] || printf 'id\tapply\tbuild\tnoguard_build\n' > "$res/build.tsv"
  for id in "$@"; do
    git -C "$tree" checkout -q -- .
    if [ "$id" = base ]; then
      if build_one base; then printf 'base\t-\tok\t-\n' >> "$res/build.tsv"; else
        printf 'base\t-\tfailed\t-\n' >> "$res/build.tsv"; fi
      continue
    fi
    local applied=clean
    if ! git -C "$tree" apply "$scratch/mutants/$id.patch" 2> "$res/apply-$id.log"; then
      if git -C "$tree" apply -3 "$scratch/mutants/$id.patch" >> "$res/apply-$id.log" 2>&1; then
        applied=3way
      else
        printf '%s\tfailed\t-\t-\n' "$id" >> "$res/build.tsv"; continue
      fi
    fi
    rm -f "$res/apply-$id.log"
    if build_one "$id"; then
      printf '%s\t%s\tok\t-\n' "$id" "$applied" >> "$res/build.tsv"
      continue
    fi
    local log=$res/build-$id.log errors guards
    errors=$(grep -c '^error: [^ ]*\.lean:[0-9]' "$log" || true)
    guards=$(grep -c '^error: [^ ]*\.lean:[0-9]*:[0-9]*: Expression' "$log" || true)
    if [ "$errors" -gt 0 ] && [ "$errors" -eq "$guards" ]; then
      local nb=failed files=0 e g
      for _ in 1 2 3 4 5 6; do
        for file in $(sed -n 's/^error: \([^ :]*\.lean\):[0-9]*:[0-9]*: Expression$/\1/p' "$log" | sort -u); do
          # Paths in the log are relative to the package that owns the file.
          if [ -f "$tree/$file" ]; then sed -i 's/^#guard /#eval /' "$tree/$file"
          elif [ -f "$tree/std/$file" ]; then sed -i 's/^#guard /#eval /' "$tree/std/$file"
          fi
          files=$((files + 1))
        done
        if build_one "$id+noguard"; then nb=ok; break; fi
        log=$res/build-$id+noguard.log
        e=$(grep -c '^error: [^ ]*\.lean:[0-9]' "$log" || true)
        g=$(grep -c '^error: [^ ]*\.lean:[0-9]*:[0-9]*: Expression' "$log" || true)
        if [ "$e" -eq 0 ] || [ "$e" -ne "$g" ]; then nb="failed($e errors, $g guards)"; break; fi
      done
      printf '%s\t%s\tguard-failed(%s)\t%s, guards off in %s files\n' "$id" "$applied" "$guards" "$nb" "$files" >> "$res/build.tsv"
    else
      printf '%s\t%s\tfailed(%s errors, %s guards)\t-\n' "$id" "$applied" "$errors" "$guards" >> "$res/build.tsv"
    fi
  done
  git -C "$tree" checkout -q -- .
}

eval_phase() {
  local seed=$1
  shift
  printf '%s\n' "$@" | xargs -P 3 -I{} bash "$here/eval-one.sh" "$bins/{}" \
    "$tree/tests/ir-fuzz/compile.py" "$seed" "$res/{}.s$seed"
  local n
  for n in "$@"; do normalise "$res/$n.s$seed" "$res/$n.s$seed.log" "$res/$n.s$seed.outcomes"; done
}

case "$phase" in
  prepare) prepare ;;
  build) build "$@" ;;
  eval) eval_phase "$@" ;;
  *) echo "unknown phase $phase" >&2; exit 2 ;;
esac

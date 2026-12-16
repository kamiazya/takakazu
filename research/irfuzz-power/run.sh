#!/usr/bin/env bash
# Reproduce the ir-fuzz detection-power study (research/irfuzz-power/README.md).
#
# Usage: bash research/irfuzz-power/run.sh SCRATCH [phase...]
#
# Phases (default: all, in this order):
#   prepare   SCRATCH/tree := `git archive $BASE` of this repository, as a git repository of its
#             own (so the patches apply and revert); if LAKE_SEED names a built checkout of the
#             same revision, its .lake is copied to save the first build.
#   build     the fuzz binary of the unmutated tree (SCRATCH/bins/base), then, per mutant patch
#             (mutants/*.patch, in name order), the tree reverted to the base, the patch applied
#             and `lake build` of tests/ir-fuzz (the generator and every module it imports, with
#             their #guard tests and proofs). A mutant whose build fails is recorded as killed by
#             the build (results/build.tsv); if the build log shows only failing #guard tests,
#             the mutant is built again with every `#guard` of the mutated file turned into
#             `#eval` (variant ID+noguard), so that the fuzz is also measured without the guards.
#   fuzz      every binary through eval-one.sh at 8000 rounds from seed 1 (check.sh's default
#             mode, minimum count 10), three at a time.
#   extra     every mutant binary that survived `fuzz`, and the base, at 8000 rounds from seeds 2
#             and 3, and at 24000 rounds from seed 1 (minimum count 10 throughout).
#   summary   results/summary.tsv from the result files.
#
# Every Lean build waits while another Lean or cargo build runs on the machine, and every
# command runs on at most three cores (taskset -c 0-2).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
scratch=${1:?usage: run.sh SCRATCH [phase...]}
shift
phases=${*:-prepare build fuzz extra summary}
BASE=${BASE:-298993e}
tree=$scratch/tree
bins=$scratch/bins
res=$here/results
mkdir -p "$scratch" "$bins" "$res"
export PATH="$HOME/.elan/bin:$PATH" MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3 TMPDIR="$scratch"
pin="taskset -c 0-2"

wait_builds() {
  while pgrep -f 'lean |lake |cargo |rustc ' >/dev/null; do sleep 30; done
}

prepare() {
  rm -rf "$tree"
  mkdir -p "$tree"
  git -C "$repo" archive "$BASE" | tar -x -C "$tree"
  if [ -n "${LAKE_SEED:-}" ] && [ -d "$LAKE_SEED/.lake" ]; then cp -a "$LAKE_SEED/.lake" "$tree/"; fi
  git -C "$tree" init -q
  git -C "$tree" add -A
  git -C "$tree" -c user.name=study -c user.email=study@localhost commit -qm base
}

build_one() {  # name -> 0 if built, binary copied to bins/name
  local name=$1 log=$res/build-$1.log
  wait_builds
  if (cd "$tree/tests/ir-fuzz" && $pin lake build) > "$log" 2>&1; then
    cp "$tree/tests/ir-fuzz/.lake/build/bin/fuzz" "$bins/$name"
    return 0
  fi
  return 1
}

build() {
  git -C "$tree" checkout -q -- .
  if ! build_one base; then echo "the unmutated tree does not build" >&2; exit 1; fi
  printf 'id\tbuild\tnoguard_build\n' > "$res/build.tsv"
  for patch in "$here"/mutants/*.patch; do
    id=$(basename "$patch" .patch)
    git -C "$tree" checkout -q -- .
    git -C "$tree" apply "$patch"
    if build_one "$id"; then
      printf '%s\tok\t-\n' "$id" >> "$res/build.tsv"
      continue
    fi
    log=$res/build-$id.log
    # Which kind of failure: only failing #guard tests, or something else (a proof, a type).
    errors=$(grep -c '^error: [^ ]*\.lean:[0-9]' "$log" || true)
    guards=$(grep -c '^error: [^ ]*\.lean:[0-9]*:[0-9]*: Expression' "$log" || true)
    if [ "$errors" -gt 0 ] && [ "$errors" -eq "$guards" ]; then
      file=$(sed -n 's|^+++ b/||p' "$patch")
      sed -i 's/^#guard /#eval /' "$tree/$file"
      if build_one "$id+noguard"; then nb=ok; else nb=failed; fi
      printf '%s\tguard-failed(%s)\t%s\n' "$id" "$guards" "$nb" >> "$res/build.tsv"
    else
      printf '%s\tfailed(%s errors, %s guards)\t-\n' "$id" "$errors" "$guards" >> "$res/build.tsv"
    fi
  done
  git -C "$tree" checkout -q -- .
}

eval_many() {  # rounds seed tag names...
  local rounds=$1 seed=$2 tag=$3
  shift 3
  printf '%s\n' "$@" | $pin xargs -P 3 -I{} bash "$here/eval-one.sh" "$bins/{}" \
    "$tree/tests/ir-fuzz/compile.py" "$rounds" "$seed" 10 "$res/{}.$tag"
}

fuzz() {
  # shellcheck disable=SC2046
  eval_many 8000 1 s1r8000 $(ls "$bins")
}

extra() {
  local names=(base)
  for f in "$res"/*.s1r8000; do
    id=$(basename "$f" .s1r8000)
    [ "$id" = base ] && continue
    grep -q 'verdict=survived' "$f" && names+=("$id")
  done
  eval_many 8000 2 s2r8000 "${names[@]}"
  eval_many 8000 3 s3r8000 "${names[@]}"
  eval_many 24000 1 s1r24000 "${names[@]}"
}

summary() {
  python3 -I "$here/summarize.py" "$here"
}

for phase in $phases; do
  echo "==> $phase"
  "$phase"
done

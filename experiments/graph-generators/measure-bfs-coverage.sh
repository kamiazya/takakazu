#!/usr/bin/env bash
# Measure the structural coverage of the test graphs of the certifying-bfs experiment, run by
# hand and not in CI (this experiment does not depend on that one to build or check). The record
# is of a commit of that experiment's pull request (#431) from before it was squash-merged into
# main, so the commit is not on main: fetch it with `git fetch origin pull/431/head` first.
#
# Steps: check out REV (default: the commit recorded in records/certifying-bfs.json) in a temporary git worktree under
# $TMPDIR, build that experiment's generator there and print its vectors, convert its graphs
# (adapt_bfs_vectors.py), classify them with this experiment's classifier (`lake exe generate
# classify`), write the record (coverage_record.py) and compare it with the committed
# records/certifying-bfs.json, the date apart. The worktree is removed at the end.
#
# Usage: bash experiments/graph-generators/measure-bfs-coverage.sh [REV]
#   --update  write the new record to records/certifying-bfs.json instead of comparing
set -euo pipefail

update=0
rev=
for arg in "$@"; do
  case "$arg" in
    --update) update=1 ;;
    -*) echo "usage: measure-bfs-coverage.sh [--update] [REV]" >&2; exit 2 ;;
    *) rev="$arg" ;;
  esac
done

cd "$(dirname "$0")"
if [ -z "$rev" ]; then
  rev=$(python3 -c 'import json; print(json.load(open("records/certifying-bfs.json"))["commit"])')
fi
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
commit=$(git rev-parse "$rev^{commit}")
work=$(mktemp -d)
cleanup() {
  git worktree remove --force "$work/tree" 2>/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT
git worktree add --quiet --detach "$work/tree" "$commit"
# The directory of that experiment in the checkout, found by its lakefile.
lakefile=$(git -C "$work/tree" ls-files -- '*/certifying-bfs/lakefile.toml')
[ -n "$lakefile" ] || { echo "no certifying-bfs experiment at $commit" >&2; exit 1; }
bfs="$work/tree/$(dirname "$lakefile")"
(cd "$bfs" && lake build generate >/dev/null && lake exe generate vectors) > "$work/vectors.txt"

mkdir -p out records
lake build generate >/dev/null
python3 -I adapt_bfs_vectors.py "$work/vectors.txt" out/bfs-base-graphs.txt out/bfs-all-graphs.txt
lake exe generate classify out/bfs-base-graphs.txt > out/bfs-base-classes.txt
lake exe generate classify out/bfs-all-graphs.txt > out/bfs-all-classes.txt
python3 -I coverage_record.py write "$commit" out/bfs-base-classes.txt out/bfs-all-classes.txt \
  > out/certifying-bfs.json
python3 -I coverage_record.py check out/certifying-bfs.json
if [ "$update" = 1 ]; then
  cp out/certifying-bfs.json records/certifying-bfs.json
  echo "wrote records/certifying-bfs.json"
else
  python3 -I ../../scripts/tested-claims.py same records/certifying-bfs.json out/certifying-bfs.json
  echo "the measurement equals records/certifying-bfs.json"
fi

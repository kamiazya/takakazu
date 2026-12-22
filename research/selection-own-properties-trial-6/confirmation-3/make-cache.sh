#!/usr/bin/env bash
# Produce the warm build cache of the third registration (CONFIRMATION-3.md, "The cache"), once,
# before registration. It builds the pinned, unmutated E′ and nothing else:
#
#   1. `git archive` of E′ (b64ae72) into <parent>/<name>.build (a plain tree: no .git, no
#      .lake, nothing of the trial directory; E′'s tree holds no trial package);
#   2. `lake build` there, with LEAN_NUM_THREADS=1 and no LAKE_ variable set: the default target
#      of the root package (`Evidentc`, every module of the library) and the modules of `std`
#      (package `evident`) that it imports. This is the build of comb Ep's first step;
#   3. the two build directories Lake wrote, `.lake` and `std/.lake`, are moved to
#      <parent>/<name>/.lake and <parent>/<name>/std/.lake (the layout check.sh's cache_to and
#      cache_return expect, std/ included), and the rest of the tree is deleted;
#   4. the content manifest (confirmation-3/cachecheck.py manifest) is printed to
#      <parent>/<name>.manifest.txt.
#
# It refuses to run when another Lean build is running, when a LAKE_ variable is set, when Lake's
# artifact cache directories exist, or when the targets exist. The build log goes to
# <parent>/<name>.build.log; only its summary (exit code, counts) is recorded in CONFIRMATION-3.md.
#
#   LC_ALL=C LEAN_NUM_THREADS=1 confirmation-3/make-cache.sh <absolute parent directory>
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C LEAN_NUM_THREADS=1
EP=b64ae728afa2c8b8702df9f1d35c2fee06b2f264
NAME=t6c3-cache-Ep-b64ae72
parent=${1:-}
case "$parent" in /*) ;; *) echo "usage: make-cache.sh <absolute parent directory>" >&2; exit 2 ;; esac
b="$parent/$NAME.build"; c="$parent/$NAME"
for p in "$b" "$c" "$parent/$NAME.build.log" "$parent/$NAME.manifest.txt"; do
  [ -e "$p" ] && { echo "$p exists" >&2; exit 2; }
done
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then echo "another Lean build is running" >&2; exit 2; fi
[ -z "$(env | grep -o '^LAKE_[A-Za-z0-9_]*' || true)" ] || { echo "a LAKE_ variable is set" >&2; exit 2; }
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lake"
for p in "$tc" "${XDG_CACHE_HOME:-$HOME/.cache}/lake"; do
  [ -e "$p" ] && { echo "Lake's artifact cache directory $p exists" >&2; exit 2; }
done
[ "$(git rev-parse "$EP^{commit}")" = "$EP" ] || { echo "E′ is missing" >&2; exit 2; }
mkdir -p "$b"
git -C "$(git rev-parse --show-toplevel)" archive "$EP" | tar -x -C "$b"
[ -f "$b/Evidentc/Realization/Select.lean" ] && [ -f "$b/std/Evident/Verification/Assurance.lean" ] \
  || { echo "the extraction of E′ is incomplete" >&2; exit 1; }
echo "E′ extracted: $(find "$b" -type f | wc -l) files"
start=$(date -u +%s)
set +e
(cd "$b" && lake build) > "$parent/$NAME.build.log" 2>&1
rc=$?
set -e
echo "lake build at E′: exit $rc, $(( $(date -u +%s) - start )) s"
echo "lines 'Built': $(grep -c '\] Built ' "$parent/$NAME.build.log" || true); 'Replayed': $(grep -c '\] Replayed ' "$parent/$NAME.build.log" || true)"
tail -n 1 "$parent/$NAME.build.log"
[ "$rc" -eq 0 ] || { echo "E′ does not build: no cache is made" >&2; exit 1; }
for p in "$tc" "${XDG_CACHE_HOME:-$HOME/.cache}/lake"; do
  [ -e "$p" ] && { echo "the build created Lake's artifact cache directory $p" >&2; exit 1; }
done
mkdir -p "$c/std"
mv "$b/.lake" "$c/.lake"
mv "$b/std/.lake" "$c/std/.lake"
rm -rf "${b:?}"
python3 -I confirmation-3/cachecheck.py manifest "$c" > "$parent/$NAME.manifest.txt"
echo "cache: $(wc -l < "$parent/$NAME.manifest.txt") files, $(du -sm "$c" | cut -f1) MB"
echo "manifest SHA-256: $(sha256sum "$parent/$NAME.manifest.txt" | cut -d' ' -f1)"

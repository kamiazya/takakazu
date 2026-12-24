#!/usr/bin/env bash
# Pin a build cache of a checkout's commit (ANALYSIS.md 4.4 (a), prototype 2's make-cache step).
#
#   pin.sh CHECKOUT OUTDIR
#
# Recipe, after trial 6's make-cache.sh:
#   1. refuse when OUTDIR or the build directory exists, when a Lean build is running, when a
#      LAKE_ or ELAN_ variable is set, when Lake's artifact cache directory exists, or when the
#      checkout has a change to a tracked file;
#   2. `git archive` of the checkout's HEAD into <parent of OUTDIR>/cache-kit-build-<commit>
#      (a plain tree: no .git, no .lake, no untracked file). The path depends only on the parent
#      and the commit, so two pins of one commit into one parent build at the same path;
#   3. `lake build` there (the default targets), timed, with the peak RSS of the largest child;
#   4. move .lake and std/.lake into OUTDIR, delete the tree, and write OUTDIR/manifest.txt
#      (cachekit.py manifest: commit, toolchain line, lean-toolchain and lake-manifest hashes,
#      toolchain binary hashes, the expected modules, and the SHA-256 of every file of the
#      cache). The manifest step refuses unless the cache holds exactly the expected modules
#      (each with a .trace and a .olean): boundary.py's modules of Evident and Evidentc.
# The build log is OUTDIR/build.log, the summary OUTDIR/pin.log.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "pin: REFUSED: $*" >&2; exit 2; }
[ $# -eq 2 ] || die "usage: pin.sh CHECKOUT OUTDIR"
co=$(cd "$1" && pwd) || die "no checkout $1"
case "$2" in /*) out=$2 ;; *) die "OUTDIR must be absolute" ;; esac
parent=$(dirname "$out")
[ -d "$parent" ] || die "the parent of OUTDIR does not exist"
[ -e "$out" ] && die "$out exists"
commit=$(git -C "$co" rev-parse HEAD) || die "$co is not a git checkout"
[ -z "$(git -C "$co" status --porcelain --untracked-files=no)" ] || die "the checkout has changes to tracked files"
b="$parent/cache-kit-build-$commit"
[ -e "$b" ] && die "$b exists"
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then die "another Lean build is running"; fi
[ -z "$(env | grep -oE '^(LAKE|ELAN)_[A-Za-z0-9_]*' || true)" ] || die "a LAKE_ or ELAN_ variable is set"
for p in "${XDG_CACHE_HOME:-$HOME/.cache}/lake"; do [ -e "$p" ] && die "Lake's artifact cache directory $p exists"; done

mkdir -p "$b"
git -C "$co" archive "$commit" | tar -x -C "$b"
[ -f "$b/lean-toolchain" ] && [ -f "$b/lake-manifest.json" ] || die "the archive has no lean-toolchain or lake-manifest.json"
tcdir="$HOME/.elan/toolchains/$(sed 's/:/---/; s#/#--#' "$b/lean-toolchain")"
[ -e "$tcdir/lake" ] && die "Lake's artifact cache directory $tcdir/lake exists"
echo "pin: commit $commit, toolchain $(cat "$b/lean-toolchain"), build at $b"
set +e
# shellcheck disable=SC2016
python3 -I -c '
import resource, subprocess, sys, time
t = time.monotonic()
with open(sys.argv[1], "wb") as log:
    rc = subprocess.run(["lake", "build"], cwd=sys.argv[2], stdout=log, stderr=subprocess.STDOUT).returncode
print(f"lake build: exit {rc}, wall {time.monotonic() - t:.1f} s, "
      f"peak RSS of the largest child {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024} MiB")
sys.exit(rc)' "$b.build.log" "$b" | tee "$b.pin.log"
rc=${PIPESTATUS[0]}
set -e
log=$b.build.log
echo "lines Built: $(grep -c '\] Built ' "$log" || true), Replayed: $(grep -c '\] Replayed ' "$log" || true); last: $(tail -n 1 "$log")" \
  | tee -a "$b.pin.log"
[ "$rc" -eq 0 ] || die "the commit does not build: no cache is made (log $log)"
[ -e "$tcdir/lake" ] && die "the build created Lake's artifact cache directory $tcdir/lake"
mkdir -p "$out"
mv "$b/.lake" "$out/.lake"
if [ -d "$b/std/.lake" ]; then mkdir -p "$out/std"; mv "$b/std/.lake" "$out/std/.lake"; fi
mv "$log" "$out/build.log"
mv "$b.pin.log" "$out/pin.log"
# The manifest is computed against the checkout, which is clean and at the archived commit.
python3 -I "$kit/cachekit.py" manifest "$out" "$co" > "$out/manifest.txt" || die "manifest failed"
rm -rf "${b:?}"
echo "cache: $(grep -c '^file ' "$out/manifest.txt") files, $(grep -c '^module ' "$out/manifest.txt") expected modules, $(du -sm "$out" | cut -f1) MB" | tee -a "$out/pin.log"
echo "manifest sha256: $(sha256sum "$out/manifest.txt" | cut -c1-64)" | tee -a "$out/pin.log"

#!/usr/bin/env bash
# Use a pinned cache in a checkout of the same commit (ANALYSIS.md 4.4 (a)).
#
#   use.sh [--no-replay] OUTDIR CHECKOUT MANIFEST_SHA256 [LOG]
#
#   1. verify.sh OUTDIR CHECKOUT MANIFEST_SHA256; refuse on any difference;
#   2. replace CHECKOUT/.lake and CHECKOUT/std/.lake by copies of the cache's (OUTDIR is only read),
#      then `cachekit.py verify-copy`: the copied files must equal the registered manifest's
#      `file` lines exactly (no file missing or extra, no link), so a change of the cache between
#      step 1 and the copy is refused;
#   3. `lake build` in CHECKOUT, timed, log to LOG (default OUTDIR/../use-<commit>.log);
#   4. post-run checks: cachekit.py logcheck (a Lake build section that succeeded, and no
#      `Built`/`Building` line for a pinned module), no Lake artifact cache directory was
#      created, and `cachekit.py verify-copy` again: the working tree's .lake and std/.lake
#      still equal the registered manifest's `file` lines (a file replaced during the build is
#      refused);
#   5. unless --no-replay (the default is on, for producing evidence): the kernel replay,
#      `cachekit.py replay`: `lake env leanchecker --fresh <Module>` once per pinned module, into
#      LOG.replay/. Any nonzero exit, a crash included, fails the run. A restored .olean is
#      otherwise trusted as Lake left it, and its declarations are not re-checked by the kernel;
#   6. verify-copy of the working tree once more (after the replay), and verify.sh again (the
#      cache is unchanged);
#   7. under launch.sh only (RUN_ENV_SHA256 and TRIAL_TMPDIR set, TRIAL_TMPDIR/prerun.ok
#      present): write the success stamp TRIAL_TMPDIR/use.ok, as the last step. It binds the
#      run.env digest, the manifest digest, the cache and checkout paths and the SHA-256 of
#      prerun.ok. prerun.sh refuses a run without it (README.md, "Launch"). A use.ok that
#      exists already is refused at the start.
# Exit 0 only when every step holds.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "use: REFUSED: $*" >&2; exit 1; }
replay=yes
if [ "${1-}" = --no-replay ]; then replay=no; shift; fi
[ $# -eq 3 ] || [ $# -eq 4 ] || { echo "usage: use.sh [--no-replay] OUTDIR CHECKOUT MANIFEST_SHA256 [LOG]" >&2; exit 2; }
cache=$(cd "$1" && pwd) || die "no cache $1"
co=$(cd "$2" && pwd) || die "no checkout $2"
sha=$3
log=${4:-$(dirname "$cache")/use-$(git -C "$co" rev-parse HEAD).log}
[ -e "$log" ] && die "$log exists"
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then die "another Lean build is running"; fi
stamp=
if [ -n "${RUN_ENV_SHA256-}" ] && [ -n "${TRIAL_TMPDIR-}" ]; then
  [ -f "$TRIAL_TMPDIR/prerun.ok" ] || die "RUN_ENV_SHA256 is set, but there is no TRIAL_TMPDIR/prerun.ok"
  stamp=$TRIAL_TMPDIR/use.ok
  if [ -e "$stamp" ] || [ -L "$stamp" ]; then die "a success stamp exists already: $stamp"; fi
fi
"$kit/verify.sh" "$cache" "$co" "$sha" || die "verify failed: the cache is not used"
tcdir="$HOME/.elan/toolchains/$(sed 's/:/---/; s#/#--#' "$co/lean-toolchain")"
for p in "${XDG_CACHE_HOME:-$HOME/.cache}/lake" "$tcdir/lake"; do
  [ -e "$p" ] && die "Lake's artifact cache directory $p exists"
done

t0=$(date +%s.%N)
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
cp -a "$cache/.lake" "$co/.lake"
if [ -d "$cache/std/.lake" ]; then cp -a "$cache/std/.lake" "$co/std/.lake"; fi
python3 -I "$kit/cachekit.py" verify-copy "$cache" "$co" "$sha" || die "the copy differs from the registered manifest"
t1=$(date +%s.%N)
set +e
(cd "$co" && lake build) > "$log" 2>&1
rc=$?
set -e
t2=$(date +%s.%N)
printf 'use: copy %.1f s, lake build exit %d in %.1f s; last line: %s\n' \
  "$(echo "$t1 - $t0" | bc)" "$rc" "$(echo "$t2 - $t1" | bc)" "$(tail -n 1 "$log")"
[ "$rc" -eq 0 ] || die "lake build failed (log $log)"
python3 -I "$kit/cachekit.py" logcheck "$cache" "$sha" "$log" || die "the post-run log check failed (log $log)"
for p in "${XDG_CACHE_HOME:-$HOME/.cache}/lake" "$tcdir/lake"; do
  [ -e "$p" ] && die "the build created Lake's artifact cache directory $p"
done
python3 -I "$kit/cachekit.py" verify-copy "$cache" "$co" "$sha" || die "the working tree differs from the registered manifest after the build"
if [ "$replay" = yes ]; then
  python3 -I "$kit/cachekit.py" replay "$cache" "$sha" "$co" "$log.replay" || die "the kernel replay failed ($log.replay)"
else
  echo "use: kernel replay skipped (--no-replay)"
fi
python3 -I "$kit/cachekit.py" verify-copy "$cache" "$co" "$sha" > /dev/null \
  || die "the working tree differs from the registered manifest at the end"
"$kit/verify.sh" "$cache" "$co" "$sha" > /dev/null || die "the cache changed during the run"
if [ -n "$stamp" ]; then
  {
    echo "run-env-sha256 $RUN_ENV_SHA256"
    echo "manifest-sha256 $sha"
    echo "cache $cache"
    echo "checkout $co"
    echo "prerun-sha256 $(sha256sum < "$TRIAL_TMPDIR/prerun.ok" | cut -c1-64)"
    echo "replay $replay"
  } > "$stamp.new" && mv "$stamp.new" "$stamp"
  echo "use: success stamp $stamp"
fi
echo "use: OK"

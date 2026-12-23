#!/usr/bin/env bash
# Use a pinned cache in a checkout of the same commit (ANALYSIS.md 4.4 (a)).
#
#   use.sh OUTDIR CHECKOUT [LOG]
#
#   1. verify.sh OUTDIR CHECKOUT; refuse on any difference;
#   2. replace CHECKOUT/.lake and CHECKOUT/std/.lake by copies of the cache's (OUTDIR is only read);
#   3. `lake build` in CHECKOUT, timed, log to LOG (default OUTDIR/../use-<commit>.log);
#   4. post-run checks: cachekit.py logcheck (no `Built`/`Building` line for a pinned module and
#      a successful end), no Lake artifact cache directory was created, and verify.sh again
#      (the cache is unchanged).
# Exit 0 only when every step holds.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "use: REFUSED: $*" >&2; exit 1; }
[ $# -eq 2 ] || [ $# -eq 3 ] || { echo "usage: use.sh OUTDIR CHECKOUT [LOG]" >&2; exit 2; }
cache=$(cd "$1" && pwd) || die "no cache $1"
co=$(cd "$2" && pwd) || die "no checkout $2"
log=${3:-$(dirname "$cache")/use-$(git -C "$co" rev-parse HEAD).log}
[ -e "$log" ] && die "$log exists"
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then die "another Lean build is running"; fi
"$kit/verify.sh" "$cache" "$co" || die "verify failed: the cache is not used"
tcdir="$HOME/.elan/toolchains/$(sed 's/:/---/; s#/#--#' "$co/lean-toolchain")"
for p in "${XDG_CACHE_HOME:-$HOME/.cache}/lake" "$tcdir/lake"; do
  [ -e "$p" ] && die "Lake's artifact cache directory $p exists"
done

t0=$(date +%s.%N)
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
cp -a "$cache/.lake" "$co/.lake"
if [ -d "$cache/std/.lake" ]; then cp -a "$cache/std/.lake" "$co/std/.lake"; fi
t1=$(date +%s.%N)
set +e
(cd "$co" && lake build) > "$log" 2>&1
rc=$?
set -e
t2=$(date +%s.%N)
printf 'use: copy %.1f s, lake build exit %d in %.1f s; last line: %s\n' \
  "$(echo "$t1 - $t0" | bc)" "$rc" "$(echo "$t2 - $t1" | bc)" "$(tail -n 1 "$log")"
[ "$rc" -eq 0 ] || die "lake build failed (log $log)"
python3 -I "$kit/cachekit.py" logcheck "$cache" "$log" || die "the post-run log check failed (log $log)"
for p in "${XDG_CACHE_HOME:-$HOME/.cache}/lake" "$tcdir/lake"; do
  [ -e "$p" ] && die "the build created Lake's artifact cache directory $p"
done
"$kit/verify.sh" "$cache" "$co" > /dev/null || die "the cache changed during the run"
echo "use: OK"

#!/usr/bin/env bash
# The run's preamble: re-verify the pre-run stamp before any outcome line. A run script calls it
# as its first step (prerun.sh also calls it before starting the run).
#
#   stampcheck.sh [--post-run]
#
# --post-run: prerun.sh calls it so right before POSTRUN: PASS. Every check below is repeated,
# and verify.sh is given `--post-run PKG_DIR`, so the trial package's untracked files are the
# only ones it does not count; a tracked change (a script, a source) or another untracked build
# input (a new Evidentc/*.lean) made by the command is refused.
#
# Exits 4 with `REFUSED: <reason>` when: run.env's digest differs from RUN_ENV_SHA256 or from the
# stamp; a variable of run.env is unset or has another value in the environment; HOME, PATH or
# `lean --version` differ from the stamp; the HEAD of CHECKOUT differs from the stamp; or, with
# REQUIRE_CACHE=1, the cache's manifest digest differs from the stamp or from
# CACHE_MANIFEST_SHA256, or verify.sh refuses the cache.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "stampcheck: REFUSED: $*" >&2; exit 4; }
post=()
if [ "${1-}" = --post-run ] && [ $# -eq 1 ]; then post=(--post-run "$PKG_DIR")
elif [ $# -ne 0 ]; then die "usage: stampcheck.sh [--post-run]"; fi
[ -n "${RUN_ENV_FILE-}" ] && [ -f "$RUN_ENV_FILE" ] || die "RUN_ENV_FILE is unset or missing"
[ -n "${TRIAL_TMPDIR-}" ] && [ -f "$TRIAL_TMPDIR/prerun.ok" ] || die "no stamp TRIAL_TMPDIR/prerun.ok"
stamp="$TRIAL_TMPDIR/prerun.ok"
field() { sed -n "s/^$1 //p" "$stamp" | head -n 1; }
digest=$(sha256sum < "$RUN_ENV_FILE" | cut -c1-64)
[ "$digest" = "${RUN_ENV_SHA256-}" ] || die "run.env's digest $digest is not the registered ${RUN_ENV_SHA256-}"
[ "$digest" = "$(field run-env-sha256)" ] || die "run.env's digest differs from the stamp's"
while IFS= read -r line || [ -n "$line" ]; do
  case "$line" in ''|'#'*) continue ;; esac
  k=${line%%=*}; v=${line#*=}
  [ "${!k-__unset__}" = "$v" ] || die "variable $k is '${!k-<unset>}' in the environment, '$v' in run.env"
done < "$RUN_ENV_FILE"
[ "$HOME" = "$(field home)" ] || die "HOME differs from the stamp"
[ "$PATH" = "$(field path)" ] || die "PATH differs from the stamp"
[ "$(cd "$CHECKOUT" && lean --version)" = "$(field lean)" ] || die "lean --version differs from the stamp"
head=$(git -C "$CHECKOUT" rev-parse HEAD)
[ "$head" = "$(field head)" ] || die "the checkout's HEAD $head is not the stamp's $(field head)"
if [ "${REQUIRE_CACHE-}" = 1 ]; then
  [ -f "$CACHE_DIR/manifest.txt" ] || die "REQUIRE_CACHE=1 and the cache's manifest is missing"
  m=$(sha256sum < "$CACHE_DIR/manifest.txt" | cut -c1-64)
  [ "$m" = "$(field manifest-sha256)" ] || die "the cache's manifest digest $m is not the stamp's"
  [ "$m" = "$CACHE_MANIFEST_SHA256" ] || die "the cache's manifest digest $m is not CACHE_MANIFEST_SHA256"
  vout=$("$kit/verify.sh" "$CACHE_DIR" "$CHECKOUT" "$CACHE_MANIFEST_SHA256" ${post[@]+"${post[@]}"} 2>&1) \
    || { grep '^BAD' <<< "$vout" >&2; die "verify.sh refuses the cache or the checkout"; }
else
  die "REQUIRE_CACHE is not 1"
fi
echo "stampcheck: OK (HEAD $head, manifest $m)"

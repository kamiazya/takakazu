#!/usr/bin/env bash
# Started by launch.sh only, in its clean environment: the pre-run checks, the stamp, the run.
#
#   prerun.sh --preflight-only | -- COMMAND...
#
# 1. launch-guard.sh (variables, cache directory, registered manifest digest, no package
#    directory) and verify.sh CACHE_DIR CHECKOUT CACHE_MANIFEST_SHA256;
# 2. write the stamp TRIAL_TMPDIR/prerun.ok (refused if it exists): run.env's digest, the
#    effective HOME, PATH and `lean --version`, the HEAD of CHECKOUT, the manifest's SHA-256, the
#    time;
# 3. stampcheck.sh, the run's preamble; then COMMAND (with --preflight-only, stop here).
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "prerun: REFUSED: $*" >&2; exit 2; }
[ -n "${RUN_ENV_FILE-}" ] && [ -n "${RUN_ENV_SHA256-}" ] || die "not started by launch.sh"
"$kit/launch-guard.sh" || die "launch-guard refused"
"$kit/verify.sh" "$CACHE_DIR" "$CHECKOUT" "$CACHE_MANIFEST_SHA256" || die "verify refused"
stamp="$TRIAL_TMPDIR/prerun.ok"
[ -d "$TRIAL_TMPDIR" ] || die "TRIAL_TMPDIR $TRIAL_TMPDIR is missing"
[ -e "$stamp" ] && die "a stamp exists already: $stamp"
lean_version=$(cd "$CHECKOUT" && lean --version) || die "lean --version failed in the checkout"
{
  echo "run-env-sha256 $RUN_ENV_SHA256"
  echo "home $HOME"
  echo "path $PATH"
  echo "lean $lean_version"
  echo "head $(git -C "$CHECKOUT" rev-parse HEAD)"
  echo "manifest-sha256 $(sha256sum < "$CACHE_DIR/manifest.txt" | cut -c1-64)"
  echo "time $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$stamp"
echo "PRERUN: PASS (stamp $stamp)"
"$kit/stampcheck.sh"
[ "$1" = --preflight-only ] && exit 0
shift
exec "$@"

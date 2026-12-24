#!/usr/bin/env bash
# Started by launch.sh only, in its clean environment: the pre-run checks, the stamp, the run,
# and the post-run checks.
#
#   prerun.sh --preflight-only | -- COMMAND...
#
# 1. launch-guard.sh (variables, cache directory, registered manifest digest, no package
#    directory) and verify.sh CACHE_DIR CHECKOUT CACHE_MANIFEST_SHA256;
# 2. the stamp TRIAL_TMPDIR/prerun.ok: run.env's digest, the effective HOME, PATH and
#    `lean --version`, the HEAD of CHECKOUT, the manifest's SHA-256, the time.
#    - --preflight-only: TRIAL_TMPDIR must be empty. prerun.ok is written, and next to it
#      preflight.ok, which holds run.env's digest and the SHA-256 of prerun.ok.
#    - a run, TRIAL_TMPDIR empty: prerun.ok is written.
#    - a run after a preflight: TRIAL_TMPDIR must hold exactly prerun.ok and preflight.ok, and
#      both must carry this run.env's digest, and preflight.ok the SHA-256 of this prerun.ok.
#      The run continues from that stamp, and preflight.ok is renamed preflight.used, so the
#      preflight is used once. Anything else in TRIAL_TMPDIR is refused: a stamp of another
#      run.env, prerun.ok deleted or replaced (preflight.ok stays), files of an earlier run.
# 3. stampcheck.sh, the run's preamble; with --preflight-only, stop here;
# 4. COMMAND (not exec'd). When it exits 0, the post-run checks (exit 5 when one fails):
#    - use.sh's success stamp TRIAL_TMPDIR/use.ok exists and names this run.env's digest,
#      CACHE_MANIFEST_SHA256, CACHE_DIR, CHECKOUT and the SHA-256 of this prerun.ok, so a run
#      whose command never ran use.sh, or ran it with other inputs, fails;
#    - `cachekit.py verify-after CACHE_DIR CHECKOUT CACHE_MANIFEST_SHA256 PKG_DIR`: every file
#      of the registered manifest is byte-identical in the working tree's .lake and std/.lake
#      after the command. New files may have been created (check.sh builds EvidentStd in
#      std/.lake); they are listed, and one that shadows a pinned module is refused, as is a
#      symbolic link at or under any .lake, at std, or at PKG_DIR or above it;
#    - `stampcheck.sh --post-run`: every check of the preamble again (run.env, environment,
#      HEAD, the cache and verify.sh), with only PKG_DIR/ left out of the untracked-input
#      check, so a tracked change or a new build input outside PKG_DIR made by the command
#      fails the run.
#    The POSTRUN line says whether use.sh ran the kernel replay (`replay yes|no` of use.ok). A
#    run without the replay passes: --no-replay is the caller's choice.
#    A nonzero exit of COMMAND is passed on, and the post-run checks are not run.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "prerun: REFUSED: $*" >&2; exit 2; }
post() { echo "postrun: REFUSED: $*" >&2; exit 5; }
[ -n "${RUN_ENV_FILE-}" ] && [ -n "${RUN_ENV_SHA256-}" ] || die "not started by launch.sh"
"$kit/launch-guard.sh" || die "launch-guard refused"
"$kit/verify.sh" "$CACHE_DIR" "$CHECKOUT" "$CACHE_MANIFEST_SHA256" || die "verify refused"
[ -d "$TRIAL_TMPDIR" ] && [ ! -L "$TRIAL_TMPDIR" ] || die "TRIAL_TMPDIR $TRIAL_TMPDIR is missing or a link"
stamp="$TRIAL_TMPDIR/prerun.ok"
pre="$TRIAL_TMPDIR/preflight.ok"
sha() { sha256sum < "$1" | cut -c1-64; }
field() { sed -n "s/^$1 //p" "$2" | head -n 1; }
contents=$(cd "$TRIAL_TMPDIR" && ls -A | LC_ALL=C sort | tr '\n' ' ')
write_stamp() {
  local lean_version
  lean_version=$(cd "$CHECKOUT" && lean --version) || die "lean --version failed in the checkout"
  {
    echo "run-env-sha256 $RUN_ENV_SHA256"
    echo "home $HOME"
    echo "path $PATH"
    echo "lean $lean_version"
    echo "head $(git -C "$CHECKOUT" rev-parse HEAD)"
    echo "manifest-sha256 $(sha "$CACHE_DIR/manifest.txt")"
    echo "time $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  } > "$stamp"
}
if [ -z "$contents" ]; then
  write_stamp
  if [ "$1" = --preflight-only ]; then
    printf 'run-env-sha256 %s\nprerun-sha256 %s\n' "$RUN_ENV_SHA256" "$(sha "$stamp")" > "$pre"
  fi
elif [ "$1" = --preflight-only ]; then
  die "TRIAL_TMPDIR is not empty (it holds: $contents); a preflight needs an empty one"
elif [ "$contents" = "preflight.ok prerun.ok " ] && [ -f "$pre" ] && [ ! -L "$pre" ] && [ -f "$stamp" ] \
  && [ ! -L "$stamp" ]; then
  [ "$(field run-env-sha256 "$pre")" = "$RUN_ENV_SHA256" ] \
    || die "the preflight in TRIAL_TMPDIR was made for another run.env (digest $(field run-env-sha256 "$pre"))"
  [ "$(field prerun-sha256 "$pre")" = "$(sha "$stamp")" ] || die "prerun.ok is not the stamp that the preflight wrote"
  [ "$(field run-env-sha256 "$stamp")" = "$RUN_ENV_SHA256" ] || die "prerun.ok was made for another run.env"
  mv "$pre" "$TRIAL_TMPDIR/preflight.used"
  echo "prerun: continuing from the preflight's stamp"
else
  die "TRIAL_TMPDIR holds files of another launch (it holds: $contents); it must be empty, or hold exactly the prerun.ok and preflight.ok of a preflight with this run.env"
fi
echo "PRERUN: PASS (stamp $stamp)"
"$kit/stampcheck.sh"
[ "$1" = --preflight-only ] && exit 0
shift
set +e
"$@"
rc=$?
set -e
[ "$rc" -eq 0 ] || { echo "prerun: the command exited $rc; no post-run check" >&2; exit "$rc"; }
use="$TRIAL_TMPDIR/use.ok"
[ -f "$use" ] && [ ! -L "$use" ] || post "no success stamp of use.sh ($use): the run did not use the cache through use.sh"
cache=$(cd "$CACHE_DIR" && pwd) co=$(cd "$CHECKOUT" && pwd)
[ "$(field run-env-sha256 "$use")" = "$RUN_ENV_SHA256" ] || post "use.ok names another run.env digest"
[ "$(field manifest-sha256 "$use")" = "$CACHE_MANIFEST_SHA256" ] || post "use.ok names another manifest digest"
[ "$(field cache "$use")" = "$cache" ] || post "use.ok names another cache: $(field cache "$use")"
[ "$(field checkout "$use")" = "$co" ] || post "use.ok names another checkout: $(field checkout "$use")"
[ "$(field prerun-sha256 "$use")" = "$(sha "$stamp")" ] || post "use.ok was not written after this run's prerun.ok"
python3 -I "$kit/cachekit.py" verify-after "$CACHE_DIR" "$CHECKOUT" "$CACHE_MANIFEST_SHA256" "$PKG_DIR" \
  || post "a pinned file of the working tree's .lake differs from the registered manifest after the command, or a new file shadows a pinned module"
"$kit/stampcheck.sh" --post-run > /dev/null 2> "$TRIAL_TMPDIR/postrun-stampcheck.err" \
  || { cat "$TRIAL_TMPDIR/postrun-stampcheck.err" >&2; post "the stamp check after the command refused (a tracked change, a new build input outside PKG_DIR, or the run.env, HEAD or cache differ)"; }
echo "POSTRUN: PASS (use.ok matches; every pinned file is unchanged; kernel replay $(field replay "$use"))"

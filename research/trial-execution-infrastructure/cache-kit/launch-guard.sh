#!/usr/bin/env bash
# Refuse to start a run whose cache environment is incomplete, instead of degrading to a cold
# build (trial 6's registration 3 ran without its cache because the variable never reached the
# run script).
#
#   CACHE_DIR=... CACHE_MANIFEST_SHA256=... CHECKOUT=... PKG_DIR=... launch-guard.sh [-- COMMAND...]
#
# Required variables, each set and non-empty:
#   CACHE_DIR              the pinned cache (pin.sh's OUTDIR): must hold .lake and manifest.txt
#   CACHE_MANIFEST_SHA256  the registered SHA-256 of CACHE_DIR/manifest.txt
#   CHECKOUT               the checkout the run builds
#   PKG_DIR                the trial package's path relative to CHECKOUT (e.g. research/t7pkg):
#                          it must not exist yet (trial 7's latent defect, p1c-2/RESULT.md:39)
# When every check holds and a COMMAND is given, it is executed under `env -i` with only the
# required variables and HOME, PATH, LC_ALL, LEAN_NUM_THREADS and RUSTUP_TOOLCHAIN (when set),
# so the run sees exactly what was checked.
set -euo pipefail
die() { echo "launch-guard: REFUSED: $*" >&2; exit 2; }
for v in CACHE_DIR CACHE_MANIFEST_SHA256 CHECKOUT PKG_DIR; do
  [ -n "${!v-}" ] || die "required variable $v is unset or empty"
done
[ -d "$CACHE_DIR" ] || die "the cache directory $CACHE_DIR is missing"
[ -d "$CACHE_DIR/.lake" ] || die "the cache directory $CACHE_DIR has no .lake"
[ -f "$CACHE_DIR/manifest.txt" ] || die "the cache directory $CACHE_DIR has no manifest.txt"
[[ "$CACHE_MANIFEST_SHA256" =~ ^[0-9a-f]{64}$ ]] || die "CACHE_MANIFEST_SHA256 is not 64 lower-case hex digits"
got=$(sha256sum < "$CACHE_DIR/manifest.txt" | cut -c1-64)
[ "$got" = "$CACHE_MANIFEST_SHA256" ] || die "manifest.txt has SHA-256 $got, not the registered $CACHE_MANIFEST_SHA256"
[ -d "$CHECKOUT" ] || die "the checkout $CHECKOUT is missing"
case "/$PKG_DIR/" in */../*|*/./*|//*) die "PKG_DIR must be a plain relative path: $PKG_DIR" ;; esac
if [ -e "$CHECKOUT/$PKG_DIR" ] || [ -L "$CHECKOUT/$PKG_DIR" ]; then
  die "the package directory $CHECKOUT/$PKG_DIR already exists (use a fresh checkout)"
fi
echo "launch-guard: OK (cache $CACHE_DIR, manifest $CACHE_MANIFEST_SHA256, checkout $CHECKOUT, package $PKG_DIR)" >&2
[ $# -eq 0 ] && exit 0
[ "$1" = -- ] || die "usage: launch-guard.sh [-- COMMAND...]"
shift
[ $# -gt 0 ] || die "no command after --"
keep=(CACHE_DIR="$CACHE_DIR" CACHE_MANIFEST_SHA256="$CACHE_MANIFEST_SHA256" CHECKOUT="$CHECKOUT" PKG_DIR="$PKG_DIR"
      HOME="$HOME" PATH="$PATH")
for v in LC_ALL LEAN_NUM_THREADS RUSTUP_TOOLCHAIN; do [ -n "${!v-}" ] && keep+=("$v=${!v}"); done
exec env -i "${keep[@]}" "$@"

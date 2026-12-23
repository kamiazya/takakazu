#!/usr/bin/env bash
# Refuse a pinned cache unless it and the checkout equal its manifest exactly.
#
#   verify.sh OUTDIR CHECKOUT
#
# Exit 0 only when every manifest line equals the line computed now: the checkout's commit, its
# lean-toolchain line, the hashes of lean-toolchain and lake-manifest.json (and std/'s), the
# hashes of the toolchain binaries, and the set and SHA-256 of every file of the cache. Any
# difference, missing line or extra line is refused (exit 1) with a `BAD` reason per line; there
# is no way to list and explain a difference. Also refused: a change to a tracked file of the
# checkout, a LAKE_ or ELAN_ variable, and an elan that resolves `lake` in the checkout to
# another toolchain directory than the manifest's line names.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "verify: REFUSED: $*" >&2; exit 1; }
[ $# -eq 2 ] || { echo "usage: verify.sh OUTDIR CHECKOUT" >&2; exit 2; }
[ -d "$1" ] || die "no cache directory $1"
[ -d "$2" ] || die "no checkout $2"
[ -z "$(env | grep -oE '^(LAKE|ELAN)_[A-Za-z0-9_]*' || true)" ] || die "a LAKE_ or ELAN_ variable is set"
python3 -I "$kit/cachekit.py" verify "$1" "$2" || die "the cache or the checkout differs from the manifest"
# Only reached when the checkout's toolchain line equals the manifest's, so elan downloads nothing.
want="$HOME/.elan/toolchains/$(sed -n 's/^lean-toolchain //p' "$1/manifest.txt" | sed 's/:/---/; s#/#--#')/bin/lake"
got=$(cd "$2" && elan which lake) || die "elan cannot resolve lake in the checkout"
[ "$got" = "$want" ] || die "elan resolves lake to $got, not $want (an override?)"
echo "verify: OK"

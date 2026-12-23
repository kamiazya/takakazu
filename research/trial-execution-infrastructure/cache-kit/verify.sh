#!/usr/bin/env bash
# Refuse a pinned cache unless it and the checkout equal its registered manifest exactly.
#
#   verify.sh OUTDIR CHECKOUT MANIFEST_SHA256
#
# MANIFEST_SHA256 is the registered SHA-256 of OUTDIR/manifest.txt. The manifest's bytes are read
# once, hashed and compared with it, and those bytes are what is parsed (cachekit.py verify).
# Exit 0 only when every manifest line equals the line computed now: the checkout's commit and
# root, its lean-toolchain line, the hashes of lean-toolchain and lake-manifest.json (and std/'s),
# the hashes of the toolchain binaries, and the set and SHA-256 of every file of the cache. Any
# difference, missing line or extra line is refused (exit 1) with a `BAD` reason per line; there
# is no way to list and explain a difference. Also refused:
#   - a symbolic link anywhere in the cache, including OUTDIR itself, `.lake`, `std`,
#     `std/.lake` and manifest.txt; build.log and pin.log must be regular files;
#   - a change to a tracked file of the checkout, and an untracked or ignored build input in it
#     (a `.lean`, `.olean` or `.ilean` file, a lakefile, lake-manifest.json or lean-toolchain,
#     outside .lake and std/.lake);
#   - a LAKE_ or ELAN_ variable, and an elan that resolves `lake` in the checkout to another
#     toolchain directory than the manifest's line names.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "verify: REFUSED: $*" >&2; exit 1; }
[ $# -eq 3 ] || { echo "usage: verify.sh OUTDIR CHECKOUT MANIFEST_SHA256" >&2; exit 2; }
[ -d "$2" ] || die "no checkout $2"
[ -z "$(env | grep -oE '^(LAKE|ELAN)_[A-Za-z0-9_]*' || true)" ] || die "a LAKE_ or ELAN_ variable is set"
python3 -I "$kit/cachekit.py" verify "$1" "$2" "$3" || die "the cache or the checkout differs from the manifest"
echo "verify: OK"

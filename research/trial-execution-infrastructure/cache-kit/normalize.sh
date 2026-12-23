#!/usr/bin/env bash
# Print a check.sh log with its three run-dependent parts replaced, for the before/after diff
# (records/COMPARISON.md):
#   - the names of `mktemp -d` directories, /tmp/tmp<8 characters> -> /tmp/TMP;
#   - Lake's job counters, [<n>/<m>] -> [N/M] (the first on a line);
#   - a duration at the end of a line, ` (<n>ms)` or ` (<n>s)` -> ` (T)`.
# Nothing else is changed.
#
#   normalize.sh LOG
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: normalize.sh LOG" >&2; exit 2; }
sed -E 's#/tmp/tmp[A-Za-z0-9_]{8}#/tmp/TMP#g; s#\[[0-9]+/[0-9]+\]#[N/M]#; s# \([0-9.]+m?s\)$# (T)#' "$1"

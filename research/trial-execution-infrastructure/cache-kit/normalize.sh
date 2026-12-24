#!/usr/bin/env bash
# Print a check.sh log with its three run-dependent parts replaced, for the before/after diff
# (records/COMPARISON.md):
#   - the names of `mktemp -d` directories, /tmp/tmp<8 characters> -> /tmp/TMP;
#   - the position n of a Lake job line (cachekit.py LOG_FORMAT: `<icon> [n/m]( (Optional))?
#     <verb> `, at the start of the line), [<n>/<m>] -> [N/<m>]. The total m, the icon, the verb
#     and the caption are kept, so a different job total or a different job is still a
#     difference. A `[a/b]` anywhere else (another program's counter) is not changed;
#   - a duration at the end of a line, ` (<n>ms)` or ` (<n>s)` -> ` (T)`.
# Nothing else is changed.
#
#   normalize.sh LOG
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: normalize.sh LOG" >&2; exit 2; }
sed -E 's#/tmp/tmp[A-Za-z0-9_]{8}#/tmp/TMP#g; s#^([^ ]+ )\[[0-9]+/([0-9]+)\]( \(Optional\))? ([A-Za-z0-9_]+) #\1[N/\2]\3 \4 #; s# \([0-9.]+m?s\)$# (T)#' "$1"

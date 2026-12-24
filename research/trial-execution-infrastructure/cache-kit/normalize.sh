#!/usr/bin/env bash
# Print a check.sh log with its three run-dependent parts replaced, for the before/after diff
# (records/COMPARISON.md):
#   - the names of `mktemp -d` directories, /tmp/tmp<8 characters> -> /tmp/TMP;
#   - the position n of a Lake job line, [<n>/<m>] -> [N/<m>]. A Lake job line starts with one
#     of the icons that Lake v4.36.0 prints there (Lake/Build/Run.lean `reportJob`: ✔, ⊘, or
#     LogLevel.icon in Lake/Util/Log.lean: ℹ, ⚠, ✖), a space, `[n/m]`, ` (Optional)` or not,
#     a space and a verb. The total m, the icon, the verb and the caption are kept, so a
#     different job total or a different job is still a difference. A `[a/b]` anywhere else,
#     also after another first word such as `info:`, is not changed;
#   - a duration at the end of a line, ` (<n>ms)` or ` (<n>s)` -> ` (T)`.
# Nothing else is changed.
#
#   normalize.sh LOG
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: normalize.sh LOG" >&2; exit 2; }
sed -E 's#/tmp/tmp[A-Za-z0-9_]{8}#/tmp/TMP#g; s#^((✔|⊘|ℹ|⚠|✖) )\[[0-9]+/([0-9]+)\]( \(Optional\))? ([A-Za-z0-9_]+) #\1[N/\3]\4 \5 #; s# \([0-9.]+m?s\)$# (T)#' "$1"

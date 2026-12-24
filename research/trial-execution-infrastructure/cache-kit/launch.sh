#!/usr/bin/env bash
# The only command a run is started with (prototype 2; trial 6 ANALYSIS-2.md, "Design").
#
#   launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only
#   launch.sh RUN_ENV RUN_ENV_SHA256 -- COMMAND...
#
# RUN_ENV holds `KEY=VALUE` lines (and `#` comments) from the allowlist below. RUN_ENV_SHA256 is
# its registered digest. launch.sh refuses (exit 2) when the file's SHA-256 differs from the pin,
# when a line is malformed, a key is outside the allowlist or repeated, a required key is missing
# or empty, or REQUIRE_CACHE is not 1. It then starts a clean environment (`env -i`) holding
# only the file's lines, RUN_ENV_FILE and RUN_ENV_SHA256, and runs prerun.sh in it. prerun.sh
# runs the pre-run checks, writes the stamp (or continues from a preflight's stamp of the same
# run.env), runs stampcheck.sh and the command, and then the post-run checks: use.sh's success
# stamp for this run, and the working tree against the manifest. The operator never retypes a
# variable.
set -euo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "launch: REFUSED: $*" >&2; exit 2; }
REQUIRED="CACHE_DIR CACHE_MANIFEST_SHA256 CHECKOUT PKG_DIR TRIAL_TMPDIR REQUIRE_CACHE HOME PATH LC_ALL LEAN_NUM_THREADS"
OPTIONAL="RUSTUP_TOOLCHAIN"
[ $# -ge 3 ] || die "usage: launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only | -- COMMAND..."
f=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
[ -f "$f" ] || die "no run.env at $1"
[[ "$2" =~ ^[0-9a-f]{64}$ ]] || die "RUN_ENV_SHA256 is not 64 lower-case hex digits"
got=$(sha256sum < "$f" | cut -c1-64)
[ "$got" = "$2" ] || die "run.env has SHA-256 $got, not the registered $2"
declare -A seen=()
vars=()
while IFS= read -r line || [ -n "$line" ]; do
  case "$line" in ''|'#'*) continue ;; esac
  [[ "$line" =~ ^([A-Z_][A-Z0-9_]*)=(.*)$ ]] || die "malformed line in run.env: $line"
  k=${BASH_REMATCH[1]}
  case " $REQUIRED $OPTIONAL " in *" $k "*) ;; *) die "key outside the allowlist: $k" ;; esac
  [ -z "${seen[$k]-}" ] || die "key repeated in run.env: $k"
  seen[$k]=1
  vars+=("$line")
done < "$f"
for k in $REQUIRED; do
  v=$(printf '%s\n' "${vars[@]}" | sed -n "s/^$k=//p")
  [ -n "$v" ] || die "required variable $k is missing or empty in run.env"
done
[ "$(printf '%s\n' "${vars[@]}" | sed -n 's/^REQUIRE_CACHE=//p')" = 1 ] || die "REQUIRE_CACHE is not 1"
case "$3" in
  --preflight-only) [ $# -eq 3 ] || die "nothing may follow --preflight-only" ;;
  --) [ $# -ge 4 ] || die "no command after --" ;;
  *) die "usage: launch.sh RUN_ENV RUN_ENV_SHA256 --preflight-only | -- COMMAND..." ;;
esac
exec env -i "${vars[@]}" RUN_ENV_FILE="$f" RUN_ENV_SHA256="$2" bash "$kit/prerun.sh" "${@:3}"

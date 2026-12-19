#!/usr/bin/env bash
# Build a scratch Lake package once per lakefile variant, each time in a fresh directory with
# no .lake, and record which .olean files `lake build` left. Compare with an expectation file.
#
# Usage: run.sh [EXPECTED [OUTDIR [VARIANT...]]]   build the variants (all by default) into
#                                                  OUTDIR (default: results), compare with
#                                                  EXPECTED (default: expected.tsv); exit 1 on
#                                                  any mismatch
#        run.sh compare FILE_A FILE_B              print "same" or "different" for two
#                                                  observed .olean sets; exit 1 if different
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)

if [ "${1:-}" = compare ]; then
  if diff -q "$2" "$3" >/dev/null; then echo "same: $2 $3"; exit 0
  else echo "different: $2 $3"; diff "$2" "$3"; exit 1; fi
fi

expected=${1:-$here/expected.tsv}
out=${2:-$here/results}
shift $(( $# < 2 ? $# : 2 ))
variants=("$@")
if [ ${#variants[@]} -eq 0 ]; then
  variants=($(cd "$here/variants" && ls *.toml | sed 's/\.toml$//'))
fi
mkdir -p "$out"
prefix=$(cd "$here" && lean --print-prefix)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
summary="$out/summary.tsv"
printf '# variant\tlake-exit\tseconds\toleans\n' > "$summary"
status=0
for v in "${variants[@]}"; do
  pkg="$work/$v"
  mkdir -p "$pkg"
  cp -R "$here/src/." "$pkg/"
  [ -d "$here/overlays/$v" ] && cp -R "$here/overlays/$v/." "$pkg/"
  cp "$here/variants/$v.toml" "$pkg/lakefile.toml"
  cp "$repo/lean-toolchain" "$pkg/lean-toolchain"
  start=$(date +%s.%N)
  (cd "$pkg" && lake build -v) > "$out/$v.log" 2>&1
  code=$?
  secs=$(echo "$(date +%s.%N) - $start" | bc)
  sed -i -e "s|$pkg|<pkg>|g" -e "s|$prefix|<toolchain>|g" "$out/$v.log"
  lib="$pkg/.lake/build/lib/lean"
  if [ -d "$lib" ]; then
    (cd "$lib" && find . -name '*.olean' | sed 's|^\./||; s|\.olean$||' | LC_ALL=C sort) > "$out/$v.oleans"
  else
    : > "$out/$v.oleans"
  fi
  oleans=$(tr '\n' ' ' < "$out/$v.oleans" | sed 's/ $//')
  printf '%s\t%s\t%.1f\t%s\n' "$v" "$code" "$secs" "$oleans" >> "$summary"
  want=$(awk -F'\t' -v v="$v" '$1 == v' "$expected")
  if [ -z "$want" ]; then
    echo "NO-EXPECTATION $v: exit $code; built: $oleans"; status=1; continue
  fi
  want_code=$(printf '%s' "$want" | cut -f2)
  want_oleans=$(printf '%s' "$want" | cut -f3)
  got_code=$([ "$code" = 0 ] && echo 0 || echo nonzero)
  if [ "$got_code" = "$want_code" ] && [ "$oleans" = "$want_oleans" ]; then
    echo "MATCH    $v: exit $got_code; built: ${oleans:-(none)}"
  else
    echo "MISMATCH $v: exit $got_code (expected $want_code); built: ${oleans:-(none)} (expected ${want_oleans:-(none)})"
    status=1
  fi
done
exit $status

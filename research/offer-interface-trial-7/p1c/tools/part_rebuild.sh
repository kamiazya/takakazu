#!/usr/bin/env bash
# BF-part-X (PROBLEMS.md 5.1; DECISIONS.md 8): in the built worktree of F, sources unchanged,
# remove the build outputs of module X and of every module that imports X transitively (by
# trial 4's tools/imports.py, plus the root module `Evidentc`), then rebuild.
# Usage: part_rebuild.sh F_WT IMPORTS_PY MODULE
set -u
w=$1; imports=$2; x=$3
cd "$w" || exit 2
git diff --quiet && git diff --cached --quiet || { echo "STOP: F's worktree has a change"; exit 2; }
mods="$x"
for m in $(find Evidentc -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort) Evidentc; do
  [ "$m" = "$x" ] && continue
  python3 -I "$imports" "$w" none "$m" "$x" >/dev/null 2>&1 || mods="$mods $m"
done
n=0
for m in $mods; do
  p=${m//.//}
  for f in .lake/build/lib/lean/$p.* .lake/build/ir/$p.*; do [ -e "$f" ] && { rm -f "$f"; n=$((n+1)); }; done
done
echo "modules: $(echo $mods | wc -w) ($mods); files removed: $n"
lake build 2>&1 | grep -E '^(✔|✖|error|Build)' | tail -n 40
rc=${PIPESTATUS[0]}
git diff --quiet || { echo "STOP: the build changed a source"; exit 2; }
exit "$rc"

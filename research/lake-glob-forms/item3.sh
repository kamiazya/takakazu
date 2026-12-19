#!/usr/bin/env bash
# Item 3: compare the module names tests/library/boundary.py derives from file paths with what
# Lake and Lean do with the same files. boundary.py is run as it is, never modified.
#
# Builds, in a temporary directory, a tree in the layout boundary.py reads (Evidentc.lean,
# Evidentc/, std/Evident.lean, std/EvidentStd.lean), with three files whose names are not
# plain identifiers. That tree is also a Lake package whose library Evidentc has the globs
# of the repository's lakefile. Then:
#   1. boundary.py modules ROOT       (the names check.sh turns into imports)
#   2. lake build -v                  (the .olean files Lake leaves, and its module names)
#   3. boundary.py built ROOT         (its Evidentc lines only: std is not built here)
#   4. lean on one-line probes: each name as boundary.py prints it, and escaped by hand.
# Output: OUTDIR (default: results/item3).
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=${1:-$here/results/item3}
mkdir -p "$out"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT

mkdir -p "$root/Evidentc/my-dir" "$root/std"
printf 'import Evidentc.A\n' > "$root/Evidentc.lean"
printf 'def a : Nat := 1\n' > "$root/Evidentc/A.lean"
printf 'def dotted : Nat := 4\n' > "$root/Evidentc/Foo.Bar.lean"
printf 'def dashed : Nat := 5\n' > "$root/Evidentc/my-dir/X.lean"
printf 'def digit : Nat := 6\n' > "$root/Evidentc/1X.lean"
printf 'def e : Nat := 0\n' > "$root/std/Evident.lean"
printf 'def es : Nat := 0\n' > "$root/std/EvidentStd.lean"
printf 'name = "fake"\ndefaultTargets = ["Evidentc"]\n\n[[lean_lib]]\nname = "Evidentc"\nglobs = ["Evidentc", "Evidentc.+"]\n' \
  > "$root/lakefile.toml"
cp "$repo/lean-toolchain" "$root/lean-toolchain"

python3 -I "$repo/tests/library/boundary.py" modules "$root" > "$out/modules.txt" 2> "$out/modules.err"
echo "boundary.py modules: exit $?" > "$out/summary.txt"

(cd "$root" && lake build -v) > "$out/lake-build.log" 2>&1
echo "lake build: exit $?" >> "$out/summary.txt"
sed -i -e "s|$root|<root>|g" -e "s|$(cd "$root" && lean --print-prefix)|<toolchain>|g" "$out/lake-build.log"
(cd "$root/.lake/build/lib/lean" && find . -name '*.olean' | sed 's|^\./||' | LC_ALL=C sort) > "$out/oleans.txt"

python3 -I "$repo/tests/library/boundary.py" built "$root" > "$out/built.out" 2> "$out/built.err.all"
echo "boundary.py built: exit $? (std is not built here; see built.err for Evidentc lines)" >> "$out/summary.txt"
grep '^Evidentc' "$out/built.err.all" > "$out/built.err"
rm -f "$out/built.err.all"

# Probes: first each name exactly as boundary.py prints it (what check.sh writes after
# `import `), then the same module with Lean's escaping.
: > "$out/probes.txt"
while read -r name; do
  printf 'import %s\n' "$name"
done < "$out/modules.txt" > "$root/probe-list"
printf 'import Evidentc.«Foo.Bar»\nimport Evidentc.«my-dir».X\nimport Evidentc.«1X»\n' >> "$root/probe-list"
i=0
while read -r line; do
  i=$((i + 1))
  printf '%s\n\n#eval 0\n' "$line" > "$root/Probe$i.lean"
  (cd "$root" && lake env lean "Probe$i.lean") > "$root/probe.out" 2>&1 && res=ok || res=FAIL
  msg=$(head -3 "$root/probe.out" | tr '\n' ' ' | sed "s|$root/||g")
  printf '%s\t%s\t%s\n' "$res" "$line" "$msg" >> "$out/probes.txt"
done < "$root/probe-list"
cat "$out/summary.txt"

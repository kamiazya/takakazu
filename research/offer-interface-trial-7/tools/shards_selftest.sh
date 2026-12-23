#!/usr/bin/env bash
# Self-test of the trial copy of shards.py (PREREGISTRATION.md section 7.1), text only.
# Usage: shards_selftest.sh REPO
# Reads F's tests/library/axioms/ from F = 49b2f425... with git archive; runs nothing of the trial.
#  1. every one of F's 105 shards: `count` passes, with EXPECTED = its lines that start a report
#     (lines beginning with a quote, counted by grep, not by the tool);
#  2. all shards together: `count ALL 2496` passes (PREREGISTRATION.md section 3: 2496 entries);
#  3. `names ALL` equals the names cut from the report lines by sed, line for line;
#  4. descriptive: the trial 4 original on the same shards (it fails on the names with a quote);
#  negative controls, each must make `count` exit 1 with the stated message:
#  N1 one entry removed (count 2495); N2 one entry's axioms altered (sorryAx added);
#  N3 one entry altered to a malformed report; N4 one name altered to contain a space.
set -u
repo=$1
here="$(cd "$(dirname "$0")" && pwd)"
tool="$here/shards.py"
F=49b2f4250ec34c67722acd4ef473ab8b8286e6da
export LC_ALL=C
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }
[ "$(git -C "$repo" rev-parse "$F^{tree}")" = a335c2fc43b1f85700e091a189f64903436196bf ] \
  && ok "F's tree is a335c2fc…" || bad "F's tree id"
echo "tool: sha256 $(sha256sum < "$tool" | cut -c1-64)"
git -C "$repo" archive "$F" tests/library/axioms | tar -x -C "$tmp"
dir="$tmp/tests/library/axioms"
n=$(ls "$dir"/*.txt | wc -l)
[ "$n" -eq 105 ] && ok "105 shards" || bad "$n shards, expected 105"
cat "$dir"/*.txt > "$tmp/all.txt"
echo "lines not starting a report (wrapped): $(grep -cv "^'" "$tmp/all.txt")"

# 1. Each shard.
pass=0
for f in "$dir"/*.txt; do
  e=$(grep -c "^'" "$f")
  if python3 -I "$tool" count "$f" "$e" > "$tmp/one.out" 2>&1; then pass=$((pass+1))
  else bad "1 $(basename "$f"): $(cat "$tmp/one.out")"; fi
done
[ "$pass" -eq 105 ] && ok "1 each of the 105 shards: count equal to its report lines, no other axiom" \
  || bad "1 $pass of 105 shards pass"

# 2. All together.
python3 -I "$tool" count "$tmp/all.txt" 2496 > "$tmp/all.out" 2>&1; rc=$?
sed "s#$tmp/##" "$tmp/all.out"
[ "$rc" -eq 0 ] && grep -q ": 2496 theorems; 0 with another axiom$" "$tmp/all.out" \
  && ok "2 all shards: 2496 theorems, 0 with another axiom" || bad "2 all shards (rc $rc)"

# 3. Names, against an independent cut.
python3 -I "$tool" names "$tmp/all.txt" > "$tmp/names.tool"
sed -n "s/^'\([^ ]*\)' \(depends on axioms\|does not depend on any axioms\).*/\1/p" "$tmp/all.txt" > "$tmp/names.sed"
if cmp -s "$tmp/names.tool" "$tmp/names.sed" && [ "$(wc -l < "$tmp/names.tool")" -eq 2496 ]; then
  ok "3 names: 2496, equal to the sed cut; with a quote: $(grep -c "'" "$tmp/names.tool")"
  grep "'" "$tmp/names.tool" | sed 's/^/       /'
else bad "3 names differ from the sed cut"; diff "$tmp/names.sed" "$tmp/names.tool" | head; fi

# 4. Descriptive: the original.
git -C "$repo" show ef8c9b6:research/realization-offer-trial/tools/shards.py > "$tmp/orig.py"
of=0; for f in "$dir"/*.txt; do python3 -I "$tmp/orig.py" count "$f" >/dev/null 2>&1 || { of=$((of+1)); echo "       original fails: $(basename "$f")"; }; done
echo "info 4 the trial 4 original fails on $of shards"

# Negative controls.
neg() { # ID FILE EXPECTED_MESSAGE
  python3 -I "$tool" count "$2" 2496 > "$tmp/neg.out" 2>&1; local rc=$?
  if [ "$rc" -eq 1 ] && grep -qF "$3" "$tmp/neg.out"; then ok "$1 detected (rc 1): $(grep -F "$3" "$tmp/neg.out" | head -1 | sed "s#$tmp/##")"
  else bad "$1 not detected (rc $rc): $(sed "s#$tmp/##" "$tmp/neg.out" | head -3)"; fi
}
target="'Evidentc.Ir.U64.toNat_append'' depends on axioms: [propext, Quot.sound]"
grep -qxF "$target" "$tmp/all.txt" || bad "the target entry of the controls is not in F's shards"
grep -vxF "$target" "$tmp/all.txt" > "$tmp/n1.txt"
neg N1 "$tmp/n1.txt" "expected 2496 theorems, found 2495"
python3 -I -c "import sys; t=open(sys.argv[1]).read(); o=sys.argv[2]; assert t.count(o)==1; open(sys.argv[3],'w').write(t.replace(o, o.replace('Quot.sound]', 'Quot.sound, sorryAx]')))" "$tmp/all.txt" "$target" "$tmp/n2.txt"
neg N2 "$tmp/n2.txt" "another axiom: Evidentc.Ir.U64.toNat_append': ['propext', 'Quot.sound', 'sorryAx']"
python3 -I -c "import sys; t=open(sys.argv[1]).read(); o=sys.argv[2]; open(sys.argv[3],'w').write(t.replace(o, o.replace('depends on axioms', 'depend on axioms')))" "$tmp/all.txt" "$target" "$tmp/n3.txt"
neg N3 "$tmp/n3.txt" "malformed report"
python3 -I -c "import sys; t=open(sys.argv[1]).read(); o=sys.argv[2]; open(sys.argv[3],'w').write(t.replace(o, o.replace('toNat_append', 'toNat append')))" "$tmp/all.txt" "$target" "$tmp/n4.txt"
neg N4 "$tmp/n4.txt" "malformed report"

[ "$fail" -eq 0 ] && echo "SELFTEST OK" || echo "SELFTEST FAIL"
exit "$fail"

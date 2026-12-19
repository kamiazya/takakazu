#!/usr/bin/env bash
# N6: disable each check of the prototype in turn, rebuild, and list the theorems that fail.
# Each mutant must make at least one control or proof fail (M5, the fallback, is stopped by the
# proofs of select_ok_mem and select_undeclared before the controls are reached). The source is
# restored after each mutant (and on exit); the script fails if the restored sha256 differs.
set -uo pipefail
cd "$(dirname "$0")"
F=Realizations/Substitution.lean
BAK=$(mktemp)
cp "$F" "$BAK"
SUM=$(sha256sum "$F" | cut -d' ' -f1)
trap 'cp "$BAK" "$F"; rm -f "$BAK"' EXIT

run() {
  local name=$1 from=$2 to=$3
  cp "$BAK" "$F"
  python3 -I - "$F" "$from" "$to" <<'EOF'
import sys
p, a, b = sys.argv[1:]
s = open(p).read()
assert s.count(a) == 1, f"pattern not found once: {a!r}"
open(p, "w").write(s.replace(a, b))
EOF
  local out
  out=$(lake build 2>&1)
  local failed
  failed=$(printf '%s\n' "$out" | grep -oE "^error: Realizations/[A-Za-z]+\.lean:[0-9]+" | sort -u | tr '\n' ' ')
  if [ -z "$failed" ]; then
    echo "$name: NOT CAUGHT (build passed)"
  else
    echo "$name: caught at $failed"
  fi
}

run M1-covers "    else [.outsideSpace b.name x]" "    else []"
run M2-failures "        if need.req.failures.contains (c.name, c.kind) then []" "        if true then []"
run M3-accuracy "          if b.decl.success x v && !need.accept x v then" "          if false then"
run M4-status "  (if need.status.ble b.claim.status then []" "  (if true then []"
run M6-kind-swap "  | .outsideSpace .. => .precondition" "  | .outsideSpace .. => .capability"
run M7-no-table-check "  (keys.zipIdx.filter fun (k, i) => (keys.take i).contains k).map" "  (keys.zipIdx.filter fun (_, _) => false).map"
run M5-fallback "  | none => .error [.undeclared src dst need]" "  | none => match table with | s :: _ => .ok s | [] => .error [.undeclared src dst need]"

cp "$BAK" "$F"
[ "$(sha256sum "$F" | cut -d' ' -f1)" = "$SUM" ] || { echo "NOT RESTORED"; exit 1; }
echo "restored: $SUM"
lake build 2>&1 | tail -1

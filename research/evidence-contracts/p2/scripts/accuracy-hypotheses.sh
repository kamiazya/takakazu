#!/usr/bin/env bash
# Audit of P2-2 (amendment N9): every theorem of EvidenceGen whose statement mentions an accuracy
# (`.Holds`) or `Realizes` must have, in its statement, a proven link level or request
# (`Level.proven`), a `maxErrorProven'` value, or a negation (a refusal). Prints each such theorem
# with the reason it passes; exits nonzero if one has none. `--teeth` adds a theorem stated without
# any of them (its proof is a `sorry`, in a temporary file only) and must make the audit fail.
# Run from p2/ after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo 'import EvidenceGen'
  echo 'set_option format.width 1000000'
  grep -h '^theorem ' EvidenceGen/*.lean | awk '{print "#check @EvidenceGen." $2}'
  if [ "${1:-}" = "--teeth" ]; then
    echo 'theorem EvidenceGen.teeth_meets (x : BitVec 32) :'
    echo '    (Evident.Computation.Accuracy.within 2).Holds 1 x.toNat := by sorry'
    echo '#check @EvidenceGen.teeth_meets'
  fi
} > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" > "$tmp/out.txt" || true
python3 -I - "$tmp/out.txt" "$tmp/Audit.lean" <<'EOF'
import sys
text = open(sys.argv[1], encoding="utf-8").read()
entries, cur = [], None
for line in text.splitlines():
    if line.startswith(sys.argv[2] + ":"):
        if "declaration uses 'sorry'" in line or "declaration uses `sorry`" in line:
            cur = None
            continue
        sys.exit("unexpected diagnostic: " + line)
    if line.startswith("@EvidenceGen.") or line.startswith("EvidenceGen."):
        cur = [line]
        entries.append(cur)
    elif cur is not None:
        cur.append(line)
    else:
        sys.exit("unexpected output: " + line)
bad, n = [], 0
for e in entries:
    s = " ".join(e)
    name = s.split(" ", 1)[0].lstrip("@")
    if ".Holds" not in s and "Realizes" not in s:
        continue
    n += 1
    reasons = [r for r, k in [("proven level/request", "Level.proven"),
                              ("proven value", "maxErrorProven'"),
                              ("negation", "¬")] if k in s]
    print(f"{name}: {', '.join(reasons) if reasons else 'NONE'}")
    if not reasons:
        bad.append(name)
print(f"accuracy-hypotheses: {n} theorems mention an accuracy, {len(bad)} without a proven hypothesis")
sys.exit(1 if bad else 0)
EOF

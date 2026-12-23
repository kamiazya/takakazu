#!/usr/bin/env python3
"""Project the reference and one output mutant's grid onto what that mutant produces (B4).

Usage:
  python3 -I tools/project.py ROW REFERENCE MUTANT OUTDIR
  python3 -I tools/project.py --table

p3/OUTPUT-MUTANTS.md. REFERENCE is the reference of B3 (`mains/T7GridPrint.lean`) and MUTANT the
output of `mains/T7OutPrint.lean ROW`, both one JSON object per line. Writes OUTDIR/reference.jsonl
and OUTDIR/mutant.jsonl, which keep only the lines of the groups (`mode`) that ROW produces
(the table below), and, in a line where the mutant's `generate` is `not-produced`, drop the field
`generate` from both files. Trial 4's `compare.py` then compares the two files. Prints one line:
`project <ROW>: groups <g>; <n> cells kept; <k> generate fields not produced`. Exit codes: 0
written, 1 when the two files do not hold the same cells in the same order, 2 on a usage error.
It decides nothing: the classification is OUTPUT-MUTANTS.md's.
"""
import json
import sys
from pathlib import Path

# row -> groups whose outputs the row's functions produce (OUTPUT-MUTANTS.md, "Groups").
GROUPS = {
    "F": "FISG",
    "A1": "F", "A2": "F", "H1": "F", "A3": "F", "A4": "F", "A8": "F",
    "A5": "FG", "A6": "FG", "A7": "FG", "H3": "FG", "O8′": "FG",
    "A9": "I", "A10": "I", "H2": "IG",
    "A11": "S", "A12": "S",
    "O6": "G", "O7": "G",
}

NOT_PRODUCED = "not-produced"


def main(argv):
    if argv == ["--table"]:
        for row, groups in GROUPS.items():
            print(f"{row}\t{groups}")
        return 0
    if len(argv) != 4 or argv[0] not in GROUPS:
        print(__doc__, file=sys.stderr)
        return 2
    row, ref_path, mut_path, outdir = argv[0], Path(argv[1]), Path(argv[2]), Path(argv[3])
    groups = GROUPS[row]
    ref = [l for l in ref_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    mut = [l for l in mut_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    if len(ref) != len(mut):
        print(f"project {row}: {len(ref)} reference lines, {len(mut)} mutant lines",
              file=sys.stderr)
        return 1
    out_ref, out_mut, dropped = [], [], 0
    for n, (lr, lm) in enumerate(zip(ref, mut), 1):
        r, m = json.loads(lr), json.loads(lm)
        if (r["mode"], r["list"]) != (m["mode"], m["list"]):
            print(f"project {row}: line {n} holds different cells", file=sys.stderr)
            return 1
        if r["mode"] not in groups:
            continue
        if m.get("generate") == NOT_PRODUCED:
            r.pop("generate", None)
            m.pop("generate", None)
            dropped += 1
        out_ref.append(json.dumps(r, ensure_ascii=False, separators=(",", ":")))
        out_mut.append(json.dumps(m, ensure_ascii=False, separators=(",", ":")))
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "reference.jsonl").write_text("".join(l + "\n" for l in out_ref), encoding="utf-8")
    (outdir / "mutant.jsonl").write_text("".join(l + "\n" for l in out_mut), encoding="utf-8")
    print(f"project {row}: groups {groups}; {len(out_ref)} cells kept; "
          f"{dropped} generate fields not produced")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

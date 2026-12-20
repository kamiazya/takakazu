#!/usr/bin/env python3
"""Write the run files of the control N1 (PREREGISTRATION.md, Negative controls).

Usage: python3 -I controls/n1.py RUN OUTDIR

RUN is the passing run of `pD` (65,537 lines `x y`). Writes one file per case into OUTDIR,
named after the case; check.sh judges each with the oracle, unchanged, and compares the
verdict with the one that oracle/SPEC.md fixes.
"""
import sys
from pathlib import Path


def bump(lines, x, by):
    out = list(lines)
    k, y = out[x].split(" ")
    out[x] = f"{k} {int(y) + by}"
    return out


def main():
    if len(sys.argv) != 3:
        print("usage: n1.py RUN OUTDIR", file=sys.stderr)
        return 2
    lines = Path(sys.argv[1]).read_text().splitlines()
    if len(lines) != 65537:
        print(f"n1: the run has {len(lines)} lines, not 65537", file=sys.stderr)
        return 1
    cases = {
        "missing32768": lines[:32768] + lines[32769:],
        "dup100": lines[:101] + [lines[100]] + lines[101:],
        "swap10_11": lines[:10] + [lines[11], lines[10]] + lines[12:],
        "extra65537": lines + ["65537 45875"],
        "drop65536": lines[:65536],
        "plus3at1000": bump(lines, 1000, 3),
        "plus1at1000": bump(lines, 1000, 1),
        "plus2at1000": bump(lines, 1000, 2),
        "zeroat65536": lines[:65536] + ["65536 0"],
    }
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for name, ls in cases.items():
        (out / f"{name}.txt").write_text("".join(line + "\n" for line in ls))
    return 0


if __name__ == "__main__":
    sys.exit(main())

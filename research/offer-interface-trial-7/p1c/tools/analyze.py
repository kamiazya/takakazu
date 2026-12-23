#!/usr/bin/env python3
"""Read the `CAL` lines of p1c/out/Cal<Group>.out and print one row per problem
(PROBLEMS.md section 4): the maxRecDepth need (the smallest ladder level that passes, with every
larger level passing too), the heartbeats and ms of the run under 262144, and each failure's
first error line. Usage: python3 -I tools/analyze.py OUTDIR"""
import re
import sys
from pathlib import Path

LADDER = [512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144]
LINE = re.compile(r"^CAL (\S+)_(hb|r\d+) heartbeats=(\d+) ms=(\d+) ok=(true|false) err=(.*)$")
RESOURCE = ("maximum recursion depth has been reached", "deep recursion detected")


def main():
    out = Path(sys.argv[1])
    rows, order = {}, []
    for g in "RASKGH":
        for line in (out / f"Cal{g}.out").read_text(encoding="utf-8").splitlines():
            m = LINE.match(line)
            if not m:
                continue
            pid, run, hb, ms, ok, err = m.groups()
            if pid not in rows:
                rows[pid] = {"group": g, "runs": {}}
                order.append(pid)
            rows[pid]["runs"][run] = (int(hb), int(ms), ok == "true", err)
    print("| Id | maxRecDepth need | heartbeats (under 262144) | ms | failures below the need |")
    print("| --- | --- | --- | --- | --- |")
    worst = {"rec": 0, "hb": 0, "ms": 0}
    bad = []
    for pid in order:
        runs = rows[pid]["runs"]
        hb, ms, ok, err = runs.get("hb", (0, 0, False, "missing"))
        passed = [lv for lv in LADDER if runs.get(f"r{lv}", (0, 0, False, ""))[2]]
        need = None
        for i, lv in enumerate(LADDER):
            if all(runs.get(f"r{x}", (0, 0, False, ""))[2] for x in LADDER[i:]):
                need = lv
                break
        fails = sorted({runs[f"r{lv}"][3] for lv in LADDER
                        if f"r{lv}" in runs and not runs[f"r{lv}"][2]})
        other = [e for e in fails if not any(p in e for p in RESOURCE)]
        if need is None or not ok or other or len(runs) != len(LADDER) + 1:
            bad.append(pid)
        else:
            worst["rec"] = max(worst["rec"], need)
            worst["hb"] = max(worst["hb"], hb)
            worst["ms"] = max(worst["ms"], ms)
        below = "; ".join(fails) if fails else "none"
        print(f"| {pid} | {need if need else 'NONE'} | {hb} | {ms} | {below} |")
    print()
    print(f"problems: {len(order)}; without a need or with another error: {bad if bad else 'none'}")
    print(f"largest need: maxRecDepth {worst['rec']}, heartbeats {worst['hb']}, ms {worst['ms']}")


if __name__ == "__main__":
    main()

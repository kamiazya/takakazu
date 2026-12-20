#!/usr/bin/env python3
"""Compare oracle A's grid with the trial's grid (PREREGISTRATION.md, `compare.py`).

Usage:
  python3 -I compare.py ORACLE TRIAL [--mode plain|feasible]
  python3 -I compare.py --selftest

Each input has one JSON object per line, in oracle A's schema (oracle/SELECT_SPEC.md). A cell is
identified by its keys mode, list, sites, request, quality and claims. With --mode, only the
oracle's lines of that mode are read (the trial's file holds one mode). The output is one line
per cell whose lines differ, by its keys:

  DIFF <cell> <field>: oracle <value> trial <value>   (one line per differing field)
  MISSING <cell>      (in the oracle's output, not in the trial's)
  EXTRA <cell>        (in the trial's output, not in the oracle's)

then `cells: <n> compared, <d> differ, <m> missing, <e> extra`. Exit code 0 when no cell
differs, is missing or is extra, 1 otherwise, 2 on malformed input. It decides nothing else.
"""
import json
import sys

KEYS = ("mode", "list", "sites", "request", "quality", "claims")


def cell_key(obj):
    return tuple(json.dumps(obj[k], sort_keys=True) for k in KEYS)


def show(key):
    return " ".join(f"{k}={v}" for k, v in zip(KEYS, key))


def load(lines, mode=None):
    out = {}
    for n, line in enumerate(lines, 1):
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as e:
            raise ValueError(f"line {n}: not JSON ({e})")
        if not isinstance(obj, dict) or any(k not in obj for k in KEYS):
            raise ValueError(f"line {n}: not an object with the keys {KEYS}")
        if mode is not None and obj["mode"] != mode:
            continue
        key = cell_key(obj)
        if key in out:
            raise ValueError(f"line {n}: the cell {show(key)} twice")
        out[key] = obj
    return out


def compare(oracle, trial):
    """Returns (report lines, compared, differ, missing, extra)."""
    report, differ = [], 0
    missing = [k for k in oracle if k not in trial]
    extra = [k for k in trial if k not in oracle]
    compared = 0
    for key, o in oracle.items():
        if key not in trial:
            continue
        compared += 1
        t = trial[key]
        fields = sorted(set(o) | set(t))
        bad = [f for f in fields if o.get(f, "<absent>") != t.get(f, "<absent>")]
        if bad:
            differ += 1
            for f in bad:
                report.append(f"DIFF {show(key)} {f}: oracle {json.dumps(o.get(f, '<absent>'))} "
                              f"trial {json.dumps(t.get(f, '<absent>'))}")
    report += [f"MISSING {show(k)}" for k in missing]
    report += [f"EXTRA {show(k)}" for k in extra]
    return report, compared, differ, len(missing), len(extra)


def run(oracle_lines, trial_lines, mode=None):
    oracle = load(oracle_lines, mode)
    trial = load(trial_lines)
    report, compared, differ, missing, extra = compare(oracle, trial)
    report.append(f"cells: {compared} compared, {differ} differ, {missing} missing, {extra} extra")
    return report, (differ == 0 and missing == 0 and extra == 0)


def selftest():
    """The three cases that the preregistration fixes, on a synthetic grid in the schema."""
    def line(**kw):
        obj = {"mode": "plain", "list": "L1", "sites": ["rust"], "request": "R0",
               "quality": "QA", "claims": [], "decision": "refused", "names": [],
               "subjects": [], "offer": None, "label": None, "tieRule": None, "check": None}
        obj.update(kw)
        return json.dumps(obj, sort_keys=True, separators=(",", ":"))
    base = [line(claims=[], decision="refused"),
            line(claims=["K1"], decision="chosen", names=["direct"], offer="direct", label="TD",
                 check="passes"),
            line(claims=["K2"], decision="chosen", names=["split"], offer="split", label="TS",
                 check="passes"),
            line(mode="feasible", claims=["K1"], decision="chosen", names=["direct"],
                 offer="direct", label="TD")]
    ok = True
    # 1. Identical inputs: no difference.
    rep, good = run(base, base)
    ok &= good and rep == ["cells: 4 compared, 0 differ, 0 missing, 0 extra"]
    print("selftest 1 identical:", "ok" if good else "FAIL", rep[-1])
    # 2. One field of one line changed: exactly that cell.
    changed = list(base)
    obj = json.loads(changed[2])
    obj["label"] = "TD"
    changed[2] = json.dumps(obj, sort_keys=True, separators=(",", ":"))
    rep, good = run(base, changed)
    want = ['DIFF mode="plain" list="L1" sites=["rust"] request="R0" quality="QA" claims=["K2"] '
            'label: oracle "TS" trial "TD"',
            "cells: 4 compared, 1 differ, 0 missing, 0 extra"]
    case2 = (not good) and rep == want
    ok &= case2
    print("selftest 2 one field:", "ok" if case2 else "FAIL", rep)
    # 3. One line removed: exactly that cell, as missing.
    rep, good = run(base, base[:1] + base[2:])
    want = ['MISSING mode="plain" list="L1" sites=["rust"] request="R0" quality="QA" claims=["K1"]',
            "cells: 3 compared, 0 differ, 1 missing, 0 extra"]
    case3 = (not good) and rep == want
    ok &= case3
    print("selftest 3 one line removed:", "ok" if case3 else "FAIL", rep)
    # 4. --mode: the oracle's lines of the other mode are not read.
    rep, good = run(base, base[:3], mode="plain")
    case4 = good and rep == ["cells: 3 compared, 0 differ, 0 missing, 0 extra"]
    ok &= case4
    print("selftest 4 mode filter:", "ok" if case4 else "FAIL", rep[-1])
    print("SELFTEST OK" if ok else "SELFTEST FAIL")
    return 0 if ok else 1


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    mode = None
    if len(argv) == 4 and argv[2] == "--mode":
        mode = argv[3]
        argv = argv[:2]
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        with open(argv[0]) as f:
            oracle_lines = f.read().splitlines()
        with open(argv[1]) as f:
            trial_lines = f.read().splitlines()
        report, good = run(oracle_lines, trial_lines, mode)
    except ValueError as e:
        print(f"compare: {e}", file=sys.stderr)
        return 2
    for r in report:
        print(r)
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

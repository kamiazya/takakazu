#!/usr/bin/env python3
"""B6: the positive controls of section 6.3 on a grid output (PREREGISTRATION.md, section 6.2, B6).

Usage: python3 -I tools/positive.py OUT.jsonl

OUT.jsonl is the output of the grid (F's, `mains/T7GridPrint.lean`, or the reference's), in the
format of GRID.md. The expected answers are those of `spec/SPEC.md`, section 3, at the grid cells
below. Prints `PASS <control>` or `FAIL <control>: <why>` per control, then a summary. Exit
codes: 0 all run controls pass (P3 is never run), 1 a control fails, 2 a cell is missing or the
input is malformed, 3 none fails but P6 was not run.

The cells. Group F's indices are [range, domain, need accuracy, contract accuracy, need sites,
site, proof, level, label] (GRID.md). SPEC.md's common inputs (section 2) are: need accuracy
`within 2` (index 3), contract accuracy `exact` (0), need sites `{rust}` (1), label `a` (0).
The range and the domain are the same list in H1 (index 0 for both). In H3 the range is wider
than the domain and has no completeness part (range `[0,65535]`, index 0; domain `[0,9]`,
index 1).

- P1 (H1): F [0,0,3,0,1,0,0,0,0]: `fit` is `fits`.
- P2 (H3): F [0,1,3,0,1,0,0,0,0]: `fit` is `unknown domain`.
- P3 (H4): **not on the grid.** No range form of the grid has a completeness part (GRID.md), so no
  cell has a `notCovered` cover. This control is not run here; that is stated in advance
  (p3/README.md, "Open").
- P4 (H1, H6; H2, H8): F [0,0,3,0,1,0,0,0,0]: `fit` `fits` and `plan` `true`. At WGSL,
  F [0,0,3,0,1,1,0,0,0]: `fit` `unfit site` and `plan` `false`.
- P5 (H10): F [0,0,3,0,1,0,1,1,0] (no proof, request `tested`): `plan` `false`; `values` not
  `[]`; `asks` holds a requirement `(code-link,<status>,…)` whose status ends in `tested`.
- P6 (tie by structure): the keys `direct` and `split` (S [tie, 2, 0, 1]). Their subjects
  `subject-0` < `subject-1` prefer `direct` by name. Under `leastName` (tie index 1), the decision
  is `tieBroken k …`, where `k` is the least `CandidateId` by group I's cell
  I [0,0,0,1,0,0] (`le12`: `direct` ≤ `split`). Under `refuse` (tie index 0), it is `tie …`. The
  key order is read from the output itself, not assumed. P6's premise is that the name order
  prefers the candidate with the **greater** `CandidateId`, so P6 is run only when `split` is the
  least (`le12` is `false`). When `direct` is the least, no cell of group S meets the premise
  (the subjects follow the model index); the control prints `NOT RUN` and does not pass.
"""
import json
import sys

FCELL = {"P1": [0, 0, 3, 0, 1, 0, 0, 0, 0], "P2": [0, 1, 3, 0, 1, 0, 0, 0, 0],
         "P4w": [0, 0, 3, 0, 1, 1, 0, 0, 0], "P5": [0, 0, 3, 0, 1, 0, 1, 1, 0]}


def main(argv):
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    cells = {}
    try:
        for line in open(argv[0], encoding="utf-8"):
            if line.strip():
                o = json.loads(line)
                cells[(o["mode"], tuple(o["list"]))] = o
    except (ValueError, KeyError) as e:
        print(f"positive: malformed input ({e})", file=sys.stderr)
        return 2

    def get(g, ix):
        c = cells.get((g, tuple(ix)))
        if c is None:
            raise KeyError(f"{g} {ix}")
        return c
    results, not_run = [], []
    try:
        p1, p2, p4w, p5 = (get("F", FCELL[k]) for k in ("P1", "P2", "P4w", "P5"))
        results.append(("P1 covered and fitting", p1.get("fit") == "fits", p1.get("fit")))
        results.append(("P2 unknown cover", p2.get("fit") == "unknown domain", p2.get("fit")))
        results.append(("P4 plan at Rust", p1.get("fit") == "fits" and p1.get("plan") == "true",
                        (p1.get("fit"), p1.get("plan"))))
        results.append(("P4 unfit .site at WGSL",
                        p4w.get("fit") == "unfit site" and p4w.get("plan") == "false",
                        (p4w.get("fit"), p4w.get("plan"))))
        asks = p5.get("asks", "")
        link = [r for r in asks.strip("[]").split("),(") if r.lstrip("(").startswith("code-link,")]
        ok5 = (p5.get("plan") == "false" and p5.get("values") not in (None, "[]") and
               any(r.split(",")[1].endswith("tested") for r in link if len(r.split(",")) > 1))
        results.append(("P5 tested-only entry", ok5, (p5.get("plan"), p5.get("values"), asks)))
        le12 = get("I", [0, 0, 0, 1, 0, 0]).get("le12")
        lt = get("S", [1, 2, 0, 1]).get("decision", "")
        rf = get("S", [0, 2, 0, 1]).get("decision", "")
        if le12 == "false":
            results.append(("P6 tie by structure, leastName", lt.startswith("tieBroken split "), lt))
            results.append(("P6 tie by structure, refuse", rf.startswith("tie "), rf))
        else:
            not_run.append(f"P6 tie by structure: le12 is {le12}, the name order does not prefer "
                           "the greater CandidateId at any cell of group S")
    except KeyError as e:
        print(f"positive: cell {e} is missing", file=sys.stderr)
        return 2
    bad = 0
    for name, ok, seen in results:
        if ok:
            print(f"PASS {name}")
        else:
            bad += 1
            print(f"FAIL {name}: {seen}")
    not_run.insert(0, "P3 refuted cover: no cell of the grid has a range form with a completeness part")
    for n in not_run:
        print(f"NOT RUN {n}")
    print(f"positive: {len(results)} checks, {bad} failing, {len(not_run)} not run")
    return 1 if bad else (3 if len(not_run) > 1 else 0)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

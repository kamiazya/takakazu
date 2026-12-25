#!/usr/bin/env python3
"""Compare the grid harness with the oracle, cell by cell (PREREGISTRATION.md, sections 5-7,
Amendment 3).

Usage (from the package directory, with `python3 -I`):

  compare.py grid   --exe BIN [--exe2 BIN2] --workers W --scratch DIR --out JSON
                    [--stop-on P0,P3,...]
  compare.py subset --exe BIN --out JSON

`grid` streams the oracle's grid (`oracle/policy_oracle.py grid`) and, beside it, the cells
of the harness `BIN` (and `BIN2`, which must then agree with `BIN` on every cell: the zero
copy against the product). The harness runs as `W` processes per executable (`serve` mode),
each on disjoint ranges of cells; their chunks are compared in cell order and deleted once
compared, so the grid is never stored. With `--stop-on`, the run stops at the first cell, in
cell order, in which one of the listed predictions fails (Amendment 3, item 2).

`subset` runs the reverse-order subset on `BIN` and on the oracle and compares them, with the
number of eligible cells, the stride and the hash of the subset list.

The checks of one cell:

  P0   every field equals the oracle's (selection, chosen offer, policy stated, selection
       record's adopted names, strict view where the path states a record, the three plans,
       the generated result);
  P1   P1d (i): the path's strict entry on its `pol.request` equals `PlanV0.check` and O14 for
       each offer; P1d (ii): on the strict slice, the path's `checkUnder` equals both for the
       code;
  V0   `PlanV0`'s input, built by the trial package, equals the oracle's request (Amendment 3);
  P2   P2b; P3 P3b (and the unreachable branch of `generateUnder`); P4 P4b; P5 P5b; P6 P6b.

A plan "passes" when `checkUnder` returns code; `direct` "passes" in P5b and P6b when its plan
passes or the selection chooses it.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(PKG, "oracle"))
import policy_oracle as O  # noqa: E402

RULES = O.Rules()
OFFERS = ["direct", "split", "fixed"]
REGISTERED_SUBSET_SHA = "936b2e30bc17eeb3b68b3a6b41a517b5ea173c574233d9f751f3ba0f2d13bad4"
BLOCK = len(O.D_LISTS) * len(O.R_KINDS)  # cells of one policy
TOTAL = len(O.POLICIES) * BLOCK


def strip(r):
    return {k: v for k, v in r.items() if k != "allowed"}


def strip_result(x):
    if "refused" in x:
        return {"refused": [strip(r) for r in x["refused"]]}
    return x


def dedup(xs):
    out = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out


def expected_v0(pol):
    reqs = O.plan_requirements(pol, O.OFFER["direct"])[1:]
    return {"evidence": pol["evidence"],
            "further": [{"requirement": strip(r), "level": r["level"]} for r in reqs]}


def plan_code(p):
    if p is not None and "ok" in p:
        return {"ok": p["ok"]["code"]}
    return p


def passes(p):
    return p is not None and "ok" in p


def check_cell(o, l):
    """The failed checks of one cell, with the first field that differs for P0, and whether
    the strict view was not compared."""
    fails = {}

    def fail(tag, why):
        fails.setdefault(tag, why)

    pol = o["policy"]
    if (l["index"], l["policyIndex"], l["dList"], l["rKind"], l["reversed"]) != \
            (o["index"], o["policyIndex"], o["dList"], o["rKind"], o["reversed"]):
        fail("ALIGN", "cell coordinates differ")
        return fails, False
    # P0
    if l["selection"] != o["selection"]:
        fail("P0", "selection")
    chosen = o["selection"].get("offer") if o["selection"]["decision"] == "chosen" else None
    if chosen is not None:
        if l["selectedOffer"] != chosen:
            fail("P0", "selectedOffer")
        if l["selPolicy"] != pol:
            fail("P0", "PolicySelected.policy")
        if l["recordAdopted"] != {"offer": chosen, "names": o["generate"]["selectionAdopted"]}:
            fail("P0", "record adopted")
    not_compared = l["strictView"] is None
    if not not_compared and l["strictView"] != o["strictView"]:
        fail("P0", "strictView")
    for n in OFFERS:
        op = o["plans"][n]
        want = {"ok": op["ok"], "policy": pol} if "ok" in op else strip_result(op)
        if l["plans"][n] != want:
            fail("P0", "plan " + n)
    og = o["generate"]
    want = {"ok": og["ok"]} if "ok" in og else {"refused": "selection"}
    if l["generate"] != want:
        fail("P0", "generate")
    # Amendment 3, item 4
    if l["v0Request"] != expected_v0(pol):
        fail("V0", "PlanV0 input")
    # P1d
    for n in OFFERS:
        o14 = strip_result(o["strict"][n])
        if not (l["strict"][n] == l["planV0"][n] == o14):
            fail("P1", "P1d (i) " + n)
    if not pol["ownAllowed"] and not pol["further"]:
        for n in OFFERS:
            if not (plan_code(l["plans"][n]) == l["planV0"][n] == strip_result(o["strict"][n])):
                fail("P1", "P1d (ii) " + n)
    # P2b, P4b
    lists = [pol["ownAllowed"]] + ([pol["further"]] if pol["further"] is not None else [])
    gen = l["generate"].get("ok")
    sel = l["selectedOffer"]
    if gen is not None:
        if sel is None or sel not in O.OFFER:
            fail("P2", "no chosen offer beside generated code")
        else:
            reqs = O.plan_requirements(pol, O.OFFER[sel])
            ad = gen["adopted"]
            if len(ad) != len(lists):
                fail("P2", "number of requirements")
            for i, (_, names) in enumerate(ad[:len(lists)]):
                if not all(a in lists[i] for a in names):
                    fail("P2", "adopted outside the policy's list")
                if names != RULES.adopted(reqs[i], o["claims"]):
                    fail("P2", "adopted differs from O9")
            ra = l["recordAdopted"]
            union = [a for xs in lists for a in xs]
            o9 = dedup([a for i in range(len(reqs)) for a in RULES.adopted(reqs[i], o["claims"])])
            if ra is None or not all(a in union for a in ra["names"]) or ra["names"] != o9:
                fail("P2", "selection record's adopted names")
        if gen["policy"] != pol:
            fail("P4", "Generated.policy")
        flat = dedup([a for _, ns in gen["adopted"] for a in ns])
        if l["recordAdopted"] is None or l["recordAdopted"]["names"] != flat:
            fail("P4", "record adopted differs from adoptedNames of Generated")
    # P3b
    if "unreachable" in l["generate"]:
        fail("P3", "generateUnder reached the unreachable branch")
    if sel is not None:
        if not passes(l["plans"].get(sel)):
            fail("P3", "chosen offer's plan refused")
        if "ok" not in l["generate"]:
            fail("P3", "chosen offer, no generated code")
    # P5b, P6b
    ds = [O.D_KINDS[i] for i in o["dList"] if i != O.ABSENT]
    direct_passes = passes(l["plans"]["direct"]) or sel == "direct"
    if all(subj == "split" or rng == "half" for (_, _, subj, rng) in ds) and direct_passes:
        fail("P5", "direct passes on split or half records only")
    refuted_direct = any(st == "refuted" and subj == "direct" for (st, _, subj, _) in ds)
    no_direct = not any(subj == "direct" for (_, _, subj, _) in ds)
    if (refuted_direct or no_direct) and direct_passes:
        fail("P6", "direct passes with a refuted record or none about its text")
    if pol["further"] is not None and o["rKind"] in (0, 4):
        if any(passes(l["plans"][n]) for n in OFFERS) or sel is not None:
            fail("P6", "a plan passes with R refuted or absent")
    return fails, not_compared


class Tally:
    def __init__(self, name):
        self.name = name
        self.cells = 0
        self.not_compared = 0
        self.count = {}
        self.first = {}
        self.p0_cells = []
        self.unreachable = []

    def add(self, index, fails, not_compared):
        self.cells += 1
        self.not_compared += int(not_compared)
        for tag, why in fails.items():
            self.count[tag] = self.count.get(tag, 0) + 1
            self.first.setdefault(tag, {"index": index, "why": why})
        if "P0" in fails:
            self.p0_cells.append(index)
        if fails.get("P3", "").startswith("generateUnder reached"):
            self.unreachable.append(index)

    def summary(self):
        return {"path": self.name, "cells": self.cells,
                "strictViewNotCompared": self.not_compared,
                "failingCells": self.count, "firstFailure": self.first,
                "p0DifferingCells": self.p0_cells, "unreachableCells": self.unreachable}


class Worker:
    """One `serve` process; it writes the chunks it is given, in order, to files."""

    def __init__(self, exe, chunks, scratch, tag):
        self.proc = subprocess.Popen([exe, "serve"], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, text=True, bufsize=1)
        self.chunks = chunks
        self.ready = {c: threading.Event() for c in chunks}
        self.files = {c: os.path.join(scratch, "%s-%d-%d.jsonl" % (tag, c[0], c[1]))
                      for c in chunks}
        self.ahead = threading.Semaphore(3)
        self.stop = False
        self.failed = False
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def run(self):
        for c in self.chunks:
            self.ahead.acquire()
            if self.stop:
                return
            self.proc.stdin.write("%d %d %s\n" % (c[0], c[1], self.files[c]))
            self.proc.stdin.flush()
            line = self.proc.stdout.readline()
            if line.strip() != "done":
                self.failed = True
                for e in self.ready.values():
                    e.set()
                return
            self.ready[c].set()

    def take(self, c):
        self.ready[c].wait()
        if self.failed and not os.path.exists(self.files[c]):
            raise RuntimeError("harness process failed: " + self.proc.args[0])
        with open(self.files[c]) as f:
            lines = [json.loads(x) for x in f]
        os.remove(self.files[c])
        self.ahead.release()
        return lines

    def close(self):
        self.stop = True
        self.ahead.release()
        try:
            self.proc.stdin.close()
        except OSError:
            pass
        self.proc.kill()
        self.proc.wait()
        for c, p in self.files.items():
            if os.path.exists(p):
                os.remove(p)


def chunks_for(workers):
    """Disjoint ranges: within each policy's block of cells, `workers` consecutive parts; part
    `w` always goes to worker `w`, so a worker sees the same claim lists for every policy and
    reuses its strict results."""
    out = []
    for pi in range(len(O.POLICIES)):
        for w in range(workers):
            a = pi * BLOCK + (BLOCK * w) // workers
            b = pi * BLOCK + (BLOCK * (w + 1)) // workers
            out.append((w, (a, b)))
    return out


def run_grid(args):
    stop_on = set(args.stop_on.split(",")) if args.stop_on else set()
    plan = chunks_for(args.workers)
    exes = [args.exe] + ([args.exe2] if args.exe2 else [])
    pools = []
    for e_i, exe in enumerate(exes):
        ws = [Worker(exe, [c for w2, c in plan if w2 == w], args.scratch, "e%dw%d" % (e_i, w))
              for w in range(args.workers)]
        pools.append(ws)
    oracle = subprocess.Popen([sys.executable, "-I", os.path.join(PKG, "oracle", "policy_oracle.py"),
                               "grid"], stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
    tallies = [Tally(e) for e in exes]
    disagree = []
    stopped = None
    try:
        for w, c in plan:
            lines = [pool[w].take(c) for pool in pools]
            for j in range(c[1] - c[0]):
                o = json.loads(oracle.stdout.readline())
                cell = [ls[j] for ls in lines]
                for t, l in zip(tallies, cell):
                    fails, nc = check_cell(o, l)
                    t.add(o["index"], fails, nc)
                    if stopped is None and t is tallies[0] and stop_on & set(fails):
                        stopped = {"index": o["index"],
                                   "failed": {k: v for k, v in fails.items()}}
                if len(cell) == 2 and cell[0] != cell[1]:
                    disagree.append(o["index"])
                if stopped is not None:
                    break
            if stopped is not None:
                break
            sys.stderr.write("\rcompared %d of %d" % (c[1], TOTAL))
            sys.stderr.flush()
    finally:
        for pool in pools:
            for wk in pool:
                wk.close()
        oracle.kill()
        oracle.wait()
    sys.stderr.write("\n")
    result = {"mode": "grid", "paths": [t.summary() for t in tallies],
              "complete": stopped is None and tallies[0].cells == TOTAL,
              "stoppedAt": stopped}
    if args.exe2:
        result["pathsDisagreeOn"] = disagree
    with open(args.out, "w") as f:
        json.dump(result, f, indent=1)
    print(json.dumps({k: v for k, v in result.items() if k != "paths"}))
    for t in tallies:
        s = t.summary()
        print("%s: cells %d, failing %s, strictView not compared %d, unreachable %d"
              % (os.path.basename(t.name), s["cells"], s["failingCells"],
                 s["strictViewNotCompared"], len(s["unreachableCells"])))
    return 0


def subset_lines(lines):
    return "".join("%d,%d,%d,%d,%d\n" % (l["index"], l["policyIndex"], l["dList"][0],
                                          l["dList"][1], l["rKind"]) for l in lines)


def run_subset(args):
    lean = subprocess.run([args.exe, "subset"], capture_output=True, text=True, check=True)
    orc = subprocess.run([sys.executable, "-I", os.path.join(PKG, "oracle", "policy_oracle.py"),
                          "subset"], capture_output=True, text=True, check=True)
    oh = orc.stdout.rstrip("\n").split("\n")
    lhead, lcells = lean.stdout.rstrip("\n").split("\n")[:3], lean.stdout.rstrip("\n").split("\n")[3:]
    ohead, ocells = oh[:4], oh[4:]
    lcells = [json.loads(x) for x in lcells]
    ocells = [json.loads(x) for x in ocells]
    lsha = hashlib.sha256(subset_lines(lcells).encode()).hexdigest()
    t = Tally(args.exe)
    for o, l in zip(ocells, lcells):
        fails, nc = check_cell(o, l)
        t.add(o["index"], fails, nc)
    result = {"mode": "subset", "leanHeader": lhead, "oracleHeader": ohead,
              "headersMatch": lhead == ohead[:3],
              "leanSubsetSha256": lsha,
              "shaMatchesOracle": ohead[3].endswith(lsha),
              "shaMatchesRegistered": lsha == REGISTERED_SUBSET_SHA,
              "cellsLean": len(lcells), "cellsOracle": len(ocells),
              "path": t.summary()}
    with open(args.out, "w") as f:
        json.dump(result, f, indent=1)
    s = t.summary()
    print("%s subset: headers match %s; header %s; sha %s (oracle %s, registered %s); cells %d/%d; failing %s; "
          "strictView not compared %d" % (os.path.basename(args.exe), result["headersMatch"],
                                          lhead, lsha,
                                          result["shaMatchesOracle"],
                                          result["shaMatchesRegistered"], len(lcells),
                                          len(ocells), s["failingCells"],
                                          s["strictViewNotCompared"]))
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["grid", "subset"])
    ap.add_argument("--exe", required=True)
    ap.add_argument("--exe2")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--scratch", default="/tmp")
    ap.add_argument("--out", required=True)
    ap.add_argument("--stop-on", default="")
    args = ap.parse_args()
    return run_grid(args) if args.mode == "grid" else run_subset(args)


if __name__ == "__main__":
    sys.exit(main())

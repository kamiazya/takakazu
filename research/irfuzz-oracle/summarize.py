#!/usr/bin/env python3
"""Tabulate the mutant runs of the oracle (results/) against the pre-registered predictions.

Usage: python3 -I research/irfuzz-oracle/summarize.py > research/irfuzz-oracle/results/summary.md

A mutant is killed by the oracle if, at a seed, it gives at least one mismatch, execution
failure or compile failure on an accepted program; "by a wrong value" if at least one mismatch.
The minimum counts of the oracle fail on the unmutated tree too, so they are not a kill.
"""
import glob
import os

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")

# The prediction table of the revised pre-registration (issue #706, revision comment), item 6.
PREDICTION = {
    "r02": "killed by a wrong value", "r03": "killed by a wrong value", "r08": "killed by a wrong value",
    "r05": "killed (execution failure expected)", "r07": "killed (execution failure expected)",
    "r10": "killed only if a drawn loop body changes a value (not a prediction either way)",
    "r04": "still killed (as in #697)", "r06": "still killed (as in #697)", "r09": "still killed (as in #697)",
    "c02": "still killed (as in #697)", "c03": "still killed (as in #697)", "c05": "still killed (as in #697)",
    "l01": "killed by the proofs before the fuzz", "l02": "killed by the proofs before the fuzz",
    "c06": "killed by the proofs before the fuzz",
    "r01": "survives (f32, out of scope)",
    "c07": "survives (generator gap)",
    "r11": "survives (equivalent control)",
    "c04": "unchanged (probably equivalent)",
    "c01": "unchanged (lint matter)",
}


def fields(path):
    return dict(kv.split("=", 1) for kv in open(path).read().split())


def main():
    builds = {}
    for line in open(os.path.join(RES, "build.tsv")).read().splitlines()[1:]:
        cols = line.split("\t")
        builds[cols[0]] = cols[1:]
    print("| id | build (guards on) | without guards | seed | existing steps | passed | mismatch | "
          "exec-failure | compile-failure | evaluator-refusal | missing | oracle verdict | prediction |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for mid, (applied, build, noguard) in builds.items():
        short = mid.split("-")[0]
        runs = sorted(glob.glob(os.path.join(RES, f"{mid}*.s[0-9]")))
        if not runs:
            print(f"| {mid} | {build} | {noguard} | - | not reached | | | | | | | "
                  f"{'not run' if build in ('ok',) or noguard.startswith('ok') else 'not reached (build)'} | "
                  f"{PREDICTION.get(short, '-')} |")
            continue
        for r in runs:
            f = fields(r)
            seed = f.get("seed")
            existing = f["fuzz"] + ("" if f["step"] == "none" else f" ({f['step']})")
            if f.get("oracle") == "not-run":
                verdict = "not run (generator failed)"
                nums = [""] * 6
            else:
                bad = int(f["mismatch"]) + int(f["exec-failure"]) + int(f["compile-failure"])
                verdict = ("killed by a wrong value" if int(f["mismatch"]) else "killed") if bad else "survived"
                other = int(f["evaluator-refusal"]) + int(f["missing"])
                if other:
                    verdict += f" (the run fails on {other} evaluator refusals or missing outcomes)"
                nums = [f[k] for k in ("passed", "mismatch", "exec-failure", "compile-failure",
                                       "evaluator-refusal", "missing")]
            print(f"| {mid} | {build} | {noguard} | {seed} | {existing} | " + " | ".join(nums) +
                  f" | {verdict} | {PREDICTION.get(short, '-')} |")


if __name__ == "__main__":
    main()

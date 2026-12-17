#!/usr/bin/env python3
"""Tabulate the phase-2 mutant runs (results-phase2/) against the E5 predictions.

Usage: python3 -I research/irfuzz-oracle/summarize-phase2.py > research/irfuzz-oracle/results-phase2/summary.md

E5 is about the orc_* population alone. A mutant is killed by the oracle if, at a seed, at least
one orc_* program has a mismatch, an execution failure or a compile failure; "by a wrong value"
if at least one mismatch. An orc_* program refused by the checks is a checker-refusal outcome
under the mutant: the run fails, but it is not a kill. The phase-1 population's oracle outcomes
and the existing steps are listed too.
"""
import glob
import os

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results-phase2")

# E5 of the revised phase-2 pre-registration (issue #706).
PREDICTION = {
    "r02": "killed by a wrong value", "r03": "killed by a wrong value", "r07": "killed by a wrong value",
    "r08": "killed by a wrong value", "r10": "killed by a wrong value",
    "r05": "killed by a wrong value or an execution failure",
    "r01": "survives the oracle (f32)", "r11": "survives the oracle (equivalent)",
    "c04": "survives the oracle (probably equivalent)",
    "c03": "a refused orc_* is a checker-refusal outcome, not a kill",
}


def fields(path):
    return dict(kv.split("=", 1) for kv in open(path).read().split())


def verdict(f, prefix):
    g = lambda k: int(f.get(prefix + k, 0))
    bad = g("mismatch") + g("exec-failure") + g("compile-failure")
    v = ("killed by a wrong value" if g("mismatch") else "killed") if bad else "survived"
    notes = []
    if prefix and g("checker-refusal"):
        notes.append(f"{g('checker-refusal')} checker refusals under the mutant")
    if g("evaluator-refusal") or g("missing"):
        notes.append(f"{g('evaluator-refusal')} evaluator refusals, {g('missing')} missing")
    return v + (f" ({'; '.join(notes)})" if notes else "")


def main():
    builds = {}
    for line in open(os.path.join(RES, "build.tsv")).read().splitlines()[1:]:
        cols = line.split("\t")
        builds[cols[0]] = cols[1:]
    keys = ("passed", "mismatch", "exec-failure", "compile-failure", "evaluator-refusal",
            "checker-refusal", "missing")
    print("| id | build (guards on) | without guards | seed | existing steps | orc lint | "
          "orc_* " + " / ".join(keys) + " | orc_* verdict | phase-1 population verdict | E5 prediction |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for mid, (applied, build, noguard) in builds.items():
        short = mid.split("-")[0]
        runs = sorted(glob.glob(os.path.join(RES, f"{mid}*.s[0-9]")))
        if not runs:
            print(f"| {mid} | {build} | {noguard} | - | not run | | | | | {PREDICTION.get(short, '-')} |")
            continue
        for r in runs:
            f = fields(r)
            existing = f["fuzz"] + ("" if f["step"] == "none" else f" ({f['step']})")
            if f.get("oracle") == "not-run":
                print(f"| {os.path.basename(r)[:-3]} | {build} | {noguard} | {f['seed']} | {existing} | - | - | "
                      f"not run (generator failed) | not run | {PREDICTION.get(short, '-')} |")
                continue
            nums = " / ".join(f.get("orc_" + k, "?") for k in keys)
            print(f"| {os.path.basename(r)[:-3]} | {build} | {noguard} | {f['seed']} | {existing} | "
                  f"{f.get('orclint', '?')} | {nums} | {verdict(f, 'orc_')} | {verdict(f, '')} | "
                  f"{PREDICTION.get(short, '-')} |")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Minimal reproductions of every violation class found by monotonicity.py, and of the
robustness findings, run against one collector variant.

Usage: python3 -I repro.py --collector FILE --assess BIN --label NAME
Prints one line per case: the criterion's effective support and assess state under E and E'.
"""

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import monotonicity as m  # noqa: E402


def env(sha, outcome="success"):
    return {"experiment": "alpha", "outcome": outcome, "sha": sha}


def clean(t):
    return (t, [], False)


def cases(sha):
    """(id, finding, E model, E' files edit, unit, destination, criterion)."""
    def manifest(claims):
        return {"out/manifest.json": json.dumps({"claims": claims})}
    shared_proven = {"claim": "c0", "target": "shared", "status": "proven", "scope": "s",
                     "evidence": "by Alpha.t"}
    return [
        ("F1", "#686 axioms.txt deleted",
         {"envelope": env(sha), "reports": [clean("Alpha.t"), ("Alpha.u", ["sorryAx"], False),
                                            clean("Alpha.v")], "claims": [shared_proven]},
         {"axioms.txt": None}, "alpha/package", "evidentc-core", "common.semantic-assurance"),
        ("F2", "#710 out/manifest.json deleted",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [{"claim": "c0", "target": "shared", "status": "tested", "scope": "s"}]},
         {"out/manifest.json": None}, "alpha/package", "evidentc-core",
         "common.semantic-assurance"),
        ("F3a", "drop a weaker shared claim",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [shared_proven, {"claim": "c1", "target": "shared", "status": "unknown",
                                     "scope": "s"}]},
         manifest([shared_proven]), "alpha/package", "evidentc-core",
         "common.semantic-assurance"),
        ("F3b", "drop an unscoped claim",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [shared_proven, {"claim": "c1", "target": "rust", "status": "tested"}]},
         manifest([shared_proven]), "alpha/package", "model-kernel", "model.claim-scope"),
        ("F3c", "drop the target of a weaker shared claim",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [{"claim": "c0", "target": "shared", "status": "unknown", "scope": "s"}]},
         manifest([{"claim": "c0", "status": "unknown", "scope": "s"}]), "alpha/package",
         "evidentc-core", "common.semantic-assurance"),
        ("F3d", "drop a weaker rust claim (gate)",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [{"claim": "c0", "target": "rust", "status": "tested", "scope": "s"},
                     {"claim": "c1", "target": "rust", "status": "assumed", "scope": "s"}]},
         manifest([{"claim": "c0", "target": "rust", "status": "tested", "scope": "s"}]),
         "alpha/package", "model-kernel", "gate"),
        ("F4", "drop the evidence text of a proven claim that names an axiom",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS],
          "claims": [{"claim": "c0", "target": "shared", "status": "proven", "scope": "s",
                      "evidence": "trusts the Lean.ofReduceBool axiom"}]},
         manifest([{"claim": "c0", "target": "shared", "status": "proven", "scope": "s"}]),
         "alpha/package", "evidentc-core", "common.semantic-assurance"),
        ("F5", "drop one line of a wrapped axiom report",
         {"envelope": env(sha), "reports": [("Alpha.t", ["propext", "sorryAx", "Quot.sound"],
                                             True), clean("Alpha.u"), clean("Alpha.v")],
          "claims": []},
         {"axioms.txt": m.axioms_text([["'Alpha.t' depends on axioms: [propext,",
                                        " Quot.sound]"]] +
                                      [m.report_block(*clean(t)) for t in ("Alpha.u", "Alpha.v")])},
         "alpha/core", "shared-math", "common.semantic-assurance"),
        ("F6", "swap two axiom reports",
         {"envelope": env(sha), "reports": [clean("Alpha.t"), ("Alpha.u", ["sorryAx"], False),
                                            clean("Alpha.v")], "claims": []},
         {"axioms.txt": m.axioms_text([m.report_block(*r) for r in
                                       [clean("Alpha.t"), clean("Alpha.v"),
                                        ("Alpha.u", ["sorryAx"], False)]])},
         "alpha/core", "shared-math", "common.semantic-assurance"),
        ("R1", "envelope.json is a JSON list (robustness)",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS], "claims": []},
         {"envelope.json": "[]"}, "alpha/package", "model-kernel", "common.reproducible"),
        ("R2", "a claim that is not an object (robustness)",
         {"envelope": env(sha), "reports": [clean(t) for t in m.THEOREMS], "claims": []},
         {"out/manifest.json": '{"claims": [1]}'}, "alpha/package", "model-kernel",
         "model.claim-scope"),
    ]


def summary(runner, collector, units, where, files, unit, dest, criterion):
    m.write_evidence(where, files)
    out, _ = m.evaluate(runner, collector, units, where)
    v = out[(unit, dest)]
    if "failure" in v:
        return v["failure"][:60]
    if criterion == "gate":
        return v["gate"]
    return f"{v['eff'].get(criterion, 'absent')}/{v['state'].get(criterion)}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--collector", required=True)
    ap.add_argument("--assess", required=True)
    ap.add_argument("--label", required=True)
    args = ap.parse_args()
    mod = m.load_collector(args.collector)
    runner = m.Runner(mod, args.assess)
    with tempfile.TemporaryDirectory() as tmp:
        repo = m.build(tmp)
        sha = m.head(repo)
        collector = mod.Collector(str(repo), evidence_dir=None, assess=args.assess)
        units = {u["unit"]: u for u in collector.units}
        where = Path(tmp) / "evidence"
        for cid, name, model, edit, unit, dest, crit in cases(sha):
            files = m.files_of(model)
            before = summary(runner, collector, units, where, files, unit, dest, crit)
            after_files = {k: v for k, v in {**files, **edit}.items() if v is not None}
            after = summary(runner, collector, units, where, after_files, unit, dest, crit)
            print(f"{args.label}\t{cid}\t{unit} -> {dest}\t{crit}\tE: {before}\tE': {after}"
                  f"\t({name})")
        # R3: a tracked tested-claims.txt deleted from the working tree.
        (repo / "experiments/alpha/tested-claims.txt").unlink()
        try:
            mod.Collector(str(repo), evidence_dir=None, assess=args.assess)
            r3 = "no exception"
        except mod.Failure as e:
            r3 = f"Failure: {e}"[:60]
        except Exception as e:  # noqa: BLE001
            r3 = f"crash: {type(e).__name__}"
        subprocess.run(["git", "-C", str(repo), "checkout", "--", "."], check=True)
        print(f"{args.label}\tR3\trepository\tcollection\tE: ok\tE': {r3}"
              "\t(tested-claims.txt deleted from the working tree, robustness)")


if __name__ == "__main__":
    main()

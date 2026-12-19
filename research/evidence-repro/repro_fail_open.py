#!/usr/bin/env python3
"""Minimal repro: a missing or malformed axioms.txt scores higher than one naming sorryAx.

Runs the unchanged scripts/placement-collect.py (class Evidence) on synthetic evidence for
the package unit two-sum/package: envelope outcome success, one shared proven claim, and four
variants of axioms.txt. Prints common.semantic-assurance and the problems for each.

Usage: python3 -I research/evidence-repro/repro_fail_open.py   (from any directory)
"""
import importlib.util
import json
import re
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
spec = importlib.util.spec_from_file_location("placement_collect",
                                              ROOT / "scripts" / "placement-collect.py")
pc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pc)

repo = pc.Repo(ROOT)
unit = pc.find_unit(pc.load_units(repo), "two-sum/package")
printed = re.findall(r"(?m)^#print axioms (\S+)",
                     (ROOT / "experiments/two-sum/Axioms.lean").read_text())
good = "".join(f"'{t}' depends on axioms: [propext]\n" for t in printed)
cases = {
    "good": good,
    "sorryAx": good.replace("[propext]", "[propext, sorryAx]", 1),
    "missing": None,
    "malformed": "nothing\n",
}
for label, axioms in cases.items():
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp) / "placement-evidence-two-sum"
        (d / "out").mkdir(parents=True)
        (d / "envelope.json").write_text(json.dumps(
            {"experiment": "two-sum", "outcome": "success", "sha": repo.revision}))
        (d / "out" / "manifest.json").write_text(json.dumps({"claims": [
            {"claim": "c1", "status": "proven", "target": "shared", "scope": "s",
             "evidence": "e"}]}))
        if axioms is not None:
            (d / "axioms.txt").write_text(axioms)
        before = len(repo.problems)
        ev = pc.Evidence(repo, tmp, unit)
        ev.assurance_and_model(["common.semantic-assurance"])
        problems = repo.problems[before:]
        del repo.problems[before:]
    sa = [(e["status"], e["validation"]) for e in ev.items
          if e["claim"] == "common.semantic-assurance"]
    print(f"{label:9} semantic-assurance={sa[0][0] + '/' + sa[0][1] if sa else 'absent'} "
          f"problems={problems}")

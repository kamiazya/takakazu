#!/usr/bin/env python3
"""The baseline of H4: collect and decide past changes and the existing experiments.

Usage: baseline.py [--accept PATH] REV

Runs collect.py and the `accept` executable (default: .lake/build/bin/accept beside this
script) over:

1. every merged pull request of scripts/classify-change-replay-labels.json, from its base to
   its head, with the classifier, the lint and the policy read from REV (`--tooling REV`): the
   bases of these changes have no policy and no classifier, so this is a replay, and A-revision
   says so;
2. every directory of experiments/ at REV as if newly added (`--as-new`).

Prints, as Markdown, the counts of each outcome per requirement for each set, the classes,
and one line per change or experiment with its not-met requirements. The prose of
docs/experiment-acceptance-baseline.md is written around this output; the output itself is not
edited. Run with `python3 -I`. Standard library only.
"""

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REQS = ["A-class", "A-revision", "A-checks", "A-run", "A-axioms", "A-binding", "A-observed",
        "A-reproducible", "A-oracle", "A-generated", "A-closure", "A-license", "A-existing",
        "A-resources", "A-record", "A-environment"]
OUTCOMES = ["met", "unmet", "unknown", "not-applicable"]


def decide(accept, args):
    done = subprocess.run([sys.executable, "-I", str(HERE / "collect.py"), "--repo", str(ROOT), *args],
                          capture_output=True, check=False)
    if done.returncode != 0:
        return None
    decided = subprocess.run([str(accept), "-"], input=done.stdout, capture_output=True, check=False)
    return json.loads(decided.stdout)


def table(title, decisions):
    print(f"\n### {title}\n")
    print(f"{len(decisions)} decided; eligible: {sum(d['eligible'] for d in decisions.values())}; "
          f"classes: {dict(sorted(Counter(d['class'] for d in decisions.values()).items()))}\n")
    print("| Requirement | " + " | ".join(OUTCOMES) + " |")
    print("|---|" + "---|" * len(OUTCOMES))
    for r in REQS:
        c = Counter(next(x["outcome"] for x in d["requirements"] if x["requirement"] == r)
                    for d in decisions.values())
        print(f"| {r} | " + " | ".join(str(c[o]) for o in OUTCOMES) + " |")


def unmet_reasons(title, decisions):
    print(f"\n#### {title}: every unmet requirement, with its reason\n")
    for key, d in decisions.items():
        rows = [(x["requirement"], x.get("reason", "")) for x in d["requirements"]
                if x["outcome"] == "unmet" and x["requirement"] != "A-class"]
        cls = d["class"] + (f" ({d['context']['classifier']['reason']['rule']})" if d["class"] != "N" else "")
        line = "; ".join(f"{r}: {w[:160]}" for r, w in rows) or "none besides the class"
        print(f"- {key}, {cls}: {line}")


def main(argv):
    accept = HERE / ".lake" / "build" / "bin" / "accept"
    if argv[:1] == ["--accept"]:
        accept, argv = Path(argv[1]), argv[2:]
    if len(argv) != 1:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    rev = argv[0]
    labels = json.loads((ROOT / "scripts" / "classify-change-replay-labels.json").read_text())
    merged, missing = {}, []
    for change in labels["changes"]:
        if change["state"] != "merged":
            continue
        d = decide(accept, ["--tooling", rev, change["base"], change["head"]])
        if d is None or d.get("structural"):
            missing.append(change["number"])
            continue
        merged[f"#{change['number']}"] = d
    names = subprocess.run(["git", "-C", str(ROOT), "ls-tree", "-d", "--name-only", f"{rev}:experiments"],
                           capture_output=True, check=True).stdout.decode().split()
    as_new = {}
    for name in names:
        d = decide(accept, ["--as-new", name, rev])
        if d is None or d.get("structural"):
            missing.append(name)
            continue
        as_new[name] = d
    table("Merged pull requests, replayed", merged)
    table("Existing experiments, each as if newly added", as_new)
    n_only = {k: d for k, d in as_new.items() if d["class"] == "N"}
    table("Existing experiments of class N as if newly added", n_only)
    unmet_reasons("Merged pull requests of class N", {k: d for k, d in merged.items() if d["class"] == "N"})
    unmet_reasons("Existing experiments", as_new)
    print(f"\nNot decided (collector error or structural problem): {missing or 'none'}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

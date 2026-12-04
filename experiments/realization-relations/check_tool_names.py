#!/usr/bin/env python3
"""Search the proven claims of a manifest for the name of a tool.

Usage: check_tool_names.py MANIFEST
       check_tool_names.py --control MANIFEST CLAIM OUT

A claim of status proven is a statement about Lean objects. What a compiler, a validator or a
GPU does with printed text is not one, so no proven claim may name such a tool in its evidence
or its scope. The words searched for, as whole words in any case: rustc, naga, cargo, wgpu,
GPU, driver, compiler. This is a search for words, not a review of meaning.

Prints `names a tool: ID` for every proven claim that has one of the words, and then
`proven claims: N, naming a tool: M`. Exit code 0 when M is 0 and N is not, 1 otherwise.

`--control` writes to OUT a copy of MANIFEST in which the scope of the proven claim CLAIM ends
with ", as rustc compiles it", for the negative control of check.sh; exit code 2 when CLAIM is
not a proven claim of MANIFEST.
"""

import json
import re
import sys

WORDS = re.compile(r"\b(rustc|naga|cargo|wgpu|GPU|driver|compiler)\b", re.I)


def load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def main(argv):
    if len(argv) == 5 and argv[1] == "--control":
        manifest = load(argv[2])
        target = [c for c in manifest["claims"] if c["claim"] == argv[3] and c["status"] == "proven"]
        if len(target) != 1:
            print(f"no proven claim {argv[3]}", file=sys.stderr)
            return 2
        target[0]["scope"] += ", as rustc compiles it"
        with open(argv[4], "w", encoding="utf-8") as f:
            json.dump(manifest, f)
        return 0
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    proven = [c for c in load(argv[1])["claims"] if c["status"] == "proven"]
    hits = [c["claim"] for c in proven if WORDS.search(c["evidence"]) or WORDS.search(c["scope"])]
    for h in hits:
        print(f"names a tool: {h}")
    print(f"proven claims: {len(proven)}, naming a tool: {len(hits)}")
    return 1 if hits or not proven else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

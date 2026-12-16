#!/usr/bin/env python3
"""Compares select.py's import parser with Lean's own header parser (`lean --deps-json`) on every
tracked .lean file of a commit. Lean only parses the header: nothing is elaborated or built.

Usage: python3 -P research/selector-shadow/check_imports.py [REV]   (default HEAD)
Prints the number of files compared, and every file whose import lists differ; exit 1 if any.
`--mutant` runs the same comparison with a parser that keeps only the first import, which must
report differences (the comparison's own negative control).
"""
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("selector", HERE / "select.py")
selector = importlib.util.module_from_spec(spec)
spec.loader.exec_module(selector)


def lean_deps(path):
    p = subprocess.run(["lean", "--deps-json", path], capture_output=True, text=True, timeout=60,
                       env=dict(os.environ, MALLOC_ARENA_MAX="2"))
    data = json.loads(p.stdout)
    mods = []
    for entry in data["imports"]:
        if entry["errors"]:
            return None
        mods += [i["module"] for i in entry["result"]["imports"]]
    return sorted(set(mods) - {"Init"})


def main(argv):
    mutant = "--mutant" in argv
    args = [a for a in argv[1:] if a != "--mutant"]
    rev = args[0] if args else "HEAD"
    repo = str(HERE.parents[1])
    with tempfile.TemporaryDirectory() as tmp:
        files = selector.materialize(repo, rev, tmp)
        lean_files = sorted(f for f in files if f.endswith(".lean"))
        diffs, errors = [], []
        for f in lean_files:
            src = (Path(tmp) / f).read_text(encoding="utf-8", errors="replace")
            ours = selector.lean_imports(src)
            if mutant:
                ours = ours[:1]  # a parser that stops after the first import
            ours = sorted(set(ours) - {"Init"})
            theirs = lean_deps(str(Path(tmp) / f))
            if theirs is None:
                errors.append(f)
                continue
            if ours != theirs:
                diffs.append((f, ours, theirs))
    print(f"{rev}: {len(lean_files)} .lean files, {len(lean_files) - len(errors)} parsed by Lean, "
          f"{len(diffs)} differ, {len(errors)} with header errors")
    for f, a, b in diffs[:20]:
        print(f"  {f}: ours-only {sorted(set(a) - set(b))} lean-only {sorted(set(b) - set(a))}")
    for f in errors[:10]:
        print(f"  header error: {f}")
    return 1 if diffs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

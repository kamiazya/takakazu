#!/usr/bin/env python3
"""Negative controls of the follow-up checks: mutate the scheme and check that Lean rejects it.

Usage: mutants.py OUT_DIR

Each mutant is one Lean file in OUT_DIR: the modules FilePlacement, ShapeA, ShapeB and
Independent concatenated (their imports of each other dropped), with the mutant's replacements
applied to FilePlacement (each must apply exactly once). An error is labelled with the nearest
preceding `-- case: <id>` marker or `theorem <name>` line; every module starts with a marker of
its own name. A mutant passes the control when Lean rejects its file with an error in each of the
cases it names (errors elsewhere are reported, not failed). The same file without replacements
must compile with no error, so that an error of a mutant is the mutation's and not the harness's.

Run from this directory after `lake build`. Exits with code 1 on the first mutant that Lean
accepts or rejects without one of its named cases.
"""

import re
import subprocess
import sys
from pathlib import Path

MODULES = ["FilePlacement", "ShapeA", "ShapeB", "Independent"]
LOCAL_IMPORT = re.compile(r"^import (FilePlacement|ShapeA|ShapeB)\s*$")

# name: ([(old, new)] applied to FilePlacement.lean, cases that must fail)
MUTANTS = {
    # The manifest check no longer reports an item printed where it is not derived.
    "manifest-ignores-misplaced": (
        [("  m.flatMap fun e => (e.2.filter fun n => n ∈ names ∧ n ∉ derivedNames r e.1).map"
          " (.misplaced e.1)",
          "  ([] : List ManifestError)")],
        ["misplaced_mem", "Q1-c", "Q2-c"],
    ),
    # Resolution drops `enforcedBy`: the Export is changed by placement.
    "export-drops-enforcedBy": (
        [("export_ := exportOf r p }", "export_ := { exportOf r p with enforcedBy := [] } }")],
        ["resolveOne_export", "Q7-a"],
    ),
    # Every unit rule is a catch-all.
    "nested-check-off": (
        [("if !u.catchAll && r.source.name.getPrefix != u.pfx then",
          "if false && r.source.name.getPrefix != u.pfx then")],
        ["Q3-b"],
    ),
    # `under` is computed as `beside`.
    "under-is-beside": (
        [('  | .under f => stripExt base ++ "/" ++ f', "  | .under f => dirOf base ++ f")],
        ["Q4-a"],
    ),
    # The extension of a path bound to a target is not compared with the template's.
    "extension-check-off": (
        [("    | some t => if extOf path != extOf t.template then", "    | some t => if false then")],
        ["Q6-a"],
    ),
    # `derive` drops the files that overrides send items to.
    "override-files-dropped": (
        [("        files := files.push { path := o, exports := (here.filter (·.path == o)).map"
          " (·.export_) }",
          "        files := files")],
        ["Q7-a"],
    ),
    # The targets of relational extra files are not checked.
    "extraRel-targets-unchecked": (
        [("((u.targets ++ u.extraRel.map (·.1)).filter", "((u.targets).filter")],
        ["F2-a"],
    ),
    # An override with both `rel` and `path` is not reported.
    "rel-and-path-unchecked": (
        [("(l.overrides.filter fun o => o.rel.isSome && o.path != \"\")",
          "(l.overrides.filter fun _ => false)")],
        ["F2-c"],
    ),
}

ERROR = re.compile(r"^[^\n]*?:(\d+):\d+: error", re.M)
MARKER = re.compile(r"^(?:-- case: (\S+)|(?:private )?theorem (\S+))")


def source(replacements):
    parts = []
    for module in MODULES:
        text = Path(f"{module}.lean").read_text()
        if module == "FilePlacement":
            for old, new in replacements:
                count = text.count(old)
                if count != 1:
                    sys.exit(f"replacement applies {count} times, not once: {old!r}")
                text = text.replace(old, new)
        lines = [line for line in text.splitlines() if not LOCAL_IMPORT.match(line)]
        if module != "FilePlacement":
            lines = [line for line in lines if not line.startswith("import ")]
        parts.append(f"-- case: {module}\n" + "\n".join(lines))
    # the only remaining import must come first
    body = "\n".join(parts)
    imports = [line for line in body.splitlines() if line.startswith("import ")]
    rest = [line for line in body.splitlines() if not line.startswith("import ")]
    return "\n".join(imports + rest) + "\n"


def labels(text, output):
    lines = text.splitlines()
    found = []
    for m in ERROR.finditer(output):
        n = int(m.group(1)) - 1
        label = "?"
        for i in range(min(n, len(lines) - 1), -1, -1):
            mm = MARKER.match(lines[i])
            if mm:
                label = mm.group(1) or mm.group(2)
                break
        found.append(label)
    return found


def run(out_dir, name, replacements):
    text = source(replacements)
    path = out_dir / f"{name}.lean"
    path.write_text(text)
    result = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
    output = result.stdout + result.stderr
    return result.returncode, labels(text, output)


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out_dir = Path(sys.argv[1])
    out_dir.mkdir(parents=True, exist_ok=True)
    code, found = run(out_dir, "control", [])
    if code != 0 or found:
        print(f"control: rejected, errors in {found}")
        return 1
    print("control: accepted")
    for name, (replacements, expected) in MUTANTS.items():
        code, found = run(out_dir, name, replacements)
        missing = [e for e in expected if e not in found]
        cases = sorted(set(found))
        if code == 0 or missing:
            print(f"{name}: FAIL (exit {code}; missing {missing}; errors in {cases})")
            return 1
        print(f"{name}: rejected, {len(found)} errors in {cases}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

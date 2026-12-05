#!/usr/bin/env python3
"""Compare the loop forms printed here with the ones shown in the README of wave-grid.

The wave program of this experiment (StorageLowering/Stencil.lean) is a copy of the loop
program of experiments/wave-grid, which this package cannot import (that experiment requires
mathlib). The README of wave-grid shows the code that its `generate rust` and `generate wesl`
print for the shipped parameters. This script checks that the Rust and WGSL loop forms that
this experiment prints for the 8 x 8 grid equal those blocks, line for line, after dropping
the leading comment and blank lines of the generated files (the generator's header).

Usage: same_as_wave_grid.py README RUST WESL
Exit code 0 when both are equal, 1 when one differs or a block is missing, 2 on a usage error.
"""
import sys

MARKERS = (("`generate rust` prints", "rust"), ("`generate wesl` prints", "wgsl"))


def block_after(lines, marker, lang):
    """The lines of the first fenced block of language lang after the line holding marker."""
    for i, line in enumerate(lines):
        if marker in line:
            for j in range(i + 1, len(lines)):
                if lines[j].strip() == "```" + lang:
                    end = lines.index("```", j + 1)
                    return lines[j + 1:end]
            break
    return None


def body(path):
    lines = open(path, encoding="utf-8").read().splitlines()
    while lines and (lines[0].startswith("//") or not lines[0].strip()):
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    return lines


def main(argv):
    if len(argv) != 4:
        print(__doc__.strip().splitlines()[-2], file=sys.stderr)
        return 2
    readme = open(argv[1], encoding="utf-8").read().splitlines()
    ok = True
    for (marker, lang), path in zip(MARKERS, argv[2:]):
        shown = block_after(readme, marker, lang)
        if not shown:
            print(f"no {lang} block after {marker!r} in {argv[1]}", file=sys.stderr)
            ok = False
            continue
        mine = body(path)
        if mine != shown:
            ok = False
            print(f"{path} differs from the {lang} block of {argv[1]}:", file=sys.stderr)
            for k in range(max(len(mine), len(shown))):
                a = mine[k] if k < len(mine) else "<none>"
                b = shown[k] if k < len(shown) else "<none>"
                if a != b:
                    print(f"  line {k + 1}: here {a!r}, wave-grid {b!r}", file=sys.stderr)
                    break
        else:
            print(f"{path}: equal to the {lang} block of wave-grid ({len(mine)} lines)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))

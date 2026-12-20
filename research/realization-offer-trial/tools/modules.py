#!/usr/bin/env python3
"""Copy the trial's sources for one combination (PREREGISTRATION.md, Reproduction plan).

Usage: python3 -I tools/modules.py COMBINATION TRIALDIR DESTDIR

Copies the package files (lakefile.toml and lake-manifest.json from their templates
`lakefile.toml.in` and `lake-manifest.json.in`, and lean-toolchain), the modules of
OfferTrial/ and the files of mains/ that the combination builds (the table below, fixed with
the trial code) from TRIALDIR to DESTDIR. For a combination without `Feasible`, the lines from
`-- BEGIN feasible` to `-- END feasible` are removed from the copies. Prints what it copied.
"""
import shutil
import sys
from pathlib import Path

BASE = ["Base"]
C1 = BASE + ["Twins", "Fixture", "Harness", "Cells", "S", "O"]
PLAIN = ["Path", "OSelect", "Grid"]
CORE = BASE + ["Fixture", "Harness", "Cells"]

# combination -> (modules, mains, has Feasible)
TABLE = {
    "main": (BASE + ["Twins"], ["Twins"], False),
    "C1": (C1, ["Twins"], False),
    "C2": (C1 + PLAIN, ["Grid", "Texts"], False),
    "C6a": (C1 + PLAIN + ["F"], ["Grid", "Texts"], True),
    "C3-min": (CORE + ["AllowingGrid", "I27"], ["Allowing"], False),
    "C3-fix": (CORE + ["AllowingGrid", "I28"], ["Allowing"], False),
    "C4-min": (CORE + ["ChecksGrid", "I30"], ["Checks"], False),
    "C4-fix": (CORE + ["ChecksGrid"], ["Checks"], False),
    "C5-fix": (CORE + ["Path", "Grid"], ["Grid"], False),
    "C6b-fix": (CORE + ["Path", "Grid"], ["Grid"], True),
    "C6c": (CORE + ["Path", "Grid"], ["Grid"], True),
    # The mutations and the extra-axiom controls are built on the module set of their commit.
}


def strip(text):
    out, skipping = [], False
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if s == "-- BEGIN feasible":
            skipping = True
            continue
        if s == "-- END feasible":
            skipping = False
            continue
        if not skipping:
            out.append(line)
    return "".join(out)


def main():
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    comb, src, dst = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    if comb not in TABLE:
        print(f"modules: unknown combination {comb}", file=sys.stderr)
        return 2
    modules, mains, feasible = TABLE[comb]
    (dst / "OfferTrial").mkdir(parents=True, exist_ok=True)
    (dst / "mains").mkdir(parents=True, exist_ok=True)
    # The package files are kept as templates (`.in`), so that the directory of the trial,
    # whose modules import product modules that only some combinations have, is not itself
    # a Lake package; the copies are byte for byte the templates.
    for f in ["lakefile.toml", "lake-manifest.json"]:
        shutil.copy(src / f"{f}.in", dst / f)
    shutil.copy(src / "lean-toolchain", dst / "lean-toolchain")
    for m in modules:
        text = (src / "OfferTrial" / f"{m}.lean").read_text()
        (dst / "OfferTrial" / f"{m}.lean").write_text(text if feasible else strip(text))
    for m in mains:
        text = (src / "mains" / f"{m}.lean").read_text()
        (dst / "mains" / f"{m}.lean").write_text(text if feasible else strip(text))
    lakefile = (dst / "lakefile.toml").read_text()
    # Build exactly the copied modules.
    lakefile = lakefile.replace('name = "OfferTrial"\n',
                                'name = "OfferTrial"\nglobs = ["OfferTrial.+"]\n', 1)
    # Each executable is compiled (deviation D6: the interpreter of `lean --run` took about
    # 70 ms per grid cell); the Lean code it runs is the same.
    for m in mains:
        lakefile += f'\n[[lean_exe]]\nname = "{m.lower()}"\nroot = "mains.{m}"\n'
    (dst / "lakefile.toml").write_text(lakefile)
    print(f"{comb}: modules {' '.join(modules)}; mains {' '.join(mains)}; feasible {feasible}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

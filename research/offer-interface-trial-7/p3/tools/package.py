#!/usr/bin/env python3
"""Assemble trial 7's Lake package for one commit.

Usage: python3 -I tools/package.py COMMIT P3DIR DESTDIR

COMMIT is `main` (`fee578ce`, the IS and SC self-tests: module `T7Fixtures`) or `F`
(`49b2f42`, the rows, the grid and the outputs of B4). P3DIR is this directory (`p3/`). DESTDIR must be two levels
below the root of a checkout of COMMIT, as trial 4's templates require (`path = "../.."`). Copies
`lean/lakefile.toml.in` to `lakefile.toml` (with `globs = ["OfferTrial.+"]` added after the
library's name, as trial 4's `tools/modules.py` does), `lean/lake-manifest.json.in` to
`lake-manifest.json`, `lean/lean-toolchain`, the modules of the commit into DESTDIR/OfferTrial and
its files of `lean/mains/` into DESTDIR/mains, byte for byte (the table below). A module is named
by its path below `OfferTrial/` without `.lean` (`Neg/A1` is the module `OfferTrial.Neg.A1`); a
main by its path below `mains/` (`axioms/Neg_A1`). Prints what it copied.
"""
import shutil
import sys
from pathlib import Path

# The outcome modules, one row each (p3/README.md, "Modules").
NEG = ["A1", "A2", "A3", "A4", "A5_AL", "A5_AE", "A6", "A7", "A8", "A9", "A10", "A11", "A12",
       "O6_CV", "O6_SF", "O8_SF", "O7_GOS"]
SPEC = ["DU", "DF", "CC", "PS", "AE"]
EQ = ["Fit", "Cover", "Plan", "Asks"]
ROWS = ["A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8", "A9", "A10", "A11", "A12", "H1", "H2", "H3",
        "O6", "O7", "O8p"]
WRAPPERS = [f"Wrappers/{r}" for r in ROWS] + ["WrapperBase"]
OUT = ["Out/Base"] + [f"Out/{r}" for r in ROWS]
OUTCOME = ([f"Neg/{r}" for r in NEG] + [f"SpecT/{r}" for r in SPEC] + [f"Sel/{r}" for r in SPEC] +
           [f"Eq/{r}" for r in EQ] + ["T7ChainF"])
AXIOMS = ([f"axioms/Neg_{r}" for r in NEG] + [f"axioms/SpecT_{r}" for r in SPEC] +
          [f"axioms/Sel_{r}" for r in SPEC] + [f"axioms/Eq_{r}" for r in EQ] +
          ["axioms/ChainF", "axioms/ChainLemmas"])

# commit -> (modules, mains)
TABLE = {
    "main": (["T7Fixtures"], ["T7Meta"]),
    "F": (["T7Stmt", "T7SpecDef", "T7ChainDefs", "T7ChainLemmas", "T7Fixtures", "T7Grid"] +
          WRAPPERS + OUT + OUTCOME,
          ["T7Meta", "T7GridPrint", "out/F"] + [f"out/{r}" for r in ROWS] + AXIOMS),
}


def main():
    if len(sys.argv) != 4 or sys.argv[1] not in TABLE:
        print(__doc__, file=sys.stderr)
        return 2
    comb, src, dst = sys.argv[1], Path(sys.argv[2]) / "lean", Path(sys.argv[3])
    (dst / "OfferTrial").mkdir(parents=True, exist_ok=True)
    (dst / "mains").mkdir(parents=True, exist_ok=True)
    lakefile = (src / "lakefile.toml.in").read_text(encoding="utf-8")
    marker = 'name = "OfferTrial"\n'
    if lakefile.count(marker) != 1:
        print("package: the library's name does not occur once in the template", file=sys.stderr)
        return 1
    (dst / "lakefile.toml").write_text(
        lakefile.replace(marker, marker + 'globs = ["OfferTrial.+"]\n', 1), encoding="utf-8")
    shutil.copy(src / "lake-manifest.json.in", dst / "lake-manifest.json")
    shutil.copy(src / "lean-toolchain", dst / "lean-toolchain")
    modules, mains = TABLE[comb]
    for d, names in (("OfferTrial", modules), ("mains", mains)):
        for m in names:
            (dst / d / m).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(src / d / f"{m}.lean", dst / d / f"{m}.lean")
    print(f"{comb}: modules {' '.join(modules)}; mains {' '.join(mains)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

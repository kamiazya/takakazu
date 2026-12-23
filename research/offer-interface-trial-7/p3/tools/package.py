#!/usr/bin/env python3
"""Assemble trial 7's Lake package for one commit.

Usage: python3 -I tools/package.py COMMIT P3DIR DESTDIR

COMMIT is `main` (`fee578ce`, the IS and SC self-tests: module `T7Fixtures`) or `F`
(`49b2f42`, the rows, the grid and the outputs of B4). P3DIR is this directory (`p3/`). DESTDIR must be two levels
below the root of a checkout of COMMIT, as trial 4's templates require (`path = "../.."`). Copies
`lean/lakefile.toml.in` to `lakefile.toml` (with `globs = ["OfferTrial.+"]` added after the
library's name, as trial 4's `tools/modules.py` does), `lean/lake-manifest.json.in` to
`lake-manifest.json`, `lean/lean-toolchain`, the modules of the commit into DESTDIR/OfferTrial and
its files of `lean/mains/` into DESTDIR/mains, byte for byte (the table below). Prints what it copied.
"""
import shutil
import sys
from pathlib import Path

# commit -> (modules, mains)
TABLE = {
    "main": (["T7Fixtures"], ["T7Meta"]),
    "F": (["T7Stmt", "T7SpecDef", "T7Wrappers", "T7", "T7Spec", "T7Chain", "T7Fixtures", "T7Grid",
           "T7Out"],
          ["T7Meta", "T7Axioms", "T7GridPrint", "T7OutPrint"]),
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
    for m in modules:
        shutil.copy(src / "OfferTrial" / f"{m}.lean", dst / "OfferTrial" / f"{m}.lean")
    for m in mains:
        shutil.copy(src / "mains" / f"{m}.lean", dst / "mains" / f"{m}.lean")
    print(f"{comb}: modules {' '.join(modules)}; mains {' '.join(mains)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

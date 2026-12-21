#!/usr/bin/env python3
"""Assemble trial 5's Lake package for one commit (PREREGISTRATION.md, Reproduction).

Usage: python3 -I tools/package.py COMMIT TRIAL5DIR DESTDIR

COMMIT is `main`, `E` or `M51`. First runs trial 4's `tools/modules.py main TRIAL4DIR DESTDIR`,
unchanged (TRIAL4DIR is `TRIAL5DIR/../realization-offer-trial`): it copies trial 4's package
templates (`lakefile.toml.in`, `lake-manifest.json.in`, `lean-toolchain`), trial 4's modules
`Base` and `Twins` and its `mains/Twins.lean`, and declares the executable `twins` (P2(c)). Then
copies, unchanged, the modules of the table below: trial 4's from TRIAL4DIR/OfferTrial and trial
5's from TRIAL5DIR/OfferTrial, into DESTDIR/OfferTrial, and trial 5's `mains/` files into
DESTDIR/mains (run with `lake env lean --run`). Prints what it copied.
"""
import shutil
import subprocess
import sys
from pathlib import Path

# commit -> (trial 4's modules, trial 5's modules, trial 5's mains)
TABLE = {
    "main": ([], ["T5Cands", "T5Repr0"], ["T5Print"]),
    "E": (["Fixture", "S"], ["T5Cands", "T5Repr", "T5S", "T5U3"], ["T5Print", "T5W"]),
    "M51": ([], ["T5U3"], []),
}


def main():
    if len(sys.argv) != 4 or sys.argv[1] not in TABLE:
        print(__doc__, file=sys.stderr)
        return 2
    comb, t5, dst = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3])
    t4 = t5.parent / "realization-offer-trial"
    r = subprocess.run([sys.executable, "-I", str(t4 / "tools" / "modules.py"), "main", str(t4), str(dst)])
    if r.returncode != 0:
        return 1
    m4, m5, mains = TABLE[comb]
    for m in m4:
        shutil.copy(t4 / "OfferTrial" / f"{m}.lean", dst / "OfferTrial" / f"{m}.lean")
    for m in m5:
        shutil.copy(t5 / "OfferTrial" / f"{m}.lean", dst / "OfferTrial" / f"{m}.lean")
    for m in mains:
        shutil.copy(t5 / "mains" / f"{m}.lean", dst / "mains" / f"{m}.lean")
    print(f"{comb}: trial 4's modules Base Twins {' '.join(m4)}; trial 5's modules {' '.join(m5)}; "
          f"trial 5's mains {' '.join(mains)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

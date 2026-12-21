#!/usr/bin/env python3
"""Assemble trial 6's Lake package for one commit (trial 5's `tools/package.py`, with trial 6's
modules added).

Usage: python3 -I tools/package.py COMMIT TRIAL4DIR TRIAL5DIR TRIAL6DIR DESTDIR

COMMIT is `main` or `Ep` (E′). First runs trial 4's `tools/modules.py main TRIAL4DIR DESTDIR`,
unchanged: it copies trial 4's package templates (`lakefile.toml.in`, `lake-manifest.json.in`,
`lean-toolchain`), trial 4's modules `Base` and `Twins` and its `mains/Twins.lean`, and declares
the executable `twins` (P2(c)). Then copies, unchanged, the modules of the table below from
TRIAL4DIR/OfferTrial, TRIAL5DIR/OfferTrial and TRIAL6DIR/OfferTrial into DESTDIR/OfferTrial, and
the files of `mains/` (run with `lake env lean --run`) into DESTDIR/mains. TRIAL4DIR and
TRIAL5DIR are the directories of trials 4 and 5 at `92b53fd`. Prints what it copied.
"""
import shutil
import subprocess
import sys
from pathlib import Path

# commit -> (trial 4's modules, trial 5's modules, trial 6's modules, trial 5's mains,
#            trial 6's mains)
TABLE = {
    "main": ([], ["T5Cands", "T5Repr0"], [], ["T5Print"], []),
    "Ep": (["Fixture", "S"], ["T5Cands", "T5Repr", "T5S"], ["T6Spec", "T6", "T6Scratch"],
           ["T5Print", "T5W"], ["T6Meta"]),
}


def main():
    if len(sys.argv) != 6 or sys.argv[1] not in TABLE:
        print(__doc__, file=sys.stderr)
        return 2
    comb = sys.argv[1]
    t4, t5, t6 = (Path(a).resolve() for a in sys.argv[2:5])
    dst = Path(sys.argv[5])
    r = subprocess.run([sys.executable, "-I", str(t4 / "tools" / "modules.py"), "main", str(t4), str(dst)])
    if r.returncode != 0:
        return 1
    m4, m5, m6, mains5, mains6 = TABLE[comb]
    for src, mods in ((t4, m4), (t5, m5), (t6, m6)):
        for m in mods:
            shutil.copy(src / "OfferTrial" / f"{m}.lean", dst / "OfferTrial" / f"{m}.lean")
    for src, mains in ((t5, mains5), (t6, mains6)):
        for m in mains:
            shutil.copy(src / "mains" / f"{m}.lean", dst / "mains" / f"{m}.lean")
    print(f"{comb}: trial 4's modules Base Twins {' '.join(m4)}; trial 5's modules {' '.join(m5)}; "
          f"trial 6's modules {' '.join(m6)}; mains {' '.join(mains5 + mains6)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

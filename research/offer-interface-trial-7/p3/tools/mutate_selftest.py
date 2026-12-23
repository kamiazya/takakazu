#!/usr/bin/env python3
"""The self-test of trial 7's `tools/mutate.py` (p1c/DECISIONS.md item 3). Text only: it builds
and elaborates nothing. It runs after P3 and before P4.

Usage: python3 -I tools/mutate_selftest.py FDIR SCRATCH

FDIR holds F's `Evidentc/Realization/{Range,Offer,Select,Feasible}.lean`; SCRATCH is an empty
scratch directory. For each row of the table: copy F's file into SCRATCH, run `mutate.py <row>
SCRATCH` (which must exit 0), and check that the result equals F's text with the target replaced
by the replacement once, and that every line outside the target's lines is byte-equal to F's.
Then two controls, which `mutate.py` must refuse (exit 1, the file unchanged): a target that occurs
twice (the target of A6 written twice into the copy) and a target that does not occur (the copy
after the replacement, mutated again). Exits 0 only when every check passes.
"""
import importlib.util
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def table():
    # Loading `mutate.py` must not write `tools/__pycache__/` into the trial directory.
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("mutate", HERE / "mutate.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.MUTATIONS


def run(row, scratch):
    return subprocess.run([sys.executable, "-I", str(HERE / "mutate.py"), row, str(scratch)],
                          capture_output=True, text=True).returncode


def main(argv):
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    fdir, scratch = Path(argv[0]), Path(argv[1])
    ok = True
    for row, (_, file, _, old, new, _) in table().items():
        src = fdir / file
        dst = scratch / file
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(src, dst)
        before = src.read_text(encoding="utf-8")
        rc = run(row, scratch)
        after = dst.read_text(encoding="utf-8")
        i = before.find(old)
        good = (rc == 0 and before.count(old) == 1 and
                after == before[:i] + new + before[i + len(old):])
        pre, post = before[:i].split("\n"), before[i + len(old):].split("\n")
        apre, apost = after[:i].split("\n"), after[i + len(new):].split("\n")
        good = good and pre[:-1] == apre[:-1] and post[1:] == apost[1:]
        print(f"{'PASS' if good else 'FAIL'} {row}: applies once, other lines byte-equal")
        ok = ok and good
        # Control: the target no longer occurs in the mutated copy (for rows whose replacement
        # does not contain the target).
        if old not in after:
            rc2 = run(row, scratch)
            same = dst.read_text(encoding="utf-8") == after
            print(f"{'PASS' if rc2 == 1 and same else 'FAIL'} {row} control: absent target refused")
            ok = ok and rc2 == 1 and same
    # Control: a target that occurs twice.
    _, file, _, old, _, _ = table()["A6"]
    dst = scratch / file
    twice = (fdir / file).read_text(encoding="utf-8") + "\n" + old + "\n"
    dst.write_text(twice, encoding="utf-8")
    rc = run("A6", scratch)
    same = dst.read_text(encoding="utf-8") == twice
    print(f"{'PASS' if rc == 1 and same else 'FAIL'} A6 control: a target that occurs twice is refused")
    ok = ok and rc == 1 and same
    print("mutate self-test: all pass" if ok else "mutate self-test: FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

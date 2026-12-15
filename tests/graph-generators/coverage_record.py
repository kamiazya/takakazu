#!/usr/bin/env python3
"""Write the record of a coverage measurement, or check a committed one.

  coverage_record.py write COMMIT BASE_CLASSES ALL_CLASSES > RECORD
      From the output of `lake exe generate classify` on the test graphs (BASE_CLASSES) and on
      the graphs of every case (ALL_CLASSES), a flat JSON object: the commit measured, the
      date, the numbers of graphs, malformed graphs and covered classes, the count of each
      feasible class (`base.class.B C A S R I`), and the uncovered classes.
  coverage_record.py check RECORD
      The record is consistent: the class counts add up to the classified graphs, the covered
      classes are those with a count, and the uncovered ones those without.

Classes are written `B C A S R I`: the size bucket (0: n = 1, 1: 2-4, 2: 5-16, 3: at least 17),
then weakly connected, acyclic, self-loop, repeated edge, isolated source, each 1 or 0.
"""
import datetime
import json
import sys


def read(path, prefix, rec):
    counts = {}
    for line in open(path):
        t = line.split()
        if t and t[0] == "coverage":
            counts[" ".join(t[1:7])] = int(t[7])
        elif t and t[0] == "summary":
            rec[f"{prefix}.{t[1]}"] = t[2]
    for c, k in counts.items():
        rec[f"{prefix}.class.{c}"] = str(k)
    rec[f"{prefix}.uncovered"] = "; ".join(c for c, k in counts.items() if k == 0) or "none"
    rec[f"{prefix}.uncovered.count"] = str(sum(1 for k in counts.values() if k == 0))


def check(path):
    rec = json.load(open(path))
    for prefix in ("base", "all"):
        classes = {k[len(prefix) + 7:]: int(v) for k, v in rec.items()
                   if k.startswith(prefix + ".class.")}
        if len(classes) != 57:
            sys.exit(f"{prefix}: {len(classes)} classes, expected the 57 feasible ones")
        classified = int(rec[f"{prefix}.graphs"]) - int(rec[f"{prefix}.malformed"])
        if sum(classes.values()) != classified:
            sys.exit(f"{prefix}: the class counts add up to {sum(classes.values())}, not {classified}")
        covered = sum(1 for v in classes.values() if v > 0)
        if str(covered) != rec[f"{prefix}.classes-covered"]:
            sys.exit(f"{prefix}: {covered} classes with a count, the record says {rec[prefix + '.classes-covered']}")
        uncovered = "; ".join(c for c, v in classes.items() if v == 0) or "none"
        if uncovered != rec[f"{prefix}.uncovered"]:
            sys.exit(f"{prefix}: the uncovered classes are {uncovered}")
    print(f"record consistent: {rec['base.graphs']} test graphs, {rec['base.classes-covered']} classes covered")


def main(argv):
    if len(argv) == 5 and argv[1] == "write":
        rec = {"commit": argv[2], "date": datetime.date.today().isoformat()}
        read(argv[3], "base", rec)
        read(argv[4], "all", rec)
        json.dump(rec, sys.stdout, indent=2, sort_keys=True)
        sys.stdout.write("\n")
    elif len(argv) == 3 and argv[1] == "check":
        check(argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)

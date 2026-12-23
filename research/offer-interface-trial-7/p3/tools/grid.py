#!/usr/bin/env python3
"""Generate trial 7's grid (PREREGISTRATION.md, section 4.3; the rule and the sets are in
p3/GRID.md). Deterministic, standard library only; it reads no file.

Usage: python3 -I tools/grid.py OUT.tsv      -- writes the cells, one per line
       python3 -I tools/grid.py --count      -- prints the count of each group and the total

Each line is the cell's group and its axis indices, separated by tabs; the meaning of each index
is the table of its axis in GRID.md. The Lean printer (`lean/mains/T7GridPrint.lean`) reads this
file and prints, for each line, one JSON line with its outputs (GRID.md, "Formats"). The rule: the full
product of the axes within each group, and the groups one after the other (F, I, S, G).
"""
import itertools
import sys

# Group F: fit, plan, asks and values.
F_AXES = [
    ("range", 4), ("domain", 4), ("needAccuracy", 4), ("contractAccuracy", 4),
    ("needSites", 4), ("site", 2), ("proof", 2), ("level", 2), ("label", 2), ("complete", 2),
]
# Group I: pairs of offers (model, site, label) twice.
I_AXES = [("model1", 4), ("site1", 2), ("label1", 2), ("model2", 4), ("site2", 2), ("label2", 2)]
# Group S: selectWith on lists of 0 to 3 keys out of 4 (with repetition), under 2 tie rules.
S_KEYS = 4
S_TIES = 2
S_ORDERS = 2  # the subjects in the order of the keys, or reversed
# Group G: collect, feasible selection and generation.
G_AXES = [
    ("offers", 7), ("further", 4), ("entryClaimIsLink", 2), ("claimLink", 2),
    ("claimEntry", 2), ("claimFurther", 2), ("site", 2), ("profile", 2),
]


def product(axes):
    return itertools.product(*(range(n) for _, n in axes))


def cells():
    for t in product(F_AXES):
        yield ("F",) + t
    for t in product(I_AXES):
        yield ("I",) + t
    for tie in range(S_TIES):
        for order in range(S_ORDERS):
            for n in range(4):
                for ks in itertools.product(range(S_KEYS), repeat=n):
                    # The tie rule, the subject order, the list length, then the keys.
                    yield ("S", tie, order, n) + ks
    for t in product(G_AXES):
        yield ("G",) + t


def main(argv):
    if argv == ["--count"]:
        counts = {}
        for c in cells():
            counts[c[0]] = counts.get(c[0], 0) + 1
        for g in "FISG":
            print(f"{g}\t{counts.get(g, 0)}")
        print(f"total\t{sum(counts.values())}")
        return 0
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with open(argv[0], "w", encoding="utf-8", newline="\n") as out:
        for c in cells():
            out.write("\t".join(str(x) for x in c) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

#!/usr/bin/env python3
"""Convert the test vectors of the certifying-bfs experiment (branch `certifying-bfs`) to the
graph lines that `lake exe generate classify` reads.

Its vectors are cases of five lines (`case ID FAMILY CONTROL VERDICT CORE`, `graph N S M U0 V0
…`, then labels, parents and a digest). A test graph of its generator is the graph of a case whose
control is `honest` (one per graph with a vertex) or `empty-graph` (the graph without vertices).
The other controls present modified graphs to its checker; they are written to a second file.

The source S is moved to label 0 by swapping the labels 0 and S, an isomorphism that changes no
other property. Nothing of that experiment's code is used: this reads its output only.

Usage: adapt_bfs_vectors.py VECTORS BASE_OUT ALL_OUT
  BASE_OUT  the graphs of the cases `honest` and `empty-graph`, one line each;
  ALL_OUT   the graph of every case.
"""
import sys


def relabel(n, s, edges):
    if n == 0 or s == 0:
        return edges
    def swap(x):
        return s if x == 0 else 0 if x == s else x
    return [(swap(a), swap(b)) for a, b in edges]


def main(vectors, base_out, all_out):
    base, every = [], []
    case = None
    for line in open(vectors):
        t = line.split()
        if not t:
            continue
        if t[0] == "case":
            case = (t[1], t[3])
        elif t[0] == "graph":
            n, s, m = int(t[1]), int(t[2]), int(t[3])
            xs = [int(x) for x in t[4:]]
            if len(xs) != 2 * m:
                sys.exit(f"case {case[0]}: {len(xs)} numbers for {m} edges")
            edges = relabel(n, s, [(xs[2 * i], xs[2 * i + 1]) for i in range(m)])
            text = f"graph {case[0]} {n} {m} " + " ".join(f"{a} {b}" for a, b in edges)
            every.append(text.rstrip())
            if case[1] in ("honest", "empty-graph"):
                base.append(text.rstrip())
    with open(base_out, "w") as f:
        f.write("\n".join(base) + "\n")
    with open(all_out, "w") as f:
        f.write("\n".join(every) + "\n")
    print(f"test graphs: {len(base)}, cases: {len(every)}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(*sys.argv[1:])

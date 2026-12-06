#!/usr/bin/env python3
"""Independent oracle for the vectors of graph-representations.

Written from PREREGISTRATION.md (sections 4 and 8), not from the Lean code: the CSR by a stable
sort of the edges on their source, the adjacency lists by appending, the dense matrix by a
dictionary of least weights, the round trips by composing these, and the validity of each
storage from its definition. Every field that Lean wrote is compared; the costs are not (the
Rust check compares them).

Usage: check_vectors.py VECTORS. Exit code 1 when a vector disagrees.
"""
import sys


def nums(s):
    return [int(x) for x in s.split()]


def triples(s):
    v = nums(s)
    return [tuple(v[i:i + 3]) for i in range(0, len(v), 3)]


def csr_of(n, es):
    order = sorted(range(len(es)), key=lambda i: es[i][0])  # stable
    ptr = [0] * (n + 1)
    for u, _, _ in es:
        ptr[u + 1] += 1
    for i in range(n):
        ptr[i + 1] += ptr[i]
    return ptr, [es[i][1] for i in order], [es[i][2] for i in order]


def edges_of_csr(n, ptr, col, val):
    return [(u, col[p], val[p]) for u in range(n) for p in range(ptr[u], ptr[u + 1])]


def dense_of(n, es):
    best = {}
    for u, v, w in es:
        best[(u, v)] = min(w, best.get((u, v), w))
    return [best.get((k // n, k % n)) for k in range(n * n)]


def edges_of_dense(n, cells):
    return [(k // n, k % n, w) for k, w in enumerate(cells) if w is not None]


def csr_valid(n, ptr, col, val, weighted=True):
    m = len(col)
    return (len(ptr) == n + 1 and ptr[0] == 0 and all(ptr[i] <= ptr[i + 1] for i in range(n))
            and ptr[n] == m and all(x < n for x in col) and len(val) == (m if weighted else 0))


def check_el(f):
    n, es = int(f[2]), triples(f[3])
    ptr, col, val = csr_of(n, es)
    rows = [[(v, w) for (u, v, w) in es if u == r] for r in range(n)]
    cells = dense_of(n, es)
    grouped = edges_of_csr(n, ptr, col, val)
    via_dense = edges_of_dense(n, cells)
    rptr, rcol, rval = csr_of(n, via_dense)
    pairs = [(u, v) for u, v, _ in es]
    flags = [len(set(pairs)) == len(pairs), all(es[i][0] <= es[i + 1][0] for i in range(len(es) - 1)),
             all(col[p - 1] < col[p] for u in range(n) for p in range(ptr[u] + 1, ptr[u + 1])),
             sorted(via_dense) == sorted(es), (rptr, rcol, rval) == (ptr, col, val)]
    lean_rows = [] if n == 0 else [nums(r) for r in f[7].split(';')]
    lean_cells = [None if x == '-' else int(x) for x in f[8].split()]
    return (all(u < n and v < n for u, v, _ in es) and csr_valid(n, ptr, col, val)
            and [ptr, col, val] == [nums(f[4]), nums(f[5]), nums(f[6])]
            and [[x for p in r for x in p] for r in rows] == lean_rows and cells == lean_cells
            and grouped == triples(f[9]) and via_dense == triples(f[10])
            and [rptr, rcol, rval] == [nums(f[11]), nums(f[12]), nums(f[13])]
            and [int(b) for b in flags] == nums(f[14])
            and flags[3] == flags[0]  # H6.4: the dense round trip is a permutation iff no repeated pair
            and flags[4] == flags[2])  # H6.5: CSR -> dense -> CSR is the identity iff the CSR is canonical


def main():
    counts = {"vectors": 0, "mismatched": 0, "malformed": 0, "accepted": 0, "ir": 0, "irbad": 0,
              "nodup": 0, "identity": 0}
    with open(sys.argv[1]) as fh:
        for line in fh:
            f = line.rstrip("\n").split("|")
            if f[0] == "el":
                counts["vectors"] += 1
                good = check_el(f)
                counts["nodup"] += nums(f[14])[0]
                counts["identity"] += nums(f[14])[4]
                if not good:
                    counts["mismatched"] += 1
                    print("mismatch:", "|".join(f[:3]), file=sys.stderr)
            elif f[0] == "bad-el":
                counts["malformed"] += 1
                n = int(f[2])
                counts["accepted"] += all(u < n and v < n for u, v, _ in triples(f[3]))
            elif f[0] == "bad-csr":
                counts["malformed"] += 1
                counts["accepted"] += csr_valid(int(f[2]), nums(f[3]), nums(f[4]), nums(f[5]))
            elif f[0] == "bad-dense":
                counts["malformed"] += 1
                counts["accepted"] += len(f[2].split()) == int(f[1]) ** 2
            elif f[0] == "ir-valid":
                counts["ir"] += 1
                n, m, s = int(f[1]), int(f[2]), nums(f[3])
                want = int(csr_valid(n, s[:n + 1], s[n + 1:n + 1 + m], [], weighted=False))
                counts["irbad"] += want != int(f[4])
            elif f[0] == "ir-build":
                counts["ir"] += 1
                n, v = int(f[1]), nums(f[3])
                ptr, col, _ = csr_of(n, [(v[i], v[i + 1], 0) for i in range(0, len(v), 2)])
                counts["irbad"] += [ptr, col] != [nums(f[4]), nums(f[5])]
            else:
                raise SystemExit(f"unknown line kind {f[0]}")
    print(f"vectors: {counts['vectors']}")
    print(f"mismatched vectors: {counts['mismatched']}")
    print(f"malformed storage: {counts['malformed']}, accepted: {counts['accepted']}")
    print(f"IR vectors: {counts['ir']}, mismatched: {counts['irbad']}")
    print(f"edge lists without repeated pairs: {counts['nodup']}")
    print(f"CSR -> dense -> CSR the identity: {counts['identity']}")
    bad = counts["mismatched"] + counts["accepted"] + counts["irbad"]
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

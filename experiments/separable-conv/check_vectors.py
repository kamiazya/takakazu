#!/usr/bin/env python3
"""Check the vectors and the finder lines of the separable-conv generator with Python integers.

The script shares no code and no table with the Lean generator.

Vectors (`generate vectors`): each line is `NAME X00 ... X33 R00 ... R33` in decimal, the 16
words of a 4 x 4 image in row-major order and the 16 result words. The expected results are
the two-dimensional cyclic convolution by the kernel of NAME, computed here as four nested
loops over Python integers, each input word read as two's complement, and reduced modulo
2^32. The kernels are written here: A = (1, 2, 1) x (1, 2, 1) for direct2d_a and sep2d_a,
B = (3, 1, 4) x (1, 5, 9) for direct2d_b and sep2d_b. A vector is counted as `exact` when
every result read as two's complement is the integer convolution itself.

Finder lines (`generate finder`): each line is `SET K1 K2 ENTRIES... none` or
`SET K1 K2 ENTRIES... some U... ; V...`, the kernel in row-major order. The kernel has rank at
most one when every 2 x 2 minor is zero (computed here, no gcd). A line agrees when the kernel
gets a certificate exactly when it has rank at most one, and the outer product of the
certificate (K1 values U, K2 values V) is the kernel. The script builds each set itself
(s2x2: every 2 x 2 kernel with entries -8 to 7; s3x3: every 3 x 3 kernel with entries in
(-1, 0, 1, 2); outer: u x v for every u and v in (-2, ..., 3)^3, with repeats; line: every
1 x k and k x 1 kernel with 1 <= k <= 5 and entries 0 to 3) and requires the lines of each
set to be that multiset of kernels.

Usage: check_vectors.py VECTORS_FILE FINDER_FILE. Prints the counts, and a line
`vectors line N: ...` or `finder line N: ...` for each disagreement. Exit code 0 if every line
agrees and every set and function is complete, 1 otherwise, 2 on a usage or input error.
"""
import itertools
import sys
from collections import Counter

FACTORS = {"a": ((1, 2, 1), (1, 2, 1)), "b": ((3, 1, 4), (1, 5, 9))}
NAMES = ("direct2d_a", "sep2d_a", "direct2d_b", "sep2d_b")
M = 2 ** 32


def die(message):
    print(message, file=sys.stderr)
    sys.exit(2)


def outer(u, v):
    return [[a * b for b in v] for a in u]


def signed(w):
    return w - M if w >= 2 ** 31 else w


def conv(x, k):
    """The cyclic convolution of the 4 x 4 image x by the 3 x 3 kernel k."""
    c = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            for p in range(3):
                for q in range(3):
                    c[(i + p) % 4][(j + q) % 4] += x[i][j] * k[p][q]
    return [c[a][b] for a in range(4) for b in range(4)]


def rank_at_most_one(rows):
    k1, k2 = len(rows), len(rows[0])
    return all(rows[p][q] * rows[r][s] == rows[p][s] * rows[r][q]
               for p in range(k1) for r in range(p + 1, k1) for q in range(k2) for s in range(q + 1, k2))


def expected_sets():
    sets = {"s2x2": Counter(), "s3x3": Counter(), "outer": Counter(), "line": Counter()}
    for e in itertools.product(range(-8, 8), repeat=4):
        sets["s2x2"][(2, 2, e)] += 1
    for e in itertools.product((-1, 0, 1, 2), repeat=9):
        sets["s3x3"][(3, 3, e)] += 1
    vs = list(itertools.product(range(-2, 4), repeat=3))
    for u in vs:
        for v in vs:
            sets["outer"][(3, 3, tuple(a * b for a in u for b in v))] += 1
    for k in range(1, 6):
        for e in itertools.product(range(4), repeat=k):
            sets["line"][(1, k, e)] += 1
            sets["line"][(k, 1, e)] += 1
    return sets


def check_vectors(path):
    count = Counter()
    bad = exact = 0
    with open(path) as f:
        for number, line in enumerate(f, 1):
            parts = line.split()
            if not parts:
                continue
            name = parts[0]
            if name not in NAMES or len(parts) != 33:
                die(f"vectors line {number}: not a vector of the four functions")
            nums = [int(p) for p in parts[1:]]
            if any(not 0 <= v < M for v in nums):
                die(f"vectors line {number}: not a u32 word")
            x = [[signed(nums[4 * i + j]) for j in range(4)] for i in range(4)]
            c = conv(x, outer(*FACTORS[name[-1]]))
            got = nums[16:]
            count[name] += 1
            if got != [v % M for v in c]:
                bad += 1
                print(f"vectors line {number}: {name} mismatch")
            elif [signed(v) for v in got] == c:
                exact += 1
    for name in NAMES:
        print(f"oracle vectors {name}: {count[name]} vectors")
    print(f"oracle vectors exact: {exact} vectors where every result read as two's complement is the integer convolution")
    print(f"oracle vectors: {sum(count.values())} vectors, {bad} mismatches")
    return bad == 0 and all(count[n] > 0 for n in NAMES)


def check_finder(path):
    sets = expected_sets()
    seen = {s: Counter() for s in sets}
    stats = {s: Counter() for s in sets}
    bad = 0
    with open(path) as f:
        for number, line in enumerate(f, 1):
            parts = line.split()
            if not parts:
                continue
            try:
                name, k1, k2 = parts[0], int(parts[1]), int(parts[2])
                entries = tuple(int(p) for p in parts[3:3 + k1 * k2])
                verdict = parts[3 + k1 * k2]
                rest = parts[4 + k1 * k2:]
            except (IndexError, ValueError):
                die(f"finder line {number}: cannot read")
            if name not in sets or len(entries) != k1 * k2:
                die(f"finder line {number}: unknown set or wrong size")
            seen[name][(k1, k2, entries)] += 1
            rows = [list(entries[p * k2:(p + 1) * k2]) for p in range(k1)]
            rank1 = rank_at_most_one(rows)
            st = stats[name]
            st["kernels"] += 1
            st["rank1"] += rank1
            ok = False
            if verdict == "none" and not rest:
                st["none"] += 1
                ok = not rank1
            elif verdict == "some" and len(rest) == k1 + k2 + 1 and rest[k1] == ";":
                st["some"] += 1
                u = [int(p) for p in rest[:k1]]
                v = [int(p) for p in rest[k1 + 1:]]
                ok = rank1 and outer(u, v) == rows
            if not ok:
                bad += 1
                print(f"finder line {number}: {name} verdict {verdict} disagrees (rank at most one: {rank1})")
    complete = True
    for name in sets:
        st = stats[name]
        same = seen[name] == sets[name]
        complete = complete and same
        print(f"oracle finder {name}: {st['kernels']} kernels, {'the' if same else 'NOT the'} expected set,"
              f" {st['rank1']} of rank at most one, {st['some']} accepted, {st['none']} rejected")
    print(f"oracle finder: {sum(s['kernels'] for s in stats.values())} kernels, {bad} mismatches")
    return bad == 0 and complete


def main():
    if len(sys.argv) != 3:
        print("usage: check_vectors.py VECTORS_FILE FINDER_FILE", file=sys.stderr)
        return 2
    ok_vectors = check_vectors(sys.argv[1])
    ok_finder = check_finder(sys.argv[2])
    return 0 if ok_vectors and ok_finder else 1


if __name__ == "__main__":
    sys.exit(main())

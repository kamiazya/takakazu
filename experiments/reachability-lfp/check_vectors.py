#!/usr/bin/env python3
"""Check the vectors of `lake exe generate vectors` against a breadth-first search in Python.

Written from the definition of the graphs in README.md (vertices 0 to n - 1; an edge or a
source at or above n is ignored; repeated edges and self-loops allowed), not from the Lean
code. Each line is

    family|n|sources|edges u v u v ...|33 words|lfp short nonmono

where the words are the source word and the 32 adjacency rows, and lfp, short and nonmono are
sets of vertices as numbers (bit v for vertex v): the least fixed point, the iterate with n - 1
rounds, and n iterations of the non-monotone operator G. For every line this script checks,
with a queue-based BFS that records the depth of each reached vertex:

  - lfp is the set of reached vertices;
  - short is the set of vertices at depth at most n - 2 (empty for n <= 1);
  - the source word has bit v exactly for the sources below n, and row u, for u < 32, has bit v
    exactly when u < n, v < n and (u, v) is an edge;

and counts the vectors on which short differs from lfp, those that have a vertex at depth
n - 1, those of 32 vertices with a vertex at depth 31, and those on which nonmono differs from
the BFS. Exit code 1 on any mismatch or when the first two counts differ.

Usage: check_vectors.py VECTORS
"""

import sys
from collections import deque


def bfs(n, sources, edges):
    succ = {u: [] for u in range(n)}
    for u, v in edges:
        if u < n and v < n:
            succ[u].append(v)
    depth = {}
    queue = deque()
    for s in sources:
        if s < n and s not in depth:
            depth[s] = 0
            queue.append(s)
    while queue:
        u = queue.popleft()
        for v in succ[u]:
            if v not in depth:
                depth[v] = depth[u] + 1
                queue.append(v)
    return depth


def to_mask(vertices):
    m = 0
    for v in vertices:
        m |= 1 << v
    return m


def ints(field):
    return [int(x) for x in field.split()]


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_vectors.py VECTORS")
    total = mismatched = short_differs = depth_last = depth31 = nonmono_differs = 0
    for lineno, line in enumerate(open(sys.argv[1]), 1):
        family, n, sources, edges, words, sets = line.rstrip("\n").split("|")
        n = int(n)
        sources = ints(sources)
        flat = ints(edges)
        edges = list(zip(flat[0::2], flat[1::2]))
        words = ints(words)
        lfp, short, nonmono = ints(sets)
        depth = bfs(n, sources, edges)
        want_lfp = to_mask(depth)
        want_short = to_mask(v for v, d in depth.items() if d <= n - 2)
        want_src = to_mask(s for s in sources if s < n)
        want_rows = [to_mask(v for (a, v) in edges if a == u and u < n and v < n)
                     for u in range(32)]
        bad = []
        if lfp != want_lfp:
            bad.append(f"lfp {lfp} != BFS {want_lfp}")
        if short != want_short:
            bad.append(f"iterate n - 1 {short} != depth <= n - 2 {want_short}")
        if len(words) != 33 or words[0] != want_src or words[1:] != want_rows:
            bad.append("words differ from the encoding of the edge list")
        if bad:
            mismatched += 1
            print(f"line {lineno} ({family}, n = {n}): " + "; ".join(bad))
        total += 1
        short_differs += short != lfp
        depth_last += n >= 1 and any(d == n - 1 for d in depth.values())
        depth31 += n == 32 and any(d == 31 for d in depth.values())
        nonmono_differs += nonmono != want_lfp
    print(f"vectors: {total}")
    print(f"mismatched vectors: {mismatched}")
    print(f"iterate n - 1 differs from the least fixed point: {short_differs}")
    print(f"vectors with a vertex at depth n - 1: {depth_last}")
    print(f"vectors of 32 vertices with a vertex at depth 31: {depth31}")
    print(f"G iterated n times differs from the BFS: {nonmono_differs}")
    if mismatched:
        sys.exit(1)
    if short_differs != depth_last:
        sys.exit("the iterate with n - 1 rounds differs on another number of vectors than "
                 "those with a vertex at depth n - 1")


if __name__ == "__main__":
    main()

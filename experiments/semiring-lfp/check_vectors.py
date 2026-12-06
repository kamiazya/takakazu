#!/usr/bin/env python3
"""Oracle for the vectors of `lake exe generate out DIR` (PREREGISTRATION.md, section 8).

Usage: python3 -I check_vectors.py VECTORS

Written from the pre-registration, not from the Lean code. Each line is

    vec ID FAMILY N S K V EDGES EVAL atmost=0|1 iter=0|1

and must have both columns equal, and equal to the oracle: `v < N` and a queue BFS from `S` over
the listed edges reaches `v` within `K` edges. Prints the counts, the first mismatched lines,
and exits with 1 if any line mismatches.
"""

import sys
from collections import deque


def reach_within(n, edges, s, k):
    """Depth of each vertex reached from s by a queue BFS, cut at depth k."""
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
    depth = {s: 0}
    queue = deque([s])
    while queue:
        u = queue.popleft()
        if depth[u] == k:
            continue
        for v in adj.get(u, []):
            if v not in depth:
                depth[v] = depth[u] + 1
                queue.append(v)
    return depth


def main(argv):
    if len(argv) != 2:
        print("usage: check_vectors.py VECTORS", file=sys.stderr)
        return 2
    lines = mismatched = at_n = trues = 0
    cache = {}
    with open(argv[1], encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            parts = line.split()
            if len(parts) != 11 or parts[0] != "vec":
                print(f"line {number}: malformed: {line.rstrip()}")
                mismatched += 1
                continue
            n, s, k, v = (int(x) for x in parts[3:7])
            edges = [] if parts[7] == "-" else [
                tuple(int(x) for x in e.split(":")) for e in parts[7].split(",")]
            atmost, it = parts[9], parts[10]
            key = (n, parts[7], s, k)
            if key not in cache:
                cache[key] = reach_within(n, edges, s, k)
            expected = "1" if v < n and v in cache[key] else "0"
            lines += 1
            at_n += v == n
            trues += atmost == "atmost=1"
            if atmost != f"atmost={expected}" or it != f"iter={expected}":
                mismatched += 1
                if mismatched <= 5:
                    print(f"line {number}: expected {expected}: {line.rstrip()}")
    print(f"lines: {lines}")
    print(f"lines with v = n: {at_n}")
    print(f"true entries: {trues}")
    print(f"mismatched lines: {mismatched}")
    return 1 if mismatched else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

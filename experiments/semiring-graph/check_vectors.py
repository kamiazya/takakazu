#!/usr/bin/env python3
"""Independent oracle for the vectors of semiring-graph (`lake exe generate out DIR`).

Written from PREREGISTRATION.md (sections 3, 8 and 9), not from the Lean code. For every case
(a weighted graph with natural weights, a source s and a number k of steps) it recomputes:

* the least weight of the walks of exactly d edges from s, for d <= k, by the recurrence
  best[d + 1][v] = min over the edges (u, v, w) of best[d][u] + w (None for no walk);
* for n <= 4 and k <= 4, the same by enumerating every walk of at most k edges as a sequence of
  edge-list positions, without any recurrence; the two must agree;
* the Boolean rows by sets of vertices, and the labels by a queue BFS;
* the in-place Bellman-Ford loop (labels updated in edge-list order);
* the at-most-k rows in u32 saturating and in u32 wrapping min-plus, with explicit masks, over
  the dense matrix ident + A (A the clamped least weight of the edges (u, v, .), 2^32 - 1 for
  none), exactly as section 3 defines them;
* the operation counts of section 10 from its formulas (additions and multiplications each):
  one entry-list or CSR product m, k Jacobi rounds k m, k dense vector steps k n^2, k dense
  matrix products k n^3, compared with the counts that the generator reports (the last two only
  where it reports them, n <= 4 and k <= 4).

It compares every field of every case and prints the counts. Exit code 1 on any mismatch, with
the line and the field reported.

Usage: python3 -I check_vectors.py VECTORS
"""
import sys

M = 0xFFFFFFFF
MASK = 0xFFFFFFFF


def parse_row(text):
    return [None if x == "inf" else int(x) for x in text.split(",")]


def row_text(row):
    return ",".join("inf" if x is None else str(x) for x in row)


def recurrence(n, edges, s, k):
    """best[d][v] for d <= k: least weight of the walks of exactly d edges, None if none."""
    best = [[None] * n]
    best[0][s] = 0
    for _ in range(k):
        prev = best[-1]
        nxt = [None] * n
        for (u, v, w) in edges:
            if prev[u] is not None:
                c = prev[u] + w
                if nxt[v] is None or c < nxt[v]:
                    nxt[v] = c
        best.append(nxt)
    return best


def enumerate_walks(n, edges, s, k):
    """best[d][v] by listing every walk of d <= k edges (sequences of edge positions)."""
    best = [[None] * n for _ in range(k + 1)]
    out = {}
    for i, (u, v, w) in enumerate(edges):
        out.setdefault(u, []).append(i)

    def go(vertex, d, weight):
        if best[d][vertex] is None or weight < best[d][vertex]:
            best[d][vertex] = weight
        if d == k:
            return
        for i in out.get(vertex, []):
            go(edges[i][1], d + 1, weight + edges[i][2])

    go(s, 0, 0)
    return best


def min_opt(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b)


def at_most(best, n):
    row = [None] * n
    for r in best:
        row = [min_opt(a, b) for a, b in zip(row, r)]
    return row


def bool_rows(n, edges, s, k):
    reach = {s}
    seen = {s}
    for _ in range(k):
        reach = {v for (u, v, _) in edges if u in reach}
        seen |= reach
    return ["1" if v in reach else "0" for v in range(n)], ["1" if v in seen else "0" for v in range(n)]


def bfs(n, edges, s):
    adj = [[] for _ in range(n)]
    for (u, v, _) in edges:
        adj[u].append(v)
    dist = [None] * n
    dist[s] = 0
    queue = [s]
    for u in queue:
        for v in adj[u]:
            if dist[v] is None:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def in_place(n, edges, s, k):
    d = [None] * n
    d[s] = 0
    for _ in range(k):
        for (u, v, w) in edges:
            if d[u] is not None:
                d[v] = min_opt(d[v], d[u] + w)
    return d


def sat_mul(a, b):
    s = (a + b) & MASK
    return M if s < a else s


def wrap_mul(a, b):
    return (a + b) & MASK


def words_at_most(n, edges, s, k, mul):
    """k dense products over (ident + A) in u32 words, from the unit vector of s."""
    a = {}
    for (u, v, w) in edges:
        c = w if w < M else M
        a[(u, v)] = min(a.get((u, v), M), c)
    # B = ident + A: B[l][j] = min(ident, A); every other entry is M.
    special = {}
    for (u, v), c in a.items():
        special.setdefault(v, {})[u] = c
    for j in range(n):
        col = special.setdefault(j, {})
        col[j] = min(col.get(j, M), 0)
    x = [M] * n
    x[s] = 0
    for _ in range(k):
        # Terms x[l] * M for the l whose entry B[l][j] is M, sorted to find the least one
        # outside the special entries of column j.
        plain = sorted((mul(x[l], M), l) for l in range(n))
        nxt = []
        for j in range(n):
            col = special[j]
            best = M
            for (val, l) in plain:
                if l not in col:
                    best = min(best, val)
                    break
            for l, c in col.items():
                best = min(best, mul(x[l], c))
            nxt.append(best)
        x = nxt
    return x


def decode(x):
    return None if x == M else x


def main(path):
    cases = mismatched = enumerated = sat_diff = wrap_diff = entries = 0
    full = full_equal = 0
    counted = counted_dense = 0
    walk_cache = {}
    with open(path) as f:
        for lineno, line in enumerate(f, 1):
            parts = line.split()
            if parts[0] != "case":
                print(f"line {lineno}: not a case", file=sys.stderr)
                return 1
            n, s, k = int(parts[3]), int(parts[4]), int(parts[5])
            edges = [] if parts[6] == "-" else [
                tuple(int(t) for t in e.split(":")) for e in parts[6].split(",")]
            fields = dict(p.split("=", 1) for p in parts[7:])
            cases += 1
            entries += n
            best = recurrence(n, edges, s, k)
            exact = best[k]
            atmost = at_most(best, n)
            if n <= 4 and k <= 4:
                key = (n, tuple(edges), s)
                if key not in walk_cache:
                    walk_cache[key] = enumerate_walks(n, edges, s, 4)
                walks = walk_cache[key][: k + 1]
                if walks != best:
                    print(f"line {lineno}: enumeration and recurrence differ", file=sys.stderr)
                    return 1
                enumerated += 1
            bexact, batmost = bool_rows(n, edges, s, k)
            dist = bfs(n, edges, s)
            sat = words_at_most(n, edges, s, k, sat_mul)
            wrap = words_at_most(n, edges, s, k, wrap_mul)
            sat_diff += sum(1 for x, y in zip(sat, atmost) if decode(x) != y)
            wrap_diff += sum(1 for x, y in zip(wrap, atmost) if decode(x) != y)
            inplace = in_place(n, edges, s, k)
            if k == n - 1:
                full += 1
                full_equal += inplace == atmost
            expected = {
                "exact": row_text(exact), "atmost": row_text(atmost), "coo": row_text(exact),
                "csr": row_text(exact), "jacobi": row_text(atmost), "inplace": row_text(inplace),
                "bexact": "".join(bexact), "batmost": "".join(batmost),
                "bfs": ",".join("-" if d is None else str(d) for d in dist), "check": "1",
                "sat": ",".join(map(str, sat)), "wrap": ",".join(map(str, wrap)),
            }
            m = len(edges)
            small = n <= 4 and k <= 4
            pair = lambda c: f"{c}:{c}"
            expected["counts"] = (f"coo:{pair(m)},csr:{pair(m)},jacobi:{pair(k * m)},"
                                  f"dense:{pair(k * n * n) if small else '-'},"
                                  f"mpow:{pair(k * n ** 3) if small else '-'}")
            counted += 1
            counted_dense += small
            # BFS labels at most k exactly where the at-most-k Boolean row is 1.
            for v in range(n):
                if (dist[v] is not None and dist[v] <= k) != (batmost[v] == "1"):
                    print(f"line {lineno}: BFS and at-most-k row differ at {v}", file=sys.stderr)
                    return 1
            for name, value in expected.items():
                if fields.get(name) != value:
                    mismatched += 1
                    print(f"line {lineno}: field {name}: Lean {fields.get(name)!r}, oracle {value!r}",
                          file=sys.stderr)
    print(f"cases: {cases}")
    print(f"cases enumerated by walks (n <= 4, k <= 4): {enumerated}")
    print(f"mismatched fields: {mismatched}")
    print(f"sat entries decoding to another value than atmost: {sat_diff} of {entries}")
    print(f"wrap entries decoding to another value than atmost: {wrap_diff} of {entries}")
    print(f"inplace equal to atmost at k = n - 1: {full_equal} of {full}")
    print(f"counts compared with the formulas: {counted} cases, dense and matrix-power counts on {counted_dense}")
    return 1 if mismatched else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))

#!/usr/bin/env python3
"""Independent oracle for the vectors of the finite-graphs experiment.

Usage: check_vectors.py VECTORS

Written from PREREGISTRATION.md (sections 3 and 8), not from the Lean code. For every line it
recomputes every field from the edge list alone:

- `d` (raw directed input): validity (every endpoint below n); for a valid input, symmetry as a
  multiset, acceptance as undirected (the same), adjacency, reachability by a queue BFS, the least
  weight of the weighted edges (`-` when none), and the number of walks of 1, 2 and 3 edges by
  enumerating the walks as sequences of edge positions;
- `u` (undirected graph): its directed reading (both directions per edge, one directed loop per
  loop), simplicity (no loop, no repeated pair, no weight), symmetry of the reading, the round
  trip through the reading (edges a <= b back to pairs), adjacency, reachability, walks of 1, 2
  and 3 edges;
- `r` (relabelling): the graph of the line relabelled by the permutation, then as `u`, and also
  that adjacency and reachability are those of the original graph at the relabelled vertices.

Second method: where n <= 4, reachability by BFS must equal "some enumerated walk of at most 3
edges"; elsewhere, an enumerated walk must imply BFS reachability. The summary counts and the
coverage of the exhaustive families (every raw input, every simple graph on 0 to 4 vertices, every
undirected multigraph on 2 vertices with at most 3 edges, every relabelling) are recomputed too.

Prints the counts and one line per mismatch; exit code 1 when there is a mismatch.
"""
import itertools
import sys
from collections import Counter, deque

mismatches = []
fields = 0
second = 0


def compare(lineno, key, lean, oracle):
    global fields
    fields += 1
    if lean != oracle:
        mismatches.append(f"line {lineno}: {key}: lean {lean!r}, oracle {oracle!r}")


def parse_edges(text):
    out = []
    for item in filter(None, text.split(",")):
        u, v, w = item.split(":")
        out.append((int(u), int(v), None if w == "-" else int(w)))
    return out


def bits(f, n):
    return "".join("1" if f(a, b) else "0" for a in range(n) for b in range(n))


def nums(f, n):
    return ",".join(str(f(a, b)) for a in range(n) for b in range(n))


def bfs(n, edges, a):
    seen = {a}
    queue = deque([a])
    while queue:
        u = queue.popleft()
        for (x, y, _) in edges:
            if x == u and y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def walk_counts(n, edges, a, depth):
    """counts[d][b]: sequences of d edge positions forming a walk from a to b."""
    out_edges = {u: [i for i, e in enumerate(edges) if e[0] == u] for u in range(n)}
    counts = [[0] * n for _ in range(depth + 1)]

    def go(u, d):
        counts[d][u] += 1
        if d < depth:
            for i in out_edges[u]:
                go(edges[i][1], d + 1)

    go(a, 0)
    return counts


def directed_fields(n, edges, depth):
    cnt = Counter(edges)
    sym = all(cnt[(u, v, w)] == cnt[(v, u, w)] for (u, v, w) in edges)
    reach = [bfs(n, edges, a) for a in range(n)]
    wc = [walk_counts(n, edges, a, depth) for a in range(n)]
    global second
    for a in range(n):
        for b in range(n):
            by_walk = any(wc[a][d][b] > 0 for d in range(depth + 1))
            second += 1
            if by_walk and b not in reach[a]:
                return None
            if n <= 4 and depth >= 3 and by_walk != (b in reach[a]):
                return None

    def least(a, b):
        ws = [w for (u, v, w) in edges if u == a and v == b and w is not None]
        return str(min(ws)) if ws else "-"

    f = {
        "sym": "1" if sym else "0",
        "adj": bits(lambda a, b: any(u == a and v == b for (u, v, _) in edges), n),
        "reach": bits(lambda a, b: b in reach[a], n),
        "min": ",".join(least(a, b) for a in range(n) for b in range(n)),
    }
    for d in range(1, depth + 1):
        f[f"wc{d}"] = nums(lambda a, b: wc[a][d][b], n)
    return f


def orient(pairs):
    out = []
    for (a, b, w) in pairs:
        out.append((a, b, w))
        if a != b:
            out.append((b, a, w))
    return out


def undirected_fields(n, pairs):
    norm = [(min(a, b), max(a, b), w) for (a, b, w) in pairs]
    simple = (all(a != b and w is None for (a, b, w) in norm)
              and len({(a, b) for (a, b, _) in norm}) == len(norm))
    o = orient(norm)
    f = directed_fields(n, o, 3)
    if f is None:
        return None
    back = Counter(orient([(a, b, w) for (a, b, w) in o if a <= b])) == Counter(o)
    return {"simple": "1" if simple else "0", "osym": f["sym"], "back": "1" if back else "0",
            "uadj": f["adj"], "ureach": f["reach"], "uwc1": f["wc1"], "uwc2": f["wc2"],
            "uwc3": f["wc3"]}


def main(path):
    seen = Counter()
    raw_inputs = Counter()
    simple_sets = Counter()
    umulti = Counter()
    relabels = Counter()
    summary = {}
    lines = 0
    for lineno, line in enumerate(open(path, encoding="utf-8"), 1):
        tok = line.split()
        if tok[0] == "summary":
            summary[tok[1]] = int(tok[2])
            continue
        lines += 1
        kind, family, n = tok[0], tok[1], int(tok[2])
        kv = dict(t.split("=", 1) for t in tok[3:])
        seen[(kind, family)] += 1
        if kind == "d":
            edges = parse_edges(kv["e"])
            valid = all(u < n and v < n for (u, v, _) in edges)
            compare(lineno, "valid", kv["valid"], "1" if valid else "0")
            if family == "raw":
                raw_inputs[(n, tuple(edges))] += 1
            if not valid:
                compare(lineno, "fields of an invalid input", sorted(kv), ["e", "valid"])
                continue
            f = directed_fields(n, edges, 3)
            if f is None:
                mismatches.append(f"line {lineno}: BFS and walk enumeration disagree")
                continue
            f["osym"] = f["sym"]
            for key, value in f.items():
                compare(lineno, key, kv.get(key), value)
        else:
            pairs = parse_edges(kv["e"])
            if kind == "r":
                p = [int(x) for x in kv["perm"].split(",")]
                relabels[(tuple(p), tuple(pairs))] += 1
                g = undirected_fields(n, pairs)
                pairs = [(p[a], p[b], w) for (a, b, w) in pairs]
            elif family == "simple":
                simple_sets[(n, frozenset((a, b) for (a, b, _) in pairs))] += 1
            else:
                umulti[tuple(pairs)] += 1
            f = undirected_fields(n, pairs)
            if f is None:
                mismatches.append(f"line {lineno}: BFS and walk enumeration disagree")
                continue
            for key, value in f.items():
                compare(lineno, key, kv.get(key), value)
            if kind == "r":
                for key in ("uadj", "ureach"):
                    moved = "".join(g[key][a * n + b] for a in range(n) for b in range(n))
                    relabelled = "".join(f[key][p[a] * n + p[b]] for a in range(n) for b in range(n))
                    compare(lineno, key + " invariance", relabelled, moved)

    # Coverage of the exhaustive families.
    es = [(u, v, w) for u in range(3) for v in range(3) for w in (None, 0, 2)]
    expected_raw = Counter((n, tuple(l)) for n in range(3) for k in range(4)
                           for l in itertools.product(es, repeat=k))
    compare(0, "raw inputs, each once", raw_inputs == expected_raw, True)
    expected_simple = Counter()
    for n in range(5):
        ps = [(a, b) for a in range(n) for b in range(a + 1, n)]
        for k in range(len(ps) + 1):
            for s in itertools.combinations(ps, k):
                expected_simple[(n, frozenset(s))] += 1
    compare(0, "simple graphs, each once", simple_sets == expected_simple, True)
    ue = [(a, b, w) for (a, b) in ((0, 0), (0, 1), (1, 1)) for w in (None, 1)]
    expected_um = Counter(tuple(l) for k in range(4) for l in itertools.product(ue, repeat=k))
    compare(0, "undirected multigraphs, each once", umulti == expected_um, True)
    compare(0, "relabellings, each once",
            sorted(relabels.values()) == [1] * 48 and len({p for (p, _) in relabels}) == 6, True)

    counts = {"raw": seen[("d", "raw")],
              "raw-valid": sum(1 for (n, l) in raw_inputs if all(u < n and v < n for (u, v, _) in l)),
              "families": sum(c for (k, fam), c in seen.items() if k == "d" and fam != "raw"),
              "simple": seen[("u", "simple")], "umulti": seen[("u", "umulti")],
              "relabel": seen[("r", "relabel")], "lines": lines}
    for key, value in counts.items():
        compare(0, f"summary {key}", summary.get(key), value)

    print(f"vector lines checked against Python: {lines}")
    print(f"raw inputs: {counts['raw']}, valid: {counts['raw-valid']}")
    print(f"fields compared: {fields}")
    print(f"pairs compared between BFS and walk enumeration: {second}")
    for m in mismatches:
        print(m)
    print(f"mismatches {len(mismatches)}")
    return 1 if mismatches else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__.splitlines()[2], file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))

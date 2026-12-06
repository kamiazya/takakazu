#!/usr/bin/env python3
"""Independent check of the vectors of graph-generators (`lake exe generate vectors`).

Written from PREREGISTRATION.md, section 2, not from the Lean code: weak connectivity by
union-find, acyclicity by Kahn's algorithm, the other properties directly from the edge list.
For every line of the vectors it checks:

  valid      the graph is well-formed, satisfies its family (bounds and every constraint) and
             has the class that Lean printed;
  mutant     the flag `sat` equals whether the graph satisfies the family;
  malformed  the graph is not well-formed;
  enum       the count equals a brute-force enumeration of the small family (every list of at
             most 3 edges over every ordered pair, for 1 to 3 vertices), which also has no
             duplicate;
  shrink     the original and the shrunk graph are in the connected family and are
             counterexamples (the wrong test, directed reachability from 0, disagrees with weak
             connectivity); the size (vertices plus edges) of the shrunk graph plus the steps is
             at most the original's; no candidate of the shrunk graph (one edge removed, or one
             vertex removed with the labels above it moved down) is a counterexample in the
             family;
  summary    the counts equal those recomputed here.

Usage: check_vectors.py VECTORS. Prints the counts and `mismatches N`; exit code 1 if N > 0.
"""
import itertools
import sys


def parse_graph(tokens):
    n, m = int(tokens[0]), int(tokens[1])
    xs = [int(t) for t in tokens[2:2 + 2 * m]]
    edges = [(xs[2 * i], xs[2 * i + 1]) for i in range(m)]
    return (n, edges), tokens[2 + 2 * m:]


def well_formed(g):
    n, edges = g
    return n > 0 and all(0 <= a < n and 0 <= b < n for a, b in edges)


def weakly_connected(g):
    n, edges = g
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    return all(find(v) == find(0) for v in range(n))


def acyclic(g):
    n, edges = g
    indeg = [0] * n
    out = [[] for _ in range(n)]
    for a, b in edges:
        out[a].append(b)
        indeg[b] += 1
    queue = [v for v in range(n) if indeg[v] == 0]
    seen = 0
    while queue:
        v = queue.pop()
        seen += 1
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                queue.append(w)
    return seen == n


def self_loop(g):
    return any(a == b for a, b in g[1])


def repeated(g):
    return len(set(g[1])) != len(g[1])


def isolated(g):
    return all(a != 0 and b != 0 for a, b in g[1])


def bucket(n):
    return 0 if n <= 1 else 1 if n <= 4 else 2 if n <= 16 else 3


def class_of(g):
    return (bucket(g[0]), int(weakly_connected(g)), int(acyclic(g)), int(self_loop(g)),
            int(repeated(g)), int(isolated(g)))


def satisfies(spec, g):
    lo, hi, max_m, cons = spec
    if not well_formed(g):
        return False
    if not (lo <= g[0] <= hi and len(g[1]) <= max_m):
        return False
    props = [weakly_connected(g), acyclic(g), self_loop(g), repeated(g), isolated(g)]
    return all(c == '-' or (c == '1') == p for c, p in zip(cons, props))


def forward_all(g):
    n, edges = g
    reached = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for a, b in edges:
            if a == v and b not in reached:
                reached.add(b)
                stack.append(b)
    return len(reached) == n


def counterexample(g):
    return weakly_connected(g) != forward_all(g)


def candidates(g):
    n, edges = g
    for i in range(len(edges)):
        yield (n, edges[:i] + edges[i + 1:])
    for v in range(n):
        def down(x):
            return x - 1 if x > v else x
        yield (n - 1, [(down(a), down(b)) for a, b in edges if a != v and b != v])


def size(g):
    return g[0] + len(g[1])


def enumerate_small(spec):
    lo, hi, max_m, _ = spec
    found = []
    for n in range(max(lo, 1), hi + 1):
        pairs = [(a, b) for a in range(n) for b in range(n)]
        for k in range(max_m + 1):
            for es in itertools.product(pairs, repeat=k):
                g = (n, list(es))
                if satisfies(spec, g):
                    found.append((n, es))
    assert len(found) == len(set(found)), "the brute force lists a graph twice"
    return len(found)


SMALL = {
    "all": "-----", "connected": "1----", "disconnected": "0----", "acyclic": "-1---",
    "cyclic": "-0---", "self-loop": "--1--", "repeated": "---1-", "isolated": "----1",
    "tree-like": "11---",
}


def main(path):
    specs = {}
    mismatches = []
    valid = []
    by_family = {}
    nothing = 0
    mutants = {}
    malformed = {}
    shrunk = 0
    summary = {}
    for lineno, line in enumerate(open(path), 1):
        t = line.split()
        if not t:
            continue
        kind = t[0]
        if kind == "spec":
            specs[t[1]] = (int(t[2]), int(t[3]), int(t[4]), t[5:10])
        elif kind == "valid":
            name = t[1]
            g, rest = parse_graph(t[4:])
            lean_class = tuple(int(x) for x in rest[1:7])
            if not satisfies(specs[name], g) or class_of(g) != lean_class:
                mismatches.append(lineno)
            valid.append(g)
            by_family.setdefault(name, []).append(g)
        elif kind == "nothing":
            nothing += 1
        elif kind == "mutant":
            g, rest = parse_graph(t[3:])
            sat = satisfies(specs[t[1]], g)
            if int(rest[1]) != int(sat):
                mismatches.append(lineno)
            total, rejected = mutants.get(t[1], (0, 0))
            mutants[t[1]] = (total + 1, rejected + (0 if sat else 1))
        elif kind == "malformed":
            g, _ = parse_graph(t[3:])
            if well_formed(g):
                mismatches.append(lineno)
            malformed[t[1]] = malformed.get(t[1], 0) + 1
        elif kind == "enum":
            spec = (1, 3, 3, list(SMALL[t[1]]))
            if enumerate_small(spec) != int(t[2]):
                mismatches.append(lineno)
        elif kind == "shrink":
            g, rest = parse_graph(t[2:])
            h, rest = parse_graph(rest[1:])
            steps = int(rest[1])
            conn = specs["connected"]
            ok = (satisfies(conn, g) and counterexample(g) and satisfies(conn, h)
                  and counterexample(h) and size(h) + steps <= size(g)
                  and not any(satisfies(conn, c) and counterexample(c) for c in candidates(h)))
            if not ok:
                mismatches.append(lineno)
            shrunk += 1
        elif kind == "summary":
            if t[1] == "mutant":
                summary["mutant " + t[2]] = t[3:]
            elif t[1] == "edge-removals":
                summary[t[1]] = t[2:]
            else:
                summary[t[1]] = t[2]
        else:
            mismatches.append(lineno)

    classes = {class_of(g) for g in valid}
    no_rep = {c[:4] + (0,) + c[5:] for c in classes}
    removals = disconnecting = 0
    for g in by_family.get("connected", []):
        for i in range(len(g[1])):
            removals += 1
            if not weakly_connected((g[0], g[1][:i] + g[1][i + 1:])):
                disconnecting += 1
    class_directed = sum(len(v) for k, v in by_family.items() if k.startswith("class-"))
    expect = {
        "valid": str(len(valid)), "class-directed": str(class_directed),
        "nothing": str(nothing), "unsatisfied": "0",
        "classes-covered": str(len(classes)), "distinct-classes": str(len(classes)),
        "distinct-classes-without-repeated": str(len(no_rep)),
        "malformed": str(sum(malformed.values())), "malformed-accepted": "0",
        "shrunk": str(shrunk),
        "edge-removals": [str(removals), str(disconnecting)],
    }
    for name, (total, rejected) in mutants.items():
        expect["mutant " + name] = [str(total), str(rejected)]
    for key, value in expect.items():
        if summary.get(key) != value:
            print(f"summary {key}: Lean {summary.get(key)}, Python {value}")
            mismatches.append(f"summary {key}")

    print(f"valid graphs: {len(valid)} (class-directed {class_directed}), seeds without a graph: {nothing}")
    print(f"distinct classes of the valid graphs: {len(classes)}, without the repeated-edge dimension: {len(no_rep)}")
    for name, (total, rejected) in sorted(mutants.items()):
        print(f"negative control {name}: {rejected} of {total} graphs outside the family")
    print(f"malformed graphs: {sum(malformed.values())}, rejected: {sum(malformed.values())}")
    print(f"shrunk counterexamples checked: {shrunk}")
    print(f"edge removals from connected graphs: {removals}, disconnecting: {disconnecting}")
    print(f"vector lines checked against Python: {lineno}")
    print(f"mismatches {len(mismatches)}")
    for m in mismatches[:20]:
        print(f"  mismatch at {m}")
    return 1 if mismatches else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))

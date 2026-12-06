"""Check the vectors of `generate vectors` against an independent Python oracle.

Written from PREREGISTRATION.md (sections 3 and 6), not from the Lean code: a breadth-first
search over adjacency lists gives the distances, and hashlib gives the SHA-256 of the binding
encoding (the bytes "BFS1", then the 32-bit little-endian words n, s, m and the two ends of every
edge, in order).

For every honest case: the labels equal the distances of the Python BFS (unreachable = "-"),
the source has parent "-", every other reached vertex has a parent p with an edge (p, v) and
dist[p] + 1 = dist[v], every unreached vertex has parent "-", and the digest equals hashlib's.
For every case: the digest equals the digest of the graph presented exactly when the control is
not other-graph (the structural controls recompute it; other-graph keeps the original).

Usage: python3 check_vectors.py VECTORS_FILE. Exit code 0 if every check passed, 1 otherwise.
"""
import hashlib
import struct
import sys
from collections import deque


def binding_digest(n, s, edges):
    words = [n, s, len(edges)] + [x for e in edges for x in e]
    return hashlib.sha256(b"BFS1" + struct.pack("<%dI" % len(words), *words)).hexdigest()


def distances(n, s, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
    dist = [None] * n
    dist[s] = 0
    queue = deque([s])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if dist[v] is None:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def parse_opt(x):
    return None if x == "-" else int(x)


def read_cases(path):
    with open(path) as f:
        lines = f.read().splitlines()
    if len(lines) % 5 != 0:
        raise ValueError(f"{len(lines)} lines, not a multiple of 5")
    for i in range(0, len(lines), 5):
        head, graph, dist, parent, digest = lines[i:i + 5]
        h = head.split()
        g = [int(x) for x in graph.split()[1:]]
        n, s, m = g[0], g[1], g[2]
        ends = g[3:]
        if h[0] != "case" or len(ends) != 2 * m:
            raise ValueError(f"line {i + 1}: malformed case")
        yield {
            "id": int(h[1]), "family": h[2], "control": h[3],
            "n": n, "s": s, "edges": [(ends[2 * k], ends[2 * k + 1]) for k in range(m)],
            "dist": [parse_opt(x) for x in dist.split()[1:]],
            "parent": [parse_opt(x) for x in parent.split()[1:]],
            "digest": digest.split()[1],
        }


def check_honest(c):
    n, s, edges = c["n"], c["s"], c["edges"]
    if c["dist"] != distances(n, s, edges):
        return "labels differ from the Python BFS"
    edge_set = set(edges)
    for v in range(n):
        p, d = c["parent"][v], c["dist"][v]
        if v == s or d is None:
            if p is not None:
                return f"vertex {v} has a parent"
        elif p is None or (p, v) not in edge_set or c["dist"][p] is None or c["dist"][p] + 1 != d:
            return f"vertex {v}: parent {p} is not an edge one level closer"
    if c["digest"] != binding_digest(n, s, edges):
        return "digest differs from hashlib"
    return None


def main():
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = binding_digest(5, 0, [(0, 1), (0, 2), (1, 3), (2, 3), (3, 3), (1, 3), (4, 0)])
    honest = cases = 0
    for c in read_cases(sys.argv[1]):
        cases += 1
        if c["control"] == "honest":
            why = check_honest(c)
            if why:
                print(f"case {c['id']}: {why}")
                return 1
            honest += 1
        own = c["digest"] == binding_digest(c["n"], c["s"], c["edges"])
        if own == (c["control"] == "other-graph"):
            print(f"case {c['id']} ({c['control']}): digest of the graph presented: {own}")
            return 1
    if honest == 0:
        print("no honest cases", file=sys.stderr)
        return 1
    print(f"binding digest of the example graph: {known}")
    print(f"honest certificates equal to the Python oracle: {honest}")
    print(f"cases whose digest is that of the graph presented exactly when not other-graph: {cases}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent check of the two small universes of PREREGISTRATION.md sections 4 to 6.

Written from the pre-registration only, not from the Lean code: its own Hamming distance, its
own checkers of a witness and of a block cover, and a complete search for the largest feasible
selection (every set of members is covered: a branch is cut only when even taking every
remaining member could not beat the best size found).

Usage:
  exhaustive.py                       print the values; exit 1 unless they match section 5
  exhaustive.py --expect U=K          the same, expecting the largest feasible size K in U
  exhaustive.py --controls            exit 0 only if the bad certificates of C1-C4 are rejected
"""
import sys
import time


def dist(x, y):
    return bin(x ^ y).count("1")


UNIVERSES = {
    "A": (16, lambda x: x not in (0, 15), lambda x, y: x != y and dist(x, y) <= 1),
    "B": (32, lambda x: True, lambda x, y: x != y and dist(x, y) <= 2),
}

# The witnesses and covers written by hand in PREREGISTRATION.md section 5.
WITNESS = {"A": [1, 2, 4, 8, 7, 11, 13, 14], "B": [0, 7, 25, 30]}
COVER = {"A": lambda x: x // 2, "B": lambda x: x // 4}
PREDICTED = {"A": (14, 8), "B": (32, 4)}


def feasible(sel, member, conflict):
    if len(set(sel)) != len(sel):
        return False
    if not all(member(x) for x in sel):
        return False
    return all(not conflict(a, b) for i, a in enumerate(sel) for b in sel[i + 1:])


def cover_valid(n, member, conflict, block):
    return all(
        conflict(x, y)
        for x in range(n) for y in range(n)
        if member(x) and member(y) and x != y and block(x) == block(y)
    )


def largest(n, member, conflict):
    vs = [x for x in range(n) if member(x)]
    best = 0

    def go(i, chosen):
        nonlocal best
        if len(chosen) + (len(vs) - i) <= best:
            return
        if i == len(vs):
            best = len(chosen)
            return
        v = vs[i]
        if all(not conflict(v, c) for c in chosen):
            go(i + 1, chosen + [v])
        go(i + 1, chosen)

    go(0, [])
    return best


def controls():
    n, member, conflict = UNIVERSES["A"]
    bad_witnesses = [[1, 1], [0, 7], [1, 3]]
    rejected = sum(1 for w in bad_witnesses if not feasible(w, member, conflict))
    cover_rejected = not cover_valid(n, member, conflict, lambda x: x // 4)
    print(f"controls: {rejected} of {len(bad_witnesses)} bad witnesses rejected, "
          f"bad cover {'rejected' if cover_rejected else 'accepted'}")
    return rejected == len(bad_witnesses) and cover_rejected


def main(argv):
    if argv == ["--controls"]:
        return 0 if controls() else 1
    expected = {u: k for u, (_, k) in PREDICTED.items()}
    if argv:
        if len(argv) != 2 or argv[0] != "--expect" or "=" not in argv[1]:
            print(__doc__, file=sys.stderr)
            return 2
        u, k = argv[1].split("=", 1)
        expected[u] = int(k)
    ok = True
    start = time.perf_counter()
    for u, (n, member, conflict) in UNIVERSES.items():
        members = sum(1 for x in range(n) if member(x))
        size = largest(n, member, conflict)
        w_ok = feasible(WITNESS[u], member, conflict) and len(WITNESS[u]) <= size
        c_ok = cover_valid(n, member, conflict, COVER[u])
        print(f"{u}: {members} members, largest feasible size {size}, "
              f"witness {'valid' if w_ok else 'invalid'}, cover {'valid' if c_ok else 'invalid'}")
        if members != PREDICTED[u][0] or size != expected[u] or not w_ok or not c_ok:
            print(f"{u}: expected {PREDICTED[u][0]} members and size {expected[u]}", file=sys.stderr)
            ok = False
    print(f"search took {time.perf_counter() - start:.3f} s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

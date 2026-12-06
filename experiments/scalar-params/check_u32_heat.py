"""Check the Lean vectors of the u32 heat step (ScalarParams.U32Heat) against a direct Python
implementation, written from its description (PREREGISTRATION.md, README.md), not from the Lean
model:

    u'[i] = ((p * u[i-1] + q * u[i]) + p * u[i+1]) mod 2^32 >> (s & 31)    for 0 < i < 15

from the old cells u, with the end cells u[0] and u[15] unchanged; p, q and s are u32 parameters.
Python integers are exact, so the sum is reduced modulo 2^32 once, which equals the wrapping
operations in any order.

Usage: python3 check_u32_heat.py VECTORS_FILE. The first line is
"scalar-params u32-heat len 16 sets S states T"; each further line holds the name of the set, p,
q, s, the 16 cells before and the 16 cells after the step, as decimal integers. Exit code 0 if
every check passed, 1 otherwise.
"""
import sys

LEN = 16
MASK = (1 << 32) - 1


def step(p, q, s, u):
    v = list(u)
    for i in range(1, LEN - 1):
        v[i] = ((p * u[i - 1] + q * u[i] + p * u[i + 1]) & MASK) >> (s & 31)
    return v


def main():
    if len(sys.argv) != 2:
        print("usage: check_u32_heat.py VECTORS_FILE", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as fh:
        lines = fh.read().splitlines()
    head = lines[0].split()
    if head[:4] != ["scalar-params", "u32-heat", "len", str(LEN)]:
        print(f"bad header: {lines[0]}", file=sys.stderr)
        return 1
    failures = 0
    sets = []
    for no, line in enumerate(lines[1:], start=2):
        fields = line.split()
        if len(fields) != 4 + 2 * LEN:
            print(f"line {no}: expected {4 + 2 * LEN} fields, got {len(fields)}")
            failures += 1
            continue
        name = fields[0]
        p, q, s = (int(w) for w in fields[1:4])
        u = [int(w) for w in fields[4:4 + LEN]]
        got = [int(w) for w in fields[4 + LEN:]]
        if name not in sets:
            sets.append(name)
        want = step(p, q, s, u)
        bad = [i for i in range(LEN) if got[i] != want[i]]
        if bad:
            i = bad[0]
            print(f"mismatch: line {no}, set {name}, cell {i}: lean {got[i]}, python {want[i]}")
            failures += 1
    count = len(lines) - 1
    if failures:
        print(f"{failures} of {count} vectors failed")
        return 1
    print(f"Lean u32 heat vectors equal to the Python implementation: {count} vectors, "
          f"{len(sets)} parameter sets")
    return 0


if __name__ == "__main__":
    sys.exit(main())

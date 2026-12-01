"""Check the Lean reference vectors of the heat step against a direct Python implementation.

The implementation below is written from the description of the model (README.md), not
from the Lean model or the generated code. One explicit step of the 1-D heat equation on n
u32 cells, with r = p / 2^s:

    u'[i] = (p * u[i-1] + (2^s - 2p) * u[i] + p * u[i+1]) >> s

with + and * modulo 2^32 (the centre weight 2^s - 2p is taken modulo 2^32 too), and the
boundary rule "held" (u[0] and u[n-1] keep their values) or "reflecting" (every cell is
updated, u[-1] = u[0] and u[n] = u[n-1]).

When 2p <= 2^s, it also checks, on every vector whose cells are all below 2^(32 - s), that
every new cell lies between the smallest and the largest old cell (the discrete maximum
principle, proven in Lean as HeatGrid.maxPrinciple; this is a test of the same statement
on these inputs, not a further proof).

Usage: python3 check_vectors.py VECTORS_FILE. The first line is "params n p s boundary";
each further line holds n cells and the n cells after one step, decimal. Exit code 0 if
every check passed, 1 otherwise.
"""
import sys

MASK = 0xFFFFFFFF


def step(u, p, s, boundary):
    n = len(u)
    centre = ((1 << s) - 2 * p) & MASK
    out = []
    for i in range(n):
        if boundary == "held":
            if i == 0 or i == n - 1:
                out.append(u[i])
                continue
            left, right = u[i - 1], u[i + 1]
        else:
            left = u[i - 1] if i > 0 else u[i]
            right = u[i + 1] if i < n - 1 else u[i]
        total = (left * p + u[i] * centre + right * p) & MASK
        out.append(total >> s)
    return out


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    with open(sys.argv[1]) as f:
        lines = f.read().splitlines()
    head = lines[0].split()
    if len(head) != 5 or head[0] != "params" or head[4] not in ("held", "reflecting"):
        print(f"bad header: {lines[0]}")
        return 1
    n, p, s, boundary = int(head[1]), int(head[2]), int(head[3]), head[4]
    # A hand-computed value: 8 cells, p = 64, s = 8, held ends, a single cell of 256 at
    # cell 3 spreads as 64, 128, 64.
    if step([0, 0, 0, 256, 0, 0, 0, 0], 64, 8, "held") != [0, 0, 64, 128, 64, 0, 0, 0]:
        print("known value failed")
        return 1
    count = in_range = 0
    for k, line in enumerate(lines[1:], 2):
        words = [int(x) for x in line.split()]
        if len(words) != 2 * n:
            print(f"line {k}: expected {2 * n} fields")
            return 1
        u, want = words[:n], words[n:]
        got = step(u, p, s, boundary)
        if got != want:
            print(f"line {k}: {u}: Lean reference {want}, Python {got}")
            return 1
        if 2 * p <= (1 << s) and max(u) < (1 << (32 - s)):
            in_range += 1
            if not all(min(u) <= x <= max(u) for x in got):
                print(f"line {k}: {u}: maximum principle fails: {got}")
                return 1
        count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation ({boundary}): {count}; "
          f"maximum principle held on the {in_range} with every cell below 2^(32 - s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

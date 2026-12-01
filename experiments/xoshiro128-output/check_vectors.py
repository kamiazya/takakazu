"""Check the Lean reference vectors against a direct Python implementation.

The implementation below is written from the output functions of the reference C code of
xoshiro128++ and xoshiro128** by Blackman and Vigna (result = rotl(s[0] + s[3], 7) + s[0]
and result = rotl(s[1] * 5, 7) * 9 on uint32_t, with rotl(x, k) = (x << k) | (x >> (32 - k))),
not from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "a b plusplus(a, b) starstar(a)",
decimal). Exit code 0 if every check passed, 1 otherwise.
"""
import sys

MASK = 0xFFFFFFFF


def rotl(x: int, k: int) -> int:
    return ((x << k) | (x >> (32 - k))) & MASK


def plus_plus(s0: int, s3: int) -> int:
    return (rotl((s0 + s3) & MASK, 7) + s0) & MASK


def star_star(s1: int) -> int:
    return (rotl((s1 * 5) & MASK, 7) * 9) & MASK


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [(plus_plus(1, 4), 0x281), (star_star(2), 0x2D00),
             (plus_plus(0x9E3779B9, 0x7F4A7C15), 0x5F3260C7), (star_star(0x9E3779B9), 0xE032C2E3)]
    for got, want in known:
        if got != want:
            print(f"known value: got {got:#010x}, expected {want:#010x}")
            return 1
    print("known values: ++ (1, 4) -> 0x281, ** 2 -> 0x2d00, "
          "++ (0x9e3779b9, 0x7f4a7c15) -> 0x5f3260c7, ** 0x9e3779b9 -> 0xe032c2e3")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            a, b, ref_pp, ref_ss = (int(x) for x in line.split())
            pp, ss = plus_plus(a, b), star_star(a)
            if (ref_pp, ref_ss) != (pp, ss):
                print(f"line {n}: {a} {b}: Lean reference {ref_pp} {ref_ss}, Python {pp} {ss}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

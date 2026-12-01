"""Check the Lean reference vectors against a direct Python implementation.

The implementation below is written from the state update of the reference C code of
xoshiro128++ and xoshiro128** by Blackman and Vigna (on uint32_t, with
rotl(x, k) = (x << k) | (x >> (32 - k))):

    const uint32_t t = s[1] << 9;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 11);

not from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "s0 s1 s2 s3 n0 n1 n2 n3", decimal: a state
and the next state). Exit code 0 if every check passed, 1 otherwise.
"""
import sys

MASK = 0xFFFFFFFF


def rotl(x: int, k: int) -> int:
    return ((x << k) | (x >> (32 - k))) & MASK


def update(state):
    s = list(state)
    t = (s[1] << 9) & MASK
    s[2] ^= s[0]
    s[3] ^= s[1]
    s[1] ^= s[2]
    s[0] ^= s[3]
    s[2] ^= t
    s[3] = rotl(s[3], 11)
    return s


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [([1, 2, 3, 4], [7, 0, 0x402, 0x3000]),
             ([0x9E3779B9, 0x7F4A7C15, 0xF39CC060, 0x5CED2A14],
              [0xBD902FB8, 0x12E1C5CC, 0xF95393D9, 0x3AB0091D]),
             ([MASK] * 4, [MASK, MASK, 0xFFFFFE00, 0])]
    for state, want in known:
        got = update(state)
        if got != want:
            print(f"known value: {state}: got {got}, expected {want}")
            return 1
    print("known values: {1, 2, 3, 4} -> {7, 0, 0x402, 0x3000}, and two more")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            words = [int(x) for x in line.split()]
            if len(words) != 8:
                print(f"line {n}: expected 8 fields")
                return 1
            if update(words[:4]) != words[4:]:
                print(f"line {n}: {words[:4]}: Lean reference {words[4:]}, Python {update(words[:4])}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

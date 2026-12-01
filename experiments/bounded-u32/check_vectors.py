"""Check the Lean reference vectors against a direct Python implementation.

The implementation below is written from arc4random_uniform of OpenBSD
(lib/libc/crypt/arc4random_uniform.c), on uint32_t:

    if (upper_bound < 2)
            return 0;
    min = -upper_bound % upper_bound;
    for (;;) {
            r = arc4random();
            if (r >= min)
                    break;
    }
    return r % upper_bound;

one iteration of the loop for a given candidate r: the words [value, accepted], with
[r % upper_bound, 0] when the loop draws again. It is not written from the Lean model or the
generated code. It also checks the reason for the rejection on a 16-bit version of the same
try: for a few bounds, every value below the bound is accepted equally often over all 2^16
candidates (the 32-bit statement is proven in Lean, BoundedU32.count_accepted).

Usage: python3 check_vectors.py VECTORS_FILE (lines "r bound value accepted", decimal).
Exit code 0 if every check passed, 1 otherwise.
"""
import sys

MASK = 0xFFFFFFFF


def try_words(r: int, upper_bound: int, bits: int = 32):
    mask = (1 << bits) - 1
    if upper_bound < 2:
        return [0, 1]
    minimum = (-upper_bound & mask) % upper_bound
    return [r % upper_bound, 1 if r >= minimum else 0]


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [((12345, 0), [0, 1]), ((12345, 1), [0, 1]), ((0, 3), [0, 0]), ((1, 3), [1, 1]),
             ((MASK, 3), [0, 1]), ((0x7FFFFFFE, 0x80000001), [0x7FFFFFFE, 0]),
             ((0x7FFFFFFF, 0x80000001), [0x7FFFFFFF, 1]),
             ((MASK, 0x80000001), [0x7FFFFFFE, 1])]
    for (r, b), want in known:
        got = try_words(r, b)
        if got != want:
            print(f"known value: ({r}, {b}): got {got}, expected {want}")
            return 1
    print(f"known values: (1, 3) -> [1, 1], (0, 3) -> [0, 0], and {len(known) - 2} more")
    for b in (3, 6, 7, 10):
        counts = [0] * b
        for r in range(1 << 16):
            value, accepted = try_words(r, b, 16)
            if accepted:
                counts[value] += 1
        if len(set(counts)) != 1 or counts[0] != (1 << 16) // b:
            print(f"16-bit try, bound {b}: accepted counts per value {counts}")
            return 1
    print("16-bit try, bounds 3, 6, 7 and 10: every value accepted 2^16 // bound times")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            words = [int(x) for x in line.split()]
            if len(words) != 4:
                print(f"line {n}: expected 4 fields")
                return 1
            if try_words(words[0], words[1]) != words[2:]:
                print(f"line {n}: {words[:2]}: Lean reference {words[2:]}, Python {try_words(words[0], words[1])}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

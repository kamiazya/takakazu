"""Check the Lean reference vectors against a direct Python implementation.

The implementation below compares the bytes one at a time: byte i of a word is bits 8i to
8i + 7 (little-endian), and bit i of the mask is set exactly when byte i equals the low byte
of c. It is written from that description, not from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "w c mask", decimal). Checks the known
values, every vector, and that the vectors give every 4-bit mask for every byte value.
Exit code 0 if every check passed, 1 otherwise.
"""
import sys


def match_mask(w: int, c: int) -> int:
    b = c & 0xFF
    return sum(1 << i for i in range(4) if (w >> (8 * i)) & 0xFF == b)


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [(0x64636261, 0x61, 0b0001), (0x61626161, 0x61, 0b1011), (0, 0, 0b1111),
             (0x00000100, 0x01, 0b0010), (0x80808080, 0, 0b0000)]
    for w, c, want in known:
        if match_mask(w, c) != want:
            print(f"known value {w:#010x} {c:#x}: got {match_mask(w, c):#06b}, expected {want:#06b}")
            return 1
    print(f"known values: {len(known)}")
    count = 0
    seen = set()
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 3 or any(not 0 <= x < 1 << 32 for x in fields):
                print(f"line {n}: expected three u32 fields")
                return 1
            w, c, mask = fields
            if mask != match_mask(w, c):
                print(f"line {n}: {w:#010x} {c:#x}: Lean reference {mask}, Python {match_mask(w, c)}")
                return 1
            seen.add((c & 0xFF, mask))
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    if len(seen) != 256 * 16:
        print(f"the vectors give {len(seen)} of the 4096 pairs of a byte value and a mask")
        return 1
    print("every 4-bit mask occurs for every byte value")
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

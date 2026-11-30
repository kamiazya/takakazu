"""Check the Lean reference vectors against a direct Python implementation.

The implementation below is written from the definition (xorshift32 with shifts 13, 17, 5;
bit 31 - k of the chip word is the most significant bit of the (k + 1)-th state), not
from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "seed chip state32", decimal). Exit
code 0 if every check passed, 1 otherwise.
"""
import sys

MASK = 0xFFFFFFFF


def step(x: int) -> int:
    x ^= (x << 13) & MASK
    x ^= x >> 17
    x ^= (x << 5) & MASK
    return x


def chip_word(seed: int) -> tuple[int, int]:
    x, word = seed, 0
    for k in range(32):
        x = step(x)
        word |= (x >> 31) << (31 - k)
    return word, x


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [(0xD5976A94, 0x5B8EE2C9, 0xB66351FB), (0xB66351FB, 0x41648457, None)]
    for seed, want_chip, want_state in known:
        chip, state = chip_word(seed)
        if chip != want_chip or (want_state is not None and state != want_state):
            print(f"known vector: seed {seed:#010x}: chip {chip:#010x}, state {state:#010x}")
            return 1
    print("known vectors: 0xd5976a94 -> 0x5b8ee2c9, 0xb66351fb; 0xb66351fb -> 0x41648457")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            seed, ref_chip, ref_state = (int(x) for x in line.split())
            chip, state = chip_word(seed)
            if (ref_chip, ref_state) != (chip, state):
                print(f"line {n}: seed {seed}: Lean reference {ref_chip} {ref_state}, Python {chip} {state}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Check the Lean reference vectors against a direct Python implementation.

The implementation below walks the bits one at a time, from bit 0: the state starts set
exactly when the state word s is not zero, each bit of the mask q flips it, and bit i of the
result is the state after bit i. The outgoing state is the state after the last bit, as the
word 0 or 1. It is written from that description, not from the Lean model or the generated
code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "q_hi q_lo s m_hi m_lo c m32 c32",
decimal: the 64-bit result on the mask q_hi:q_lo, then the 32-bit result on q_lo). Checks the
known values, every vector, and that the vectors include every mask of one bit from the states
0 and 1, each state word 0, 1 and another, and outgoing states 0 and 1 at both widths.
Exit code 0 if every check passed, 1 otherwise.
"""
import sys


def prefix_xor(q: int, s: int, width: int) -> tuple[int, int]:
    state = 1 if s != 0 else 0
    mask = 0
    for i in range(width):
        state ^= (q >> i) & 1
        mask |= state << i
    return mask, state


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [(0b10010, 0, 8, 0b00001110, 0), (0b00110, 0, 8, 0b00000010, 0), (0, 0, 8, 0, 0),
             (0, 1, 8, 0xFF, 1), (0x80000000, 0, 32, 0x80000000, 1),
             (0xFFFFFFFF, 0, 32, 0x55555555, 0), (0xFFFFFFFF, 1, 32, 0xAAAAAAAA, 1)]
    for q, s, width, mask, state in known:
        if prefix_xor(q, s, width) != (mask, state):
            print(f"known value {q:#x} {s} ({width} bits): got {prefix_xor(q, s, width)}")
            return 1
    print(f"known values: {len(known)}")
    count = 0
    singles = set()
    states = set()
    outs = set()
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 8 or any(not 0 <= x < 1 << 32 for x in fields):
                print(f"line {n}: expected eight u32 fields")
                return 1
            q_hi, q_lo, s, m_hi, m_lo, c, m32, c32 = fields
            q = (q_hi << 32) | q_lo
            mask, state = prefix_xor(q, s, 64)
            if ((m_hi << 32) | m_lo, c) != (mask, state):
                print(f"line {n}: {q:#018x} {s}: Lean reference {m_hi} {m_lo} {c}, Python {mask} {state}")
                return 1
            if (m32, c32) != prefix_xor(q_lo, s, 32):
                print(f"line {n}: {q_lo:#010x} {s}: Lean reference {m32} {c32}, Python {prefix_xor(q_lo, s, 32)}")
                return 1
            if q != 0 and q & (q - 1) == 0 and s in (0, 1):
                singles.add((q.bit_length() - 1, s))
            states.add(s if s in (0, 1) else 2)
            outs.add((c, c32))
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    if len(singles) != 128 or states != {0, 1, 2} or outs != {(0, 0), (0, 1), (1, 0), (1, 1)}:
        print(f"coverage: {len(singles)} of 128 single bits with state 0 or 1, state words {sorted(states)}, outgoing states {sorted(outs)}")
        return 1
    print("every mask of one bit from the states 0 and 1, state words 0, 1 and other, every pair of outgoing states")
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

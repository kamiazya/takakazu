"""Check the Lean reference vectors against a direct Python implementation.

The implementation below walks the positions one at a time, from position 0, under the toggle
rule: the state starts inside quotes exactly when the state word s is not zero; at each
position, a quote flips the state, and then a separator or a line break is structural when the
state is outside quotes. The outgoing state is the state after the last position, as the word
0 or 1. It is written from that description, not from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines of 15 decimal u32 fields "q_hi q_lo sep_hi
sep_lo nl_hi nl_lo s", then the reference on the 32 positions of the lower words "sep nl c",
then the reference on all 64 positions "sep_hi sep_lo nl_hi nl_lo c"). Checks the known values,
every vector, and that the vectors include both outgoing states at both widths, the state words
0, 1 and others, masks whose classes are disjoint and masks whose classes overlap, and a quoted
region that crosses from the lower block into the upper one.
Exit code 0 if every check passed, 1 otherwise.
"""
import sys


def scan(q: int, sep: int, nl: int, s: int, width: int) -> tuple[int, int, int]:
    inside = 1 if s != 0 else 0
    out_sep = out_nl = 0
    for i in range(width):
        if (q >> i) & 1:
            inside ^= 1
        if not inside:
            out_sep |= ((sep >> i) & 1) << i
            out_nl |= ((nl >> i) & 1) << i
    return out_sep, out_nl, inside


def masks(text: bytes) -> tuple[int, int, int]:
    q = sep = nl = 0
    for i, b in enumerate(text):
        q |= (b == ord('"')) << i
        sep |= (b == ord(',')) << i
        nl |= (b == ord('\n')) << i
    return q, sep, nl


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    # The known values of BlockScan.reference_vectors and of BlockScan.Rfc4180: text, incoming
    # state, structural separators, line breaks, outgoing state.
    known = [(b'a,b\n', 0, 0b0010, 0b1000, 0), (b'"a,b",c', 0, 0b0100000, 0, 0),
             (b'"a\nb"\n', 0, 0, 0b100000, 0), (b'a,b"c,', 1, 0b100000, 0, 0),
             (b'"a""b",c\n', 0, 0b001000000, 0b100000000, 0), (b'"",x', 0, 0b0100, 0, 0),
             (b'a"b,c\nd"', 0, 0, 0, 0), (b'"a"b,c', 0, 0b010000, 0, 0), (b'"a,b\n', 0, 0, 0, 1)]
    for text, s, want_sep, want_nl, want_c in known:
        got = scan(*masks(text), s, len(text))
        if got != (want_sep, want_nl, want_c):
            print(f"known value {text!r} from {s}: got {got}")
            return 1
    print(f"known values: {len(known)}")
    count = 0
    outs = set()
    states = set()
    disjoint = overlapping = crossing = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 15 or any(not 0 <= x < 1 << 32 for x in fields):
                print(f"line {n}: expected fifteen u32 fields")
                return 1
            q_hi, q_lo, sep_hi, sep_lo, nl_hi, nl_lo, s = fields[:7]
            q, sep, nl = (q_hi << 32) | q_lo, (sep_hi << 32) | sep_lo, (nl_hi << 32) | nl_lo
            if tuple(fields[7:10]) != scan(q_lo, sep_lo, nl_lo, s, 32):
                print(f"line {n}: 32 positions: Lean reference {fields[7:10]}, Python {scan(q_lo, sep_lo, nl_lo, s, 32)}")
                return 1
            m_sep, m_nl, c = scan(q, sep, nl, s, 64)
            want = [m_sep >> 32, m_sep & 0xFFFFFFFF, m_nl >> 32, m_nl & 0xFFFFFFFF, c]
            if fields[10:] != want:
                print(f"line {n}: 64 positions: Lean reference {fields[10:]}, Python {want}")
                return 1
            outs.add((fields[9], c))
            states.add(s if s in (0, 1) else 2)
            if q & sep or q & nl or sep & nl:
                overlapping += 1
            elif q | sep | nl:
                disjoint += 1
            # A quoted region open at the end of the lower block, with a separator or line break
            # in the upper block before the next quote.
            if fields[9] == 1 and (sep_hi | nl_hi) & ((q_hi & -q_hi) - 1 if q_hi else 0xFFFFFFFF):
                crossing += 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    if outs != {(0, 0), (0, 1), (1, 0), (1, 1)} or states != {0, 1, 2} or not (disjoint and overlapping and crossing):
        print(f"coverage: outgoing states {sorted(outs)}, state words {sorted(states)}, "
              f"{disjoint} disjoint, {overlapping} overlapping, {crossing} crossing")
        return 1
    print(f"every pair of outgoing states, state words 0, 1 and other, {disjoint} inputs with disjoint "
          f"classes, {overlapping} with overlapping classes, {crossing} with a quoted region across the blocks")
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

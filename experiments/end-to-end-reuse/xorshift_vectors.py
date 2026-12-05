"""Turn the oracle file of integer-prng into the vectors of the conformance runner, after
checking each line against xorshift32 computed here.

The oracle file (`lake exe generate oracle` of experiments/integer-prng) has comment lines that
start with `#` (among them `# boundary N` and `# random N`) and lines `input expected` in
hexadecimal, `expected` being `IntegerPrng.step input` in Lean. The xorshift32 step here is
written from Marsaglia, "Xorshift RNGs" (2003), shifts (13, 17, 5) on 32-bit words, not from the
Lean model.

Usage: python3 xorshift_vectors.py ORACLE_FILE VECTORS_FILE. Writes `input expected` in decimal,
one line per case, and prints `Lean reference vectors equal to xorshift32 in Python: N`. Exit
code 0 if every line agrees and the counts of the header add up, 1 otherwise.
"""
import sys

M = 0xFFFFFFFF


def xorshift32(x):
    x ^= (x << 13) & M
    x ^= x >> 17
    x ^= (x << 5) & M
    return x


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 1
    header, out = {}, []
    for n, line in enumerate(open(argv[1], encoding="ascii"), 1):
        line = line.strip()
        if line.startswith("#"):
            parts = line[1:].split()
            if len(parts) == 2 and parts[0] in ("boundary", "random"):
                header[parts[0]] = int(parts[1])
            continue
        x, want = (int(t, 16) for t in line.split())
        if xorshift32(x) != want:
            print(f"line {n}: input {x:#010x}: Lean {want:#010x}, Python {xorshift32(x):#010x}")
            return 1
        out.append(f"{x} {want}")
    if not out or set(header) != {"boundary", "random"} or sum(header.values()) != len(out):
        print(f"header {header} does not count the {len(out)} lines", file=sys.stderr)
        return 1
    with open(argv[2], "w", encoding="ascii") as f:
        f.write("\n".join(out) + "\n")
    print(f"Lean reference vectors equal to xorshift32 in Python: {len(out)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

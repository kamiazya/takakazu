"""Check the Lean reference vectors against a direct Python implementation.

The implementation below is written from next() of the reference C code of SplitMix64 by
Sebastiano Vigna (https://prng.di.unimi.it/splitmix.c, public domain), on uint64_t:

    uint64_t z = (x += 0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
    return z ^ (z >> 31);

not from the Lean model or the generated code.

Usage: python3 check_vectors.py VECTORS_FILE (lines "s_hi s_lo x_hi x_lo z_hi z_lo", decimal:
the halves of a state, of the next state and of the output). Exit code 0 if every check passed,
1 otherwise.
"""
import sys

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1


def next_state(x: int):
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return x, z ^ (z >> 31)


def outputs(x: int, n: int):
    out = []
    for _ in range(n):
        x, z = next_state(x)
        out.append(z)
    return out


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    known = [(1234567, [6457827717110365317, 3203168211198807973, 9817491932198370423,
                        4593380528125082431, 16408922859458223821]),
             (0, [0xE220A8397B1DCDAF, 0x6E789E6AA1B965F4, 0x06C45D188009454F]),
             (MASK64, [0xE4D971771B652C20, 0xE99FF867DBF682C9])]
    for seed, want in known:
        got = outputs(seed, len(want))
        if got != want:
            print(f"known values from {seed}: got {got}, expected {want}")
            return 1
    print("known values: five outputs from 1234567, three from 0 and two from 2^64 - 1")
    count = 0
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            w = [int(x) for x in line.split()]
            if len(w) != 6:
                print(f"line {n}: expected 6 fields")
                return 1
            x, z = next_state((w[0] << 32) | w[1])
            want = [x >> 32, x & MASK32, z >> 32, z & MASK32]
            if w[2:] != want:
                print(f"line {n}: {w[:2]}: Lean reference {w[2:]}, Python {want}")
                return 1
            count += 1
    if count == 0:
        print("no vectors", file=sys.stderr)
        return 1
    print(f"Lean reference vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Check the vectors of the tiled pattern against a direct Python implementation.

The implementation below follows the description of the model, one byte at a time, not the
Lean model or the generated code: byte j of word w is the byte at offset b = 4w + j (modulo
2^32) of an image of `channels` bytes per pixel and `width` pixels per row; its pixel is
b // channels, at column x = pixel % width and row y = pixel // width; the pattern cell is
k = (x // scale) % 8 + 8 * ((y // scale) % 8), and bit k of the 8x8 pattern is bit 31 - k of g0
for k < 32 and bit 63 - k of g1 otherwise. Where the bit is set, the byte v becomes
min(v + a, 255), elsewhere max(v - a, 0), with a = amp % 256. A divisor of 0 is read as 1.

Usage: python3 check_vectors.py VECTORS_FILE (lines "g0 g1 w channels width scale amp word
result", decimal). Checks the known values, every vector, and that the vectors cover what the
model distinguishes: both values of the pattern bit in each half of the pattern, a byte raised
to 255 and lowered to 0 by saturation, each zero divisor, an amplitude of 256 or more, and an
offset that wraps modulo 2^32. Exit code 0 if every check passed, 1 otherwise.
"""
import sys

M32 = (1 << 32) - 1


def cells(g0, g1, w, channels, width, scale):
    """The pattern cell and bit of each of the four bytes."""
    out = []
    for j in range(4):
        b = (4 * w + j) & M32
        pixel = b // (channels or 1)
        x, y = pixel % (width or 1), pixel // (width or 1)
        k = (x // (scale or 1)) % 8 + 8 * ((y // (scale or 1)) % 8)
        bit = (g0 >> (31 - k)) & 1 if k < 32 else (g1 >> (63 - k)) & 1
        out.append((k, bit))
    return out


def tile_word(g0, g1, w, channels, width, scale, amp, word):
    a = amp % 256
    result = 0
    for j, (_, bit) in enumerate(cells(g0, g1, w, channels, width, scale)):
        v = (word >> (8 * j)) & 0xFF
        nv = min(v + a, 255) if bit else max(v - a, 0)
        result |= nv << (8 * j)
    return result


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_vectors.py VECTORS_FILE", file=sys.stderr)
        return 1
    # Checkerboard 0xAA55AA55 on an RGBA image 16 pixels wide: word 0 is pixel 0, cell 0, bit 31
    # of g0 (set), so every byte is raised by 16; at scale 2 word 1 is pixel 1, still cell 0, and
    # the bytes 0x0E, 0xF0, 0x01, 0xFF become 0x2E, 0xFF (saturated), 0x21, 0xFF.
    known = [((0xAA55AA55, 0xAA55AA55, 0, 4, 16, 1, 16, 0x80808080), 0x90909090),
             ((0xAA55AA55, 0xAA55AA55, 1, 4, 16, 2, 0x20, 0xFF01F00E), 0xFF21FF2E),
             ((0xFFFFFFFF, 0, 10, 1, 8, 1, 255, 0x01020304), 0)]
    for args, want in known:
        if tile_word(*args) != want:
            print(f"known value {args}: got {tile_word(*args):#010x}, expected {want:#010x}")
            return 1
    print(f"known values: {len(known)}")
    count = 0
    seen = set()
    with open(sys.argv[1]) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 9 or any(not 0 <= x <= M32 for x in fields):
                print(f"line {n}: expected nine u32 fields")
                return 1
            args, got = fields[:8], fields[8]
            want = tile_word(*args)
            if got != want:
                print(f"line {n}: {args}: vector {got:#010x}, Python {want:#010x}")
                return 1
            g0, g1, w, channels, width, scale, amp, word = args
            for j, (k, bit) in enumerate(cells(g0, g1, w, channels, width, scale)):
                seen.add(("half", k >= 32, bit))
                v = (word >> (8 * j)) & 0xFF
                if bit and v + amp % 256 > 255:
                    seen.add("saturated at 255")
                if not bit and v < amp % 256:
                    seen.add("saturated at 0")
            for name, d in (("channels", channels), ("width", width), ("scale", scale)):
                if d == 0:
                    seen.add(f"{name} 0")
            if amp >= 256:
                seen.add("amp 256 or more")
            if 4 * w + 3 > M32:
                seen.add("offset wraps")
            count += 1
    wanted = {("half", h, b) for h in (False, True) for b in (0, 1)} | {
        "saturated at 255", "saturated at 0", "channels 0", "width 0", "scale 0",
        "amp 256 or more", "offset wraps"}
    if wanted - seen:
        print(f"the vectors do not cover: {sorted(map(str, wanted - seen))}")
        return 1
    print("the vectors cover both bit values in both halves of the pattern, both saturations, "
          "each zero divisor, an amplitude of 256 or more and a wrapping offset")
    print(f"Lean vectors equal to the Python implementation: {count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

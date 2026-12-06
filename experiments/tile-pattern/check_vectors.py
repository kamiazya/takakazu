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

python3 check_vectors.py --masked VECTORS_FILE (lines "g0 g1 w channels mask width scale amp
word result") checks the vectors of tile_pattern_masked_word the same way: a byte moves as
above only if its channel c = b % channels (0 read as 1) satisfies c < 32 and bit c of mask is
set, and is left unchanged otherwise. The vectors must cover a moved byte and a byte kept by a
clear mask bit, a byte of a channel of 32 or more both with the mask all ones and with bit
c & 31 of the mask set, 0, 3, 4, 5 and more than 32 channels, scale 0, 1 and larger, amp 0,
255 and 256 or more, both saturations of a moved byte and both pattern bits in both halves.
As negative controls, a variant that ignores the mask and a variant that reads bit c & 31
without the guard c < 32 must each differ from the vectors on at least one line.

python3 check_vectors.py --pixel VECTORS_FILE (lines "g0 g1 x y mask scale amp pixel result")
checks the vectors of tile_pattern_masked_pixel: the bytes (lanes) j = 0..3 of pixel,
little-endian, are the channels 0..3 of the pixel at column x and row y; every lane uses the
pattern bit of cell k = (x // scale) % 8 + 8 * ((y // scale) % 8) (0 read as 1); lane j moves as
above if bit j of mask is set and is left unchanged otherwise. The vectors must cover x and y on
both sides of a cell boundary (x % scale equal to scale - 1, and to 0 with x >= scale, for a scale
of 2 or more; the same for y), scale 0, 1 and 1000 or more, the masks 0, 0b100, 0b111 and 0b1111,
amp 0 and 255, both saturations of a moved lane and both pattern bits in both halves. As negative
controls, a variant that swaps x and y and a variant that ignores the scale must each differ from
the vectors on at least one line.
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


def selected(mask, c):
    """Whether the bytes of channel c move."""
    return c < 32 and (mask >> c) & 1 == 1


def masked_word(g0, g1, w, channels, mask, width, scale, amp, word, on=selected):
    """tile_pattern_masked_word; `on` decides from the mask and the channel whether a byte
    moves (the negative controls replace it)."""
    moved = tile_word(g0, g1, w, channels, width, scale, amp, word)
    result = 0
    for j in range(4):
        c = ((4 * w + j) & M32) % (channels or 1)
        src = moved if on(mask, c) else word
        result |= ((src >> (8 * j)) & 0xFF) << (8 * j)
    return result


def check_masked(path) -> int:
    # RGBA, mask 0b0101: channels 0 and 2 of pixel 0 move (cell 0, bit set: raised by 16),
    # channels 1 and 3 keep 0x80. Channels 33, word 8: offsets 32 to 35 are channel 32 of pixel
    # 0 (never selected) and channels 0 to 2 of pixel 1; mask 1 selects channel 0 only.
    known = [((0xAA55AA55, 0xAA55AA55, 0, 4, 0b0101, 16, 1, 16, 0x80808080), 0x80908090),
             ((0xFFFFFFFF, 0xFFFFFFFF, 8, 33, 1, 8, 1, 9, 0x10101010), 0x10101910),
             ((0x12345678, 0x9ABCDEF0, 7, 4, 0, 8, 1, 7, 0xDEADBEEF), 0xDEADBEEF)]
    for args, want in known:
        if masked_word(*args) != want:
            print(f"known value {args}: got {masked_word(*args):#010x}, expected {want:#010x}")
            return 1
    print(f"known values: {len(known)}")
    ignore = lambda mask, c: True  # noqa: E731
    unguarded = lambda mask, c: (mask >> (c & 31)) & 1 == 1  # noqa: E731
    count = differ_ignore = differ_unguarded = 0
    seen = set()
    with open(path) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 10 or any(not 0 <= x <= M32 for x in fields):
                print(f"line {n}: expected ten u32 fields")
                return 1
            args, got = fields[:9], fields[9]
            want = masked_word(*args)
            if got != want:
                print(f"line {n}: {args}: vector {got:#010x}, Python {want:#010x}")
                return 1
            differ_ignore += masked_word(*args, on=ignore) != got
            differ_unguarded += masked_word(*args, on=unguarded) != got
            g0, g1, w, channels, mask, width, scale, amp, word = args
            a = amp % 256
            for j, (k, bit) in enumerate(cells(g0, g1, w, channels, width, scale)):
                c = ((4 * w + j) & M32) % (channels or 1)
                v = (word >> (8 * j)) & 0xFF
                if c < 32 and not selected(mask, c):
                    seen.add("mask bit clear")
                if c >= 32 and mask == M32:
                    seen.add("channel 32 or more, mask all ones")
                if c >= 32 and (mask >> (c & 31)) & 1:
                    seen.add("channel 32 or more, bit c & 31 set")
                if selected(mask, c):
                    seen.add("mask bit set")
                    seen.add(("half", k >= 32, bit))
                    if bit and v + a > 255:
                        seen.add("saturated at 255")
                    if not bit and v < a:
                        seen.add("saturated at 0")
            for ch in (0, 3, 4, 5):
                if channels == ch:
                    seen.add(f"channels {ch}")
            if channels > 32:
                seen.add("channels more than 32")
            seen.add(f"scale {min(scale, 2)}")
            if amp == 0:
                seen.add("amp 0")
            if amp == 255:
                seen.add("amp 255")
            if amp >= 256:
                seen.add("amp 256 or more")
            count += 1
    wanted = {("half", h, b) for h in (False, True) for b in (0, 1)} | {
        "mask bit clear", "mask bit set", "channel 32 or more, mask all ones",
        "channel 32 or more, bit c & 31 set", "channels 0", "channels 3", "channels 4",
        "channels 5", "channels more than 32", "scale 0", "scale 1", "scale 2", "amp 0",
        "amp 255", "amp 256 or more", "saturated at 255", "saturated at 0"}
    if wanted - seen:
        print(f"the vectors do not cover: {sorted(map(str, wanted - seen))}")
        return 1
    print("the vectors cover a set and a clear mask bit, channels of 32 or more with the mask all "
          "ones and with bit c & 31 set, 0, 3, 4, 5 and more than 32 channels, scale 0, 1 and "
          "larger, amp 0, 255 and 256 or more, both saturations and both pattern bits in both "
          "halves")
    if differ_ignore == 0 or differ_unguarded == 0:
        print(f"negative control: the variant that ignores the mask differs on {differ_ignore} "
              f"lines and the variant without the guard c < 32 on {differ_unguarded}; each must "
              "differ on at least one")
        return 1
    print(f"negative controls: the variant that ignores the mask differs from the vectors on "
          f"{differ_ignore} lines, the variant without the guard c < 32 on {differ_unguarded}")
    print(f"Lean masked vectors equal to the Python implementation: {count}")
    return 0


def pattern_bit(g0, g1, k):
    return (g0 >> (31 - k)) & 1 if k < 32 else (g1 >> (63 - k)) & 1


def pixel_word(g0, g1, x, y, mask, scale, amp, pixel, cell=None):
    """tile_pattern_masked_pixel; `cell` computes the pattern cell from x, y and scale (the
    negative controls replace it)."""
    s = scale or 1
    k = cell(x, y, scale) if cell else (x // s) % 8 + 8 * ((y // s) % 8)
    bit = pattern_bit(g0, g1, k)
    a = amp % 256
    result = 0
    for j in range(4):
        v = (pixel >> (8 * j)) & 0xFF
        if (mask >> j) & 1:
            v = min(v + a, 255) if bit else max(v - a, 0)
        result |= v << (8 * j)
    return result


def check_pixel(path) -> int:
    # Only cell 0 is set; at scale 3, x = 2 is still in cell 0 and x = 3 is in cell 1. Mask 0b100
    # moves lane 2 only: 0x01 is raised by 0x20 to 0x21 in cell 0 and lowered to 0 in cell 1.
    known = [((0x80000000, 0, 2, 0, 0b100, 3, 0x20, 0xFF01F00E), 0xFF21F00E),
             ((0x80000000, 0, 3, 0, 0b100, 3, 0x20, 0xFF01F00E), 0xFF00F00E),
             ((0xAA55AA55, 0xAA55AA55, 0, 0, 0b0101, 1, 16, 0x80808080), 0x80908090),
             ((0x12345678, 0x9ABCDEF0, 7, 4, 0, 1, 7, 0xDEADBEEF), 0xDEADBEEF)]
    for args, want in known:
        if pixel_word(*args) != want:
            print(f"known value {args}: got {pixel_word(*args):#010x}, expected {want:#010x}")
            return 1
    print(f"known values: {len(known)}")
    swapped = lambda x, y, s: ((y // (s or 1)) % 8 + 8 * ((x // (s or 1)) % 8))  # noqa: E731
    unscaled = lambda x, y, s: x % 8 + 8 * (y % 8)  # noqa: E731
    count = differ_swapped = differ_unscaled = 0
    seen = set()
    with open(path) as f:
        for n, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            if len(fields) != 9 or any(not 0 <= x <= M32 for x in fields):
                print(f"line {n}: expected nine u32 fields")
                return 1
            args, got = fields[:8], fields[8]
            want = pixel_word(*args)
            if got != want:
                print(f"line {n}: {args}: vector {got:#010x}, Python {want:#010x}")
                return 1
            differ_swapped += pixel_word(*args, cell=swapped) != got
            differ_unscaled += pixel_word(*args, cell=unscaled) != got
            g0, g1, x, y, mask, scale, amp, pixel = args
            s = scale or 1
            k = (x // s) % 8 + 8 * ((y // s) % 8)
            bit = pattern_bit(g0, g1, k)
            a = amp % 256
            for j in range(4):
                v = (pixel >> (8 * j)) & 0xFF
                if (mask >> j) & 1:
                    seen.add(("half", k >= 32, bit))
                    if bit and v + a > 255:
                        seen.add("saturated at 255")
                    if not bit and v < a:
                        seen.add("saturated at 0")
            if s >= 2:
                for name, c in (("x", x), ("y", y)):
                    if c % s == s - 1:
                        seen.add(f"{name} last of a cell")
                    if c % s == 0 and c >= s:
                        seen.add(f"{name} first of a later cell")
            if scale == 0:
                seen.add("scale 0")
            if scale == 1:
                seen.add("scale 1")
            if scale >= 1000:
                seen.add("scale 1000 or more")
            for m in (0, 0b100, 0b111, 0b1111):
                if mask == m:
                    seen.add(f"mask {m:#06b}")
            if amp == 0:
                seen.add("amp 0")
            if amp == 255:
                seen.add("amp 255")
            count += 1
    wanted = {("half", h, b) for h in (False, True) for b in (0, 1)} | {
        "x last of a cell", "x first of a later cell", "y last of a cell",
        "y first of a later cell", "scale 0", "scale 1", "scale 1000 or more",
        "mask 0b0000", "mask 0b0100", "mask 0b0111", "mask 0b1111", "amp 0", "amp 255",
        "saturated at 255", "saturated at 0"}
    if wanted - seen:
        print(f"the vectors do not cover: {sorted(map(str, wanted - seen))}")
        return 1
    print("the vectors cover x and y on both sides of a cell boundary, scale 0, 1 and 1000 or "
          "more, the masks 0, 0b100, 0b111 and 0b1111, amp 0 and 255, both saturations and both "
          "pattern bits in both halves")
    if differ_swapped == 0 or differ_unscaled == 0:
        print(f"negative control: the variant that swaps x and y differs on {differ_swapped} lines "
              f"and the variant that ignores the scale on {differ_unscaled}; each must differ on "
              "at least one")
        return 1
    print(f"negative controls: the variant that swaps x and y differs from the vectors on "
          f"{differ_swapped} lines, the variant that ignores the scale on {differ_unscaled}")
    print(f"Lean pixel vectors equal to the Python implementation: {count}")
    return 0


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "--masked":
        return check_masked(sys.argv[2])
    if len(sys.argv) == 3 and sys.argv[1] == "--pixel":
        return check_pixel(sys.argv[2])
    if len(sys.argv) != 2:
        print("usage: check_vectors.py [--masked | --pixel] VECTORS_FILE", file=sys.stderr)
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

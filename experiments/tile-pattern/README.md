# tile-pattern

Generate, from a Lean model, a function that applies an 8×8 bit pattern, scaled and tiled over the pixels of an image, to the four bytes of one image word, as Rust and WESL functions:

```rust
pub fn tile_pattern_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32
```

```wgsl
fn tile_pattern_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32
```

The image is a sequence of bytes, `channels` bytes per pixel and `width` pixels per row, packed four to a `u32` word in little-endian order: byte `j` of word `w` (bits `8j` to `8j + 7`) is the byte at offset `b = 4w + j`, which is how a `u32` of an `array<u32>` in a WGSL buffer holds the bytes at its offsets (§ 14.4.4 Internal Layout of Values of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). The pattern is the 64 bits of `g0` and `g1`: cell `k = px + 8 py` (`px`, `py` from 0 to 7) is bit `31 - k` of `g0` for `k < 32` and bit `63 - k` of `g1` otherwise, so the first row of the pattern is the top byte of `g0`. Each cell covers `scale × scale` pixels, and the pattern repeats every 8 cells. For each byte of the word:

- the pixel is `b / channels`, its column `x = pixel % width` and its row `y = pixel / width`;
- the cell is `k = (x / scale) % 8 + 8 ((y / scale) % 8)`;
- the byte `v` becomes `min(v + a, 255)` where the pattern bit is set and `max(v - a, 0)` elsewhere, with the amplitude `a = amp & 255`.

Every channel of a pixel moves by the same amount. A divisor `channels`, `width` or `scale` of `0` is read as `1`. The offset `4w + j` is computed modulo `2^32`, as `u32` arithmetic does, so it is the offset in the image only for `w < 2^30`.

## The program

The program (`TilePattern/Model.lean`) uses the operations of the `u32` IR of the evidentc library (`Evidentc/Ir.lean`) that this experiment exercises: the quotient `/` and the remainder `%` by a divisor that the check proves non-zero (`Ir.Expr.nonZero`), here the guard `if d == 0 { 1 } else { d }` written at each division, and the shifts `<<` and `>>` by an expression whose value the check proves below 32 (`Ir.Expr.below32`), here an `&` with the literal `31` or `24`:

- the pattern bit is `(g >> ((!k) & 31)) & 1`, with `g` the word `g0` or `g1` chosen by `k < 32`; for `k < 64`, `(!k) & 31` is `31 - k` when `k < 32` and `63 - k` otherwise (the check proves the `&` with `31` below 32, which it does not prove of a difference);
- a loop over `j` from 0 to 3 reads the byte as `(word >> ((j << 3) & 24)) & 255` and puts the new byte back as `acc | (nb << ((j << 3) & 24))`; `(j << 3) & 24` is `8j` for `j < 4`, and the mask is what lets the check prove the amount below 32;
- the saturating update has no branch: `s = v + a` and `select` of `s` and `255` by `s < 256`; the wrapping difference `v - a` and `select` of it and `0` by `v < a`; then `select` of the two by the pattern bit.

The lowerings print it as follows (from `generate rust` and `generate wesl`, the doc comments left out):

```rust
pub fn tile_pattern_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32 {
    let a = amp & 255u32;
    let mut acc = 0u32;
    for j in 0..4u32 {
        let b = (w << 2u32).wrapping_add(j);
        let pixel = b / (if channels == 0u32 { 1u32 } else { channels });
        let x = pixel % (if width == 0u32 { 1u32 } else { width });
        let y = pixel / (if width == 0u32 { 1u32 } else { width });
        let k = ((x / (if scale == 0u32 { 1u32 } else { scale })) % 8u32).wrapping_add(((y / (if scale == 0u32 { 1u32 } else { scale })) % 8u32).wrapping_mul(8u32));
        let bit = ((if k < 32u32 { g0 } else { g1 }) >> ((k ^ 4294967295u32) & 31u32)) & 1u32;
        let v = (word >> ((j << 3u32) & 24u32)) & 255u32;
        let s = v.wrapping_add(a);
        let hi = if s < 256u32 { s } else { 255u32 };
        let lo = if v < a { 0u32 } else { v.wrapping_sub(a) };
        let nb = if bit == 0u32 { lo } else { hi };
        acc = acc | (nb << ((j << 3u32) & 24u32));
    }
    acc
}
```

```wgsl
fn tile_pattern_word(g0: u32, g1: u32, w: u32, channels: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32 {
    let a = amp & 255u;
    var acc = 0u;
    for (var j = 0u; j < 4u; j++) {
        let b = (w << 2u) + j;
        let pixel = b / select(channels, 1u, channels == 0u);
        let x = pixel % select(width, 1u, width == 0u);
        let y = pixel / select(width, 1u, width == 0u);
        let k = ((x / select(scale, 1u, scale == 0u)) % 8u) + (((y / select(scale, 1u, scale == 0u)) % 8u) * 8u);
        let bit = (select(g1, g0, k < 32u) >> ((k ^ 4294967295u) & 31u)) & 1u;
        let v = (word >> ((j << 3u) & 24u)) & 255u;
        let s = v + a;
        let hi = select(255u, s, s < 256u);
        let lo = select(v - a, 0u, v < a);
        let nb = select(hi, lo, bit == 0u);
        acc = acc | (nb << ((j << 3u) & 24u));
    }
    return acc;
}
```

The static cost of each (`cost.json`, `Evidentc.Cost`), per call: 16 `/`, 12 `%`, 16 shifts left and 8 right (of which 4 and 8 by an expression), 20 `+`, 4 `*`, 21 and, 8 xor, 4 or, 36 comparisons and 36 `select`s (the guards of the divisors included). The guard is written at each division because `Ir.Expr.nonZero` is a rule on the syntax of the divisor: a variable that holds the guarded value is not accepted.

## What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| The program passes `Evidentc.Ir.Program.checked`, and the same program with the amount `(j << 3) & 24` of its last shift written `j << 3` does not | proven | `program_checked`, `unmasked_not_checked` (`decide`) |
| Where an expression accepted by `Ir.Expr.below32` has a value, it is below 32; where one accepted by `Ir.Expr.nonZero` has a value, it is not 0 | proven | `Evidentc.Ir.Expr.below32_eval`, `Evidentc.Ir.Expr.nonZero_eval` |
| The Rust and WGSL ASTs return what the program returns, on every list of arguments | proven | `tileRust_eval`, `tileWgsl_eval` (from `Evidentc.Ir.Program.toRust?_eval` and `toWgsl?_eval`), `tileWgsl_noConstArith` |
| The program returns the reference `reference` on the five inputs of `knownInputs` | proven | `program_known` (`decide +kernel`, evaluation in the kernel) |
| The program returns the reference on the vector inputs | tested | `generate vectors` fails otherwise (compiled Lean) |
| The program returns the reference on every input | proven | `program_eval` (see [The masked function](#the-masked-function) for the method) |
| On Mesa lavapipe, the WGSL function equals the Rust function on the vectors and 4194304 pseudo-random inputs, and the Rust function the native implementation | tested | `experiments/gpu-conformance/run-tile-pattern.sh`, record `records/tile-pattern.json` (claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl`) |
| The WGSL function on other drivers or GPU hardware | unknown | not tested |

The reference (`TilePattern.reference`) is the model written one byte at a time on natural numbers. None of the proofs uses `bv_decide`, so none trusts the Lean compiler through `Lean.ofReduceBool`; `check.sh` fails if one does.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (the assumptions are listed in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`), that the printers print text that parses back to the same AST, and that a WGSL buffer holds the bytes of a `u32` in little-endian order (the proofs are about words).

## The masked function

A second function moves only the bytes of the channels that a 32-bit mask selects:

```rust
pub fn tile_pattern_masked_word(g0: u32, g1: u32, w: u32, channels: u32, mask: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32
```

```wgsl
fn tile_pattern_masked_word(g0: u32, g1: u32, w: u32, channels: u32, mask: u32, width: u32, scale: u32, amp: u32, word: u32) -> u32
```

The semantics are those of `tile_pattern_word`, except that the byte at offset `b = 4w + j` (modulo `2^32`) moves only if its channel `c = b % channels` (a divisor `0` read as `1`) satisfies `c < 32` and bit `c` of `mask` is set; every other byte is returned unchanged. A channel of 32 or more is never selected. With `mask = 0xFFFFFFFF` and `channels ≤ 32` every channel is selected and the function is `tile_pattern_word`. The hypotheses, acceptance criteria, negative controls and vectors were fixed before the definitions and proofs in [PREREGISTRATION.md](PREREGISTRATION.md).

The model is `TilePattern.referenceMasked` (`TilePattern/Masked.lean`), on natural numbers, one byte at a time. The program `TilePattern.programMasked` uses no operation that `program` does not: it adds, in the loop body, the channel `c = b % (if channels == 0 { 1 } else { channels })`, the mask bit `select(c < 32, (mask >> (c & 31)) & 1, 0)` and the byte `select(m == 0, v, nb)`, where `nb` is the new byte of `program`. The `& 31` is what lets the check prove the amount below 32 (`Ir.Expr.below32`); the comparison `c < 32` is what keeps a channel of 32 or more from reading bit `c & 31`. The lowerings print it as follows (from `generate rust-masked` and `generate wesl-masked`, the doc comments left out; the first eleven statements of the loop are those of `tile_pattern_word`):

```rust
        let c = b % (if channels == 0u32 { 1u32 } else { channels });
        let m = if c < 32u32 { (mask >> (c & 31u32)) & 1u32 } else { 0u32 };
        let nv = if m == 0u32 { v } else { nb };
        acc = acc | (nv << ((j << 3u32) & 24u32));
```

```wgsl
        let c = b % select(channels, 1u, channels == 0u);
        let m = select(0u, (mask >> (c & 31u)) & 1u, c < 32u);
        let nv = select(nb, v, m == 0u);
        acc = acc | (nv << ((j << 3u) & 24u));
```

The new byte is computed on every iteration and then selected, so the function has no branch on the mask. Its static cost per call (`cost.json`): 16 `/`, 16 `%`, 16 shifts left and 12 right, 12 `+`, 4 `-`, 4 `*`, 29 and, 4 xor, 4 or, 32 `==` and 16 `<` and 48 `select`s (the guards of the divisors included).

The masked function is emitted into files of its own (`out/tile_pattern_masked.rs`, `out/tile_pattern_masked.wesl`, `out/vectors_masked.txt`), so that the generated files of `tile_pattern_word`, which other experiments and the GPU record read, do not change.

### How the programs are proven

`TilePattern/Proof.lean` runs each program symbolically on words of `BitVec 32`. One iteration of the loop, computed by the definitions of the IR's semantics (`iterMasked`, `iterPlain`, by `rfl`), ors into `acc` the new byte shifted by `(j << 3) & 24`; four iterations give the accumulator `accW`. Each operation is then related to the natural numbers of the model with theorems of Lean core (`BitVec.toNat_udiv`, `BitVec.toNat_umod`, `Nat.and_two_pow_sub_one_eq_mod`, `Nat.testBit_to_div_mod`, `Nat.two_pow_add_eq_or_of_lt`, among others) and `omega`: the guard is `guard` (`nzW_toNat`), the amount `(!k) & 31` is `31 - k` or `63 - k` for `k < 64` (`notAmount_toNat`), `(j << 3) & 24` is `8j` for `j < 4`, `c & 31` is `c` for `c < 32`, and `acc | (nv << 8j)` is `acc + nv · 2^(8j)` while `acc < 2^(8j)` and `nv < 256`. No proof uses `bv_decide` or `native_decide`.

### What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| The masked program passes `Evidentc.Ir.Program.checked`; the same program shifting the mask by `c` without `& 31` does not | proven | `programMasked_checked`, `unboundedShift_not_checked` (`decide`) |
| The masked program returns `referenceMasked` on every input | proven | `programMasked_eval` |
| The Rust and WGSL ASTs of the masked function return `referenceMasked` on every input | proven | `maskedRust_eval`, `maskedWgsl_eval`, `maskedWgsl_noConstArith` |
| With `mask = 0xFFFFFFFF` and `channels ≤ 32`, the masked model is `reference`, and the masked program and ASTs return what those of `tile_pattern_word` return, on every input | proven | `referenceMasked_allOnes`, `programMasked_allOnes`, `maskedRust_allOnes`, `maskedWgsl_allOnes` |
| A byte of a channel of 32 or more, or whose mask bit is clear, is returned unchanged, on every input | proven | `referenceMasked_unselected`, `programMasked_unselected` |
| The program that ignores the mask and the program that reads bit `c & 31` without the comparison `c < 32` pass the check and return another word than the model on an input (the second on channel 32 of an image of 33 channels) | proven | `ignoresMask_checked`, `ignoresMask_refuted`, `noGuard_checked`, `noGuard_refuted` (`decide +kernel`) |
| The vectors equal a Python implementation written from the semantics above, which the two variants of the previous row each contradict on some vectors | tested | `check_vectors.py --masked` |
| The compiled Rust function equals the vectors, a native implementation on 2^24 pseudo-random inputs, and, with the mask all ones and at most 32 channels, the compiled `tile_pattern_word` on 2^24 others | tested | `vectors_cpu.rs` |
| The WGSL function on a GPU or a CPU Vulkan driver | unknown | not run |

The proofs are about the ASTs under the semantics of the evidentc library; the assumptions that these semantics agree with rustc and WGSL implementations, and that the printers print the AST, are those of `tile_pattern_word` above. The doc comments of `generate rust` and `generate wesl` (the files of `tile_pattern_word` that this experiment checks) still say that its program is tested, not proven, to be the model: they are left as they are so that the generated files that the GPU record names do not change; `program_eval` now proves it. `generate rust-crate` and `generate wesl-crate` print the same files with the doc comment naming `program_eval`; `generate-crate.sh` uses them, so the files of crates/evident-kernels state it.

The vectors of the masked function (`generate vectors-masked`, lines `g0 g1 w channels mask width scale amp word result`) are the seven inputs of `knownMaskedInputs`, then 4096 inputs from a SplitMix64 sequence: `channels` from 0 to 5 for most, from 33 to 64 for one in eight, any word for one in sixteen; the mask all ones for one in eight, `0` for one in eight, any word otherwise; `amp` `0` and `255` for one in sixteen each, below 512 otherwise. `check_vectors.py --masked` fails unless they cover a set and a clear mask bit, a channel of 32 or more with the mask all ones and with bit `c & 31` set, 0, 3, 4, 5 and more than 32 channels, scale 0, 1 and larger, `amp` 0, 255 and 256 or more, both saturations of a moved byte and both pattern bits in both halves of the pattern.

## The per-pixel function

A third function applies the masked pattern to the bytes of one pixel, given its column and row:

```rust
pub fn tile_pattern_masked_pixel(g0: u32, g1: u32, x: u32, y: u32, mask: u32, scale: u32, amp: u32, pixel: u32) -> u32
```

```wgsl
fn tile_pattern_masked_pixel(g0: u32, g1: u32, x: u32, y: u32, mask: u32, scale: u32, amp: u32, pixel: u32) -> u32
```

The bytes (lanes) `j = 0..3` of `pixel`, little-endian, are the channels `0..3` of the pixel at column `x` and row `y`. Every lane uses the pattern bit of the cell `k = (x / scale) % 8 + 8 ((y / scale) % 8)` (a `scale` of `0` read as `1`). Lane `j` moves as a byte of `tile_pattern_word` does if and only if bit `j` of `mask` is set, and is returned unchanged otherwise; bits 4 to 31 of `mask` are not read. The hypotheses, acceptance criteria, negative controls and vectors were fixed before the definitions and proofs in the second section of [PREREGISTRATION.md](PREREGISTRATION.md).

Why: `tile_pattern_masked_word` derives the pixel and the channel of each byte from its offset, about five runtime divisions per byte. A host that enumerates the rows and the pixels of an image already has `x` and `y`, and this function computes the pattern bit once per pixel (two divisions). The IR has no loop over a count known only at run time, so a function over a whole row is not expressible; the host's loop over the pixels does only indexing.

**Lanes beyond the pixel.** The function does not know the number of channels. A host passes the first `min(channels, 4)` bytes of the pixel in the low lanes and writes back only those lanes; what the function returns in the other lanes is not used (a host that wants them returned unchanged clears their bits in `mask`, since a lane whose bit is clear is unchanged). For more than 4 channels the host leaves the bytes of channels 4 and more unchanged, which agrees with `tile_pattern_masked_word` only for `mask < 16`.

The model is `TilePattern.referencePixel` (`TilePattern/Pixel.lean`), and the program `TilePattern.programPixel` uses only operations that `program` uses: the cell and the pattern bit before a loop over the four lanes, the lane `(pixel >> ((j << 3) & 24)) & 255`, the mask bit `(mask >> (j & 31)) & 1` (the `& 31` lets the check prove the amount below 32; for the loop counter `j < 4` it is `j`) and the new lane `select(m == 0, v, nb)`. The lowering prints it as follows (from `generate rust-pixel`; `generate wesl-pixel` is the same in WGSL):

```rust
pub fn tile_pattern_masked_pixel(g0: u32, g1: u32, x: u32, y: u32, mask: u32, scale: u32, amp: u32, pixel: u32) -> u32 {
    let a = amp & 255u32;
    let k = ((x / (if scale == 0u32 { 1u32 } else { scale })) % 8u32).wrapping_add(((y / (if scale == 0u32 { 1u32 } else { scale })) % 8u32).wrapping_mul(8u32));
    let bit = ((if k < 32u32 { g0 } else { g1 }) >> ((k ^ 4294967295u32) & 31u32)) & 1u32;
    let mut acc = 0u32;
    for j in 0..4u32 {
        let v = (pixel >> ((j << 3u32) & 24u32)) & 255u32;
        let s = v.wrapping_add(a);
        let hi = if s < 256u32 { s } else { 255u32 };
        let lo = if v < a { 0u32 } else { v.wrapping_sub(a) };
        let nb = if bit == 0u32 { lo } else { hi };
        let m = (mask >> (j & 31u32)) & 1u32;
        let nv = if m == 0u32 { v } else { nb };
        acc = acc | (nv << ((j << 3u32) & 24u32));
    }
    acc
}
```

Its static cost per call (`cost.json`): 2 `/`, 2 `%`, 12 shifts left and 9 right, 5 `+`, 4 `-`, 1 `*`, 23 and, 1 xor, 4 or, 10 `==` and 9 `<` and 19 `select`s, against 16 `/` and 16 `%` for `tile_pattern_masked_word`. This is a count of operations, not a measurement of time.

### The bridge to the masked word function

`TilePattern.maskedByte_eq_pixelLane` states, on the models over natural numbers: for natural numbers `channels`, `width`, `x`, `y`, `j` with

- `x < width` (so `width > 0`),
- `j < channels` and `j < 4` (that is, `j < min(channels, 4)`),
- `b = (y · width + x) · channels + j < 2^32`,
- and byte `b % 4` of the image word `word` equal to lane `j` of the pixel word `pixel`,

byte `b % 4` of `referenceMasked g0 g1 (b / 4) channels mask width scale amp word` equals lane `j` of `referencePixel g0 g1 x y mask scale amp pixel`, for every `g0`, `g1`, `mask`, `scale` and `amp`. No hypothesis on `channels ≤ 4` or on `mask` is needed for a lane `j < 4`. `TilePattern.maskedByte_highChannel` adds that with `mask < 16`, for `x < width`, `4 ≤ c < channels` and `b = (y · width + x) · channels + c < 2^32`, byte `b % 4` of the masked word model on word `b / 4` is that byte of `word` unchanged. Together, as one theorem (`TilePattern.hostPixel_eq_hostWord`, below): when `channels ≤ 4` or `mask < 16`, a host that applies the pixel function to the first `min(channels, 4)` bytes of every pixel and leaves the other bytes as they are produces the image of the masked word model, byte for byte, on every image with `width · height · channels ≤ 2^32`. Both proofs rest on `TilePattern.offset_split`: the offset `b` gives back `b % channels = j`, `b / channels % width = x` and `b / channels / width = y` (`Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`), and `4 (b / 4) + b % 4 = b` below `2^32`.

`TilePattern/Host.lean` states that iteration as a model and joins the two theorems into one. `hostPixel` visits the rows in order and the pixels of each row in order, each once; for the pixel at `(x, y)` it packs the first `min(channels, 4)` bytes, little-endian, with `0` in the lanes past the last channel, calls `referencePixel` with `x` and `y`, and writes back lane `c` for `c < 4` and the byte as it was for `c ≥ 4`. `hostWord` packs the image into words of four bytes (a byte past the end of the image list read as `0`), calls `referenceMasked` on every word with its index, and keeps the first `width · height · channels` bytes; both hosts return exactly that many bytes, so bytes of the input past them are not returned. `TilePattern.hostPixel_eq_hostWord`: the two return the same image on every image with `width · height · channels ≤ 2^32`, when `channels ≤ 4` or `mask < 16`.

What the theorems still do not cover is that a real host runs that loop: that it visits every pixel once with its `x` and `y`, passes the right bytes and writes back only those. That is a property of the host code (claims `pixel_host_iteration_rust` and `pixel_host_iteration_wesl`, assumed); `vectors_cpu.rs` tests one such host against the compiled word function.

### What is proven, tested and assumed

| Claim | Status | Evidence |
|---|---|---|
| The pixel program passes `Evidentc.Ir.Program.checked` | proven | `programPixel_checked` (`decide`) |
| The pixel program returns `referencePixel` on every input | proven | `programPixel_eval` |
| The Rust and WGSL ASTs of the pixel function return `referencePixel` on every input | proven | `pixelRust_eval`, `pixelWgsl_eval`, `pixelWgsl_noConstArith` |
| A lane whose bit of `mask` is clear is returned unchanged, on every input | proven | `referencePixel_unselected`, `programPixel_unselected` |
| The bridge above: the masked word model's byte at offset `b` is the pixel model's lane `j`; with `mask < 16`, the bytes of channels 4 and more are unchanged | proven | `maskedByte_eq_pixelLane`, `maskedByte_highChannel`, `offset_split`, `referencePixel_lane` |
| The program that takes the cell of `(y, x)` and the program that does not divide by `scale` pass the check and return another word than the model on an input | proven | `swapsXY_checked`, `swapsXY_refuted`, `ignoresScale_checked`, `ignoresScale_refuted` (`decide +kernel`) |
| The vectors equal a Python implementation written from the semantics above, which the two variants of the previous row each contradict on some vectors | tested | `check_vectors.py --pixel` |
| The compiled Rust function equals the vectors and a native implementation on 2^24 pseudo-random inputs | tested | `vectors_cpu.rs` |
| A host loop over the rows and pixels that calls the compiled pixel function gives the same image, byte for byte, as the compiled `tile_pattern_masked_word` on every word, on 4000 pseudo-random images (3 and 4 channels with any mask, 1 and 2 channels, 5 and 6 channels with `mask < 16`); a host that passes `(y, x)` differs | tested | `vectors_cpu.rs` |
| A reference host loop over the rows and pixels, each once with its `x` and `y`, that packs the first `min(channels, 4)` bytes of the pixel, calls the pixel model and writes back only those lanes, returns the same image, byte for byte, as the masked word model on every word, on every image with `width · height · channels ≤ 2^32`, when `channels ≤ 4` or `mask < 16` | proven | `hostPixel_eq_hostWord` (`TilePattern/Host.lean`) |
| A real host (Rust or WGSL) runs that reference loop | assumed | a property of the host |
| The WGSL function on a GPU or a CPU Vulkan driver | unknown | not run |

The vectors of the pixel function (`generate vectors-pixel`, lines `g0 g1 x y mask scale amp pixel result`) are the seven inputs of `knownPixelInputs`, then 4096 inputs from a SplitMix64 sequence: `scale` from 1000 to 4999 for one in sixteen, any word for one in sixteen, 0 to 5 otherwise; `x` and `y` from 0 to 69, or any word for one in eight; the masks `0`, `0b100`, `0b111`, `0b1111` and all ones for one in eight each, any word otherwise; `amp` `0` and `255` for one in sixteen each, below 512 otherwise. `check_vectors.py --pixel` fails unless they cover `x` and `y` on both sides of a cell boundary, scale 0, 1 and 1000 or more, the four masks, `amp` 0 and 255, both saturations of a moved lane and both pattern bits in both halves.

The pixel function is emitted into files of its own (`out/tile_pattern_pixel.rs`, `out/tile_pattern_pixel.wesl`, `out/vectors_pixel.txt`); the files of the other two functions do not change. On a GPU with one invocation per word of an `array<u32>`, a pixel of 3 bytes straddles two words, so this function suits a CPU host (or 4-byte pixels); the word functions remain for one invocation per word.

## Checks

`bash experiments/tile-pattern/check.sh` builds the proofs with every Lean process limited to 3 GiB of resident memory (`scripts/lean-mem.py`, which stops the command as soon as one of its processes is over the bound). As a negative control of the known values, two mutated programs, with the bit order of each half of the pattern reversed (the amount `k & 31` in place of `(!k) & 31`) and with the byte read at `(j << 3) & 16`, must each pass the check and be refuted on `knownInputs` by evaluation in the kernel. It prints the axioms of the theorems, generates the Rust, the WESL, the vectors and the manifest, compares the static cost with `cost.json`, compiles the Rust with rustc and validates the WESL with naga (`scripts/check-generated.sh`), checks the vectors against a Python implementation of the model (`check_vectors.py`, which also requires the vectors to cover both values of the pattern bit in both halves of the pattern, saturation at 255 and at 0, each zero divisor, an amplitude of 256 or more and an offset that wraps), runs the compiled Rust function on the vectors and against a native implementation (64-bit offsets, saturating byte arithmetic) on 2^24 pseudo-random inputs (`vectors_cpu.rs`), and verifies the tested claims of the manifest (`tested-claims.txt`).

The vectors (`generate vectors`, lines `g0 g1 w channels width scale amp word result`) are the known inputs, then 4096 inputs from a SplitMix64 sequence: small image dimensions and word indices for most, any words for some.

The GPU run is by hand: `bash experiments/gpu-conformance/run-tile-pattern.sh` (after this check, which leaves the generated files in `out/`) runs the WESL function on Mesa lavapipe and compares every output word with the Rust function and the Rust function with a native implementation of the model, with two negative controls (see the README of `experiments/gpu-conformance`). Its record is `experiments/gpu-conformance/records/tile-pattern.json`, which the claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl` name and `check.sh` verifies.

The same check generates and checks the masked function: `generate rust-masked`, `wesl-masked` and `vectors-masked`, rustc and naga through the shared checker, `check_vectors.py --masked` and the second part of `vectors_cpu.rs`. This experiment has no GPU run of the masked function; the GPU test of the crate below runs it. Likewise for the pixel function: `generate rust-pixel`, `wesl-pixel` and `vectors-pixel`, rustc and naga, `check_vectors.py --pixel` and the third part of `vectors_cpu.rs`, with the host-loop comparison; the GPU test of the crate below runs the WESL pixel function too.

Last, `check.sh` runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit tests, validates its WGSL with naga, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## In the evident-kernels crate

`bash experiments/tile-pattern/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust-crate`, then `generate rust-masked` and `generate rust-pixel`, each with its leading inner doc comments made plain comments, then unit tests of the known values, of the mask of all ones and of an instance of `maskedByte_eq_pixelLane`), `tile_pattern.wgsl` (`generate wesl-crate`, then `generate wesl-masked`, then `generate wesl-pixel`) and `manifest.json` (`generate manifest`, the claims of the three functions) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` as the module `image::tile_pattern` (Cargo feature `image`), with `generate vectors`, `generate vectors-masked` and `generate vectors-pixel` as the test vectors of the three functions; `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output. The crate's GPU test runs the three WESL functions on lavapipe (`experiments/gpu-conformance/run.sh`).

The claims about the generated code, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`); `check.sh` verifies the tested ones against what it and the GPU record observed.

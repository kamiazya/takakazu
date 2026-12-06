# tile-pattern: pre-registration of the masked function

This document was written before any definition or proof of the masked function. It fixes
the question, the scope, the hypotheses, the acceptance criteria, the negative controls and
the vectors, so that the results in `README.md` can be read against it. It is not updated as
the experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

The experiment generates `tile_pattern_word`, which moves every byte of an image word up or
down by the same amount according to a tiled 8×8 bit pattern. Can a second function, which
moves only the bytes of selected channels, be generated from a Lean model with the operations
that the `u32` IR of the evidentc library already has (`Evidentc/Ir.lean`), without extending
the IR, and with a proof that the generated Rust and WESL realize the model on every input?

## 2. Scope

- The function, beside `tile_pattern_word`:

  ```
  tile_pattern_masked_word(g0, g1, w, channels, mask, width, scale, amp, word) -> u32
  ```

  Semantics: those of `tile_pattern_word`, except that the byte at offset `b = 4w + j`
  (modulo `2^32`, as before) moves only if its channel `c = b % channels` (a divisor `0` read
  as `1`, as before) satisfies `c < 32` and bit `c` of `mask` is set; otherwise the byte is
  left unchanged.
- The model is written in Lean on natural numbers, one byte at a time, as `TilePattern.reference`
  is. The program uses only expressions of `Evidentc.Ir.Expr` and statements of
  `Evidentc.Ir.Stmt` that exist: `/` and `%` by a divisor guarded as `if d == 0 { 1 } else { d }`
  (`Ir.Expr.nonZero`), shifts by an amount written as an `&` with `31` or `24`
  (`Ir.Expr.below32`), `select` on `==` and `<`. Nothing under `Evidentc/` or `std/` changes.
- The existing function `tile_pattern_word`, its program `TilePattern.program`, its theorems and
  its generated files (`generate rust`, `generate wesl`, `generate vectors`) do not change, so
  that the experiments that read them and the committed GPU record are unaffected. The masked
  function is emitted by separate commands of the generator into separate files.
- Lean core and evidentc only, no mathlib. Every Lean process under 4 GiB of virtual memory,
  as the experiment's other proofs.
- Out of scope: a GPU run of the masked function (the GPU runner of the experiment
  `gpu-conformance` is not changed here), any change to the IR or to the lowerings.

## 3. Hypotheses

- **H1 (realization).** For every input (nine `u32` words), the IR program of the masked
  function returns the masked model, and so do the Rust and WGSL ASTs lowered from it (by the
  lowering theorems `Ir.Program.toRust?_eval` and `Ir.Program.toWgsl?_eval`), under the AST
  semantics of the evidentc library.
- **H2 (all ones).** With `mask = 0xFFFFFFFF` and `channels ≤ 32`, the masked model equals the
  model of `tile_pattern_word` (`TilePattern.reference`) for every other input: every channel
  `c < channels ≤ 32` (or `c = 0` for `channels = 0`) has its mask bit set. The masked program
  then returns `TilePattern.reference` on every such input (from H1). That it returns what the
  generated `tile_pattern_word` returns on every such input also needs `TilePattern.program` to
  realize `TilePattern.reference` on every input, which the experiment states as not proven;
  a proof of it is attempted with the same method as H1, and otherwise this part is tested on
  the CPU (the two compiled Rust functions compared on pseudo-random inputs) and stated so.
- **H3 (unselected channels unchanged).** For every input and every `j < 4`, if the channel of
  the byte at offset `4w + j` is `32` or more, or its bit of `mask` is clear, byte `j` of the
  result is byte `j` of `word`. Stated on the model, and on the program by H1.

## 4. Acceptance criteria

1. H1 and H3 are theorems for every input, not for samples. H2 is a theorem on the models for
   every input; its program part is proven as stated in H2 or reported with the status it has.
2. `TilePattern.programMasked` (the IR program) passes `Ir.Program.checked`, by `decide`.
3. `Axioms.lean` lists every new theorem. The preferred result reports only `propext`,
   `Classical.choice` and `Quot.sound`. A proof by `bv_decide` (which trusts the compiler
   through `Lean.ofReduceBool`) is used only where a proof without it was not found; each such
   theorem is named with `--native` in `check.sh` and the reason is written in the README.
   No `sorry`, no `native_decide`.
4. The generated Rust compiles with `rustc -Dwarnings` and the generated WESL validates with
   naga (`scripts/check-generated.sh`); the static cost is committed in `cost.json`.
5. The vectors of the masked function (values of the program, compiled Lean, each compared with
   the masked model) equal an independent Python implementation written from the semantics in
   section 2, not from the Lean code; the compiled Rust function equals the vectors and a native
   implementation in `vectors_cpu.rs` on pseudo-random inputs.
6. Every negative control of section 5 is refuted as stated there.
7. The tested claims of the manifest are verified by `scripts/tested-claims.py`, and
   `bash experiments/tile-pattern/check.sh` and
   `python3 -I scripts/lint-experiments.py --strict .` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 5. Negative controls

- **Mask ignored.** The program with the mask not consulted (every byte moves, as in
  `tile_pattern_word`) passes the check, and is refuted: a theorem decided by the kernel shows
  an input where it differs from the masked model, and the Python check rejects it (it differs
  from the vectors on at least one line).
- **No `c < 32` guard.** The program that reads the mask bit as `(mask >> (c & 31)) & 1`
  without the comparison `c < 32` passes the check (the `& 31` bounds the amount), and is
  refuted the same way, on an input with `channels > 32` where a byte of channel `c ≥ 32`
  moves because bit `c & 31` of the mask is set; this shows why the guard is needed. The
  program that shifts by `c` without the `& 31` is rejected by the check (`Ir.Expr.below32`),
  by `decide`.

## 6. Vectors

Known inputs, then pseudo-random ones from a fixed SplitMix64 sequence. The Python check
fails unless the vectors cover: a byte whose mask bit is set and one whose mask bit is clear,
a byte of a channel `c ≥ 32` (with `channels > 32`) both with the mask all ones and with bit
`c & 31` set, `channels` 3, 4 and 5 and `channels` 0, `scale` 0, 1 and at least one larger
value, `amp` 0 and `amp` 255 (and an amplitude of 256 or more), saturation at 255 and at 0 of
a moved byte, and both values of the pattern bit in both halves of the pattern.

## 7. What would refute the hypotheses

- H1 is refuted by an input on which the program, or a lowered AST, returns a word other than
  the masked model.
- H2 is refuted by an input with `mask = 0xFFFFFFFF` and `channels ≤ 32` on which the masked
  model differs from `TilePattern.reference`.
- H3 is refuted by an input and a byte of an unselected channel that changes.

# Pre-registration of the per-pixel function (2026-12-05)

This section was written before any definition or proof of the per-pixel function. As the
sections above, it is not updated as the experiment changes; a later deviation is recorded in
`README.md` with its reason.

## P1. Question

`tile_pattern_masked_word` computes, for each of the four bytes of a word, the pixel and the
channel of the byte from its offset: about five runtime divisions per byte. A host that
already enumerates the rows and pixels of an image knows the column `x` and row `y` of each
pixel. Can a function that takes `x` and `y` and the bytes of one pixel, and computes the
pattern bit once per pixel, be generated from a Lean model with the operations that the `u32`
IR already has, with a proof that its Rust and WESL realize the model on every input, and a
proof that the model agrees, byte for byte, with the masked word model on every pixel of an
image? The IR has no loop over a count known only at run time, so a function over a whole row
is not in scope.

## P2. Scope

- The function, beside the two existing ones:

  ```
  tile_pattern_masked_pixel(g0, g1, x, y, mask, scale, amp, pixel) -> u32
  ```

  Semantics: the bytes (lanes) `j = 0..3` of `pixel`, little-endian (lane `j` is bits `8j` to
  `8j + 7`), are the channels `0..3` of the pixel at column `x` and row `y`. Every lane uses the
  pattern bit of cell `k = (x / scale) % 8 + 8 ((y / scale) % 8)` (a `scale` of `0` read as
  `1`, bit `k` of the pattern as in `tile_pattern_word`). Lane `j` moves, as a byte of
  `tile_pattern_word` does (`min(v + a, 255)` where the bit is set, `max(v - a, 0)` elsewhere,
  `a = amp & 255`), if and only if bit `j` of `mask` is set; otherwise it is returned
  unchanged. Bits 4 to 31 of `mask` are not read.
- Lanes beyond the pixel's channels: the function does not know the number of channels. A host
  with `channels < 4` passes the pixel's `channels` bytes in the low lanes and writes back only
  those lanes; what the function returns in the other lanes is not used. A host that wants
  those lanes returned unchanged clears their bits in the mask (lanes whose bit is clear are
  unchanged, H-c). A host with `channels > 4` passes the first four bytes and leaves the bytes of
  channels 4 and more unchanged, which agrees with the masked word function only if those
  channels are not selected, that is `mask < 16` (H-b).
- The model is written in Lean on natural numbers, one lane at a time. The program uses only
  expressions and statements of `Evidentc.Ir` that exist (guarded `/` and `%`, shifts by an
  `&` with `31` or `24`, `select` on `==` and `<`, a loop of 4 iterations). Nothing under
  `Evidentc/` or `std/` changes. `tile_pattern_word`, `tile_pattern_masked_word`, their
  programs, theorems and generated files do not change; the new function is emitted by
  separate commands of the generator (`rust-pixel`, `wesl-pixel`, `vectors-pixel`) into
  separate files.
- Lean core and evidentc only, no mathlib; every Lean process under 4 GiB of virtual memory.
- Out of scope: a GPU run; a proof about the host's iteration (that a loop over rows and pixels
  visits every pixel once with its `x` and `y`), which stays a property of the host.

## P3. Hypotheses

- **H-a (realization).** For every input (eight `u32` words), the IR program of the pixel
  function returns the pixel model, and so do the Rust and WGSL ASTs lowered from it, under the
  AST semantics of the evidentc library.
- **H-b (bridge to the masked word model).** On the models, over natural numbers: for an image
  of `channels` bytes per pixel and `width > 0` pixels per row, a pixel at column `x < width`
  and row `y`, a lane `j < min(channels, 4)` and the byte offset
  `b = (y · width + x) · channels + j < 2^32`, the byte at offset `b` of the masked word model
  (byte `b % 4` of the model applied to word `b / 4`) equals lane `j` of the pixel model applied
  to that pixel, provided the image word and the pixel word hold the same byte there. And, when
  `channels ≤ 4` or `mask < 16`, every byte of a channel `c ≥ 4` is unchanged by the masked word
  model, so a host that applies the pixel function to the first `min(channels, 4)` bytes of
  each pixel and leaves the others unchanged produces the masked word model's image byte for
  byte. (For `channels ≤ 4` there is no channel `c ≥ 4`.) If the lane statement holds without
  the hypothesis `channels ≤ 4 or mask < 16`, it is proven without it.
- **H-c (unselected lanes unchanged).** For every input and every `j < 4` whose bit of `mask`
  is clear, lane `j` of the result is lane `j` of `pixel`. Stated on the model, and on the
  program by H-a.

## P4. Acceptance criteria

1. H-a, H-b and H-c are theorems for every input, not for samples; the program passes
   `Ir.Program.checked`, by `decide`.
2. `Axioms.lean` lists every new theorem; only `propext`, `Classical.choice` and `Quot.sound`
   are reported. No `bv_decide`, `native_decide` or `sorry`.
3. The generated Rust compiles with `rustc -Dwarnings` and the generated WESL validates with
   naga (`scripts/check-generated.sh`); the static cost is committed in `cost.json`.
4. The vectors of the pixel function (values of the program, compiled Lean, each compared with
   the pixel model) equal an independent Python implementation written from the semantics in
   P2, not from the Lean code.
5. The compiled Rust function equals the vectors and a native implementation in
   `vectors_cpu.rs` on pseudo-random inputs; and a host loop over rows and pixels that calls
   the compiled pixel function on the first `min(channels, 4)` bytes of each pixel produces,
   on pseudo-random images of 3 and 4 channels (and of more channels with `mask < 16`), the
   same image, byte for byte, as calling the compiled `tile_pattern_masked_word` on every word.
6. Every negative control of P5 is refuted as stated there.
7. The tested claims are verified by `scripts/tested-claims.py`;
   `bash experiments/tile-pattern/check.sh` and `python3 -I scripts/lint-experiments.py --strict .`
   pass; the experiments that import this package still build and pass their checks.

A criterion that is not met is reported as unmet, not relaxed.

## P5. Negative controls

- **x and y swapped.** The program that computes the cell from `(y, x)` in place of `(x, y)`
  passes the check and is refuted: a theorem decided by the kernel shows an input where it
  differs from the pixel model, and the Python check rejects the corresponding variant (it
  differs from the vectors on at least one line).
- **Scale ignored.** The program that computes the cell from `x` and `y` without dividing by
  `scale` passes the check and is refuted the same way.
- The CPU host-loop comparison is run also with a host that passes `(y, x)`; it must differ
  from the word function on some image.

## P6. Vectors

Known inputs, then pseudo-random ones from a fixed SplitMix64 sequence. The Python check fails
unless the vectors cover: `x` and `y` on both sides of a cell boundary (`x % scale` equal to
`scale - 1` and to `0` with `x ≥ scale`, and the same for `y`), `scale` 0, 1 and a large value
(at least 1000), the masks `0`, `0b100`, `0b111` and `0b1111`, `amp` 0 and 255, saturation at
255 and at 0 of a moved lane, and both values of the pattern bit in both halves of the pattern.

## P7. What would refute the hypotheses

- H-a is refuted by an input on which the program, or a lowered AST, returns a word other than
  the pixel model.
- H-b is refuted by an image, a pixel and a lane satisfying the hypotheses on which the masked
  word model's byte differs from the pixel model's lane, or by a byte of a channel `c ≥ 4` that
  the masked word model changes with `mask < 16`; on the CPU, by an image on which the host
  loop and the word function differ.
- H-c is refuted by an input and a lane whose mask bit is clear that changes.

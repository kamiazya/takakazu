import TilePattern.Model

/-!
# The tiled pattern on the channels of a mask

The masked model: that of `TilePattern.reference`, except that the byte at offset
`b = 4w + j` (modulo `2^32`) moves only if its channel `c = b % channels` (a divisor `0` read as
`1`) satisfies `c < 32` and bit `c` of `mask` is set (`channelOn`); every other byte is left as
it is. `referenceMasked` is the model written one byte at a time on natural numbers.

`programMasked` computes it with the same operations of the `u32` IR as `program`: the channel
is `b % c'` with the guarded divisor `c'`, and the mask bit is
`select(c < 32, (mask >> (c & 31)) & 1, 0)`, where the `& 31` lets the check prove the amount
below 32 (`Ir.Expr.below32`) and the comparison `c < 32` keeps a channel of 32 or more from
reading bit `c & 31` of the mask. The new byte is then `select(m == 0, v, nb)`, with `nb` the
byte of `program`.

The negative controls are programs of the same IR: `ignoresMask` moves every byte, as `program`
does; `noGuard` reads the mask bit as `(mask >> (c & 31)) & 1` without the comparison; both pass
the check and are refuted on an input (`ignoresMask_refuted`, `noGuard_refuted`). `unboundedShift`
shifts by `c` without the `& 31` and is rejected by the check (`unboundedShift_not_checked`).
-/

namespace TilePattern

open Evidentc

/-- Whether the bytes of channel `c` move: `c < 32` and bit `c` of `mask` is set. -/
def channelOn (mask c : Nat) : Bool := decide (c < 32) && mask.testBit c

/-- The new value of byte `j` of word `w`, moved only on a channel that `mask` selects. -/
def tileByteMasked (g0 g1 w channels mask width scale amp word j : Nat) : Nat :=
  if channelOn mask ((4 * w + j) % 2 ^ 32 % guard channels) then
    tileByte g0 g1 w channels width scale amp word j
  else word / 2 ^ (8 * j) % 256

/-- The masked reference: the new word, the four new bytes in little-endian order. -/
def referenceMasked (g0 g1 w channels mask width scale amp word : Nat) : Nat :=
  (List.range 4).foldl
    (fun acc j => acc + tileByteMasked g0 g1 w channels mask width scale amp word j * 2 ^ (8 * j)) 0

/-! ## The program -/

open Ir

/-- The statements of the loop body of `program` before its last one, which computes `nb`. -/
def byteStmts : List Stmt := [
  .decl "b" (.add (.shl (.var "w") 2) (.var "j")),
  .decl "pixel" (.div (.var "b") (nz (.var "channels"))),
  .decl "x" (.rem (.var "pixel") (nz (.var "width"))),
  .decl "y" (.div (.var "pixel") (nz (.var "width"))),
  .decl "k" (.add (.rem (.div (.var "x") (nz (.var "scale"))) (.lit 8))
    (.mul (.rem (.div (.var "y") (nz (.var "scale"))) (.lit 8)) (.lit 8))),
  .decl "bit" (.and (.shrBy (.select .lt (.var "k") (.lit 32) (.var "g0") (.var "g1"))
    (.and (.not (.var "k")) (.lit 31))) (.lit 1)),
  .decl "v" (.and (.shrBy (.var "word") (shiftOf (.var "j"))) (.lit 0xFF)),
  .decl "s" (.add (.var "v") (.var "a")),
  .decl "hi" (.select .lt (.var "s") (.lit 256) (.var "s") (.lit 255)),
  .decl "lo" (.select .lt (.var "v") (.var "a") (.lit 0) (.sub (.var "v") (.var "a"))),
  .decl "nb" (.select .eq (.var "bit") (.lit 0) (.var "lo") (.var "hi"))]

/-- The mask bit of the channel `c` of the byte, `0` or `1`, by the expression `on`. -/
def maskedStmts (on : Expr) : List Stmt := [
  .decl "c" (.rem (.var "b") (nz (.var "channels"))),
  .decl "m" on,
  .decl "nv" (.select .eq (.var "m") (.lit 0) (.var "v") (.var "nb")),
  .assign "acc" (.or (.var "acc") (.shlBy (.var "nv") (shiftOf (.var "j"))))]

/-- `select(c < 32, (mask >> (c & 31)) & 1, 0)`: bit `c` of the mask for `c < 32`, else `0`. -/
def maskBit : Expr :=
  .select .lt (.var "c") (.lit 32)
    (.and (.shrBy (.var "mask") (.and (.var "c") (.lit 31))) (.lit 1)) (.lit 0)

/-- The program with the mask bit computed by `on`; its parameters in the order of
`referenceMasked`. -/
def maskedWith (on : Expr) : Program where
  params := ["g0", "g1", "w", "channels", "mask", "width", "scale", "amp", "word"]
  body := [
    .decl "a" (.and (.var "amp") (.lit 0xFF)),
    .decl "acc" (.lit 0),
    .loop "j" 4 (byteStmts ++ maskedStmts on)]
  result := .var "acc"

/-- The masked program. -/
def programMasked : Program := maskedWith maskBit

theorem programMasked_checked : programMasked.checked = true := by decide

/-! ## Negative controls -/

/-- The mask ignored: the bit is `(mask & c) | 1`, never `0`, so every byte moves (the
expression reads `mask` and `c` so that the check finds every value read). -/
def ignoresMask : Program := maskedWith (.or (.and (.var "mask") (.var "c")) (.lit 1))

/-- The mask bit read as `(mask >> (c & 31)) & 1`, without the comparison `c < 32`: a channel
`c ≥ 32` reads bit `c & 31`. -/
def noGuard : Program :=
  maskedWith (.and (.shrBy (.var "mask") (.and (.var "c") (.lit 31))) (.lit 1))

/-- The mask shifted by `c` without the `& 31`. -/
def unboundedShift : Program :=
  maskedWith (.select .lt (.var "c") (.lit 32) (.and (.shrBy (.var "mask") (.var "c")) (.lit 1))
    (.lit 0))

theorem ignoresMask_checked : ignoresMask.checked = true := by decide

theorem noGuard_checked : noGuard.checked = true := by decide

/-- The check rejects the shift by the channel `c`, whose amount it cannot show below 32. -/
theorem unboundedShift_not_checked : unboundedShift.checked = false := by decide

/-- Whether the program `p` returns the masked reference on `args` (nine words). -/
def agreesMaskedOn (p : Program) (args : List Nat) : Bool :=
  match args with
  | [g0, g1, w, c, m, wd, s, a, word] =>
    p.eval (args.map (BitVec.ofNat 32)) ==
      some (BitVec.ofNat 32 (referenceMasked g0 g1 w c m wd s a word))
  | _ => false

/-- Known inputs of the masked function: an RGB, an RGBA and a five-channel image, with masks
that select some channels; the mask all ones and none; 33 and 40 channels, where channels 32
and more are never selected, with bit `c & 31` of the mask set; amplitudes 0 and 255; scale 0. -/
def knownMaskedInputs : List (List Nat) := [
  [0xAA55AA55, 0xAA55AA55, 0, 4, 0b0101, 16, 1, 16, 0x80808080],
  [0xAA55AA55, 0xAA55AA55, 1, 3, 0b010, 16, 2, 0x20, 0xFF01F00E],
  [0xFFFFFFFF, 0, 10, 5, 0b10110, 8, 1, 255, 0x01020304],
  [0x12345678, 0x9ABCDEF0, 7, 4, 0xFFFFFFFF, 8, 1, 7, 0xDEADBEEF],
  [0x12345678, 0x9ABCDEF0, 7, 4, 0, 8, 1, 7, 0xDEADBEEF],
  [0xFFFFFFFF, 0xFFFFFFFF, 8, 33, 0x00000001, 8, 0, 9, 0x10101010],
  [0, 0, 10, 40, 0xFFFFFFFF, 3, 3, 0, 0x7F80FF00]]

/-- The masked program returns the reference on the known inputs (evaluation in the kernel). -/
theorem programMasked_known : knownMaskedInputs.all (agreesMaskedOn programMasked) = true := by
  decide +kernel

/-- Word 8 of an image of 33 channels holds the bytes at offsets 32 to 35: channel 32 of pixel
0 and channels 0 to 2 of pixel 1. Every pattern bit is set and the mask has bit 0 only. -/
def guardInput : List Nat := [0xFFFFFFFF, 0xFFFFFFFF, 8, 33, 1, 8, 1, 9, 0x10101010]

/-- The program that ignores the mask moves the bytes of channels 1 and 2, which the mask does
not select: it does not realize the masked model. -/
theorem ignoresMask_refuted : agreesMaskedOn ignoresMask (knownMaskedInputs.head!) = false := by
  decide +kernel

/-- Without the comparison `c < 32`, the byte of channel 32 reads bit `32 & 31 = 0` of the mask,
which is set, and moves: the program does not realize the masked model, in which a channel of
32 or more never moves. The masked program agrees on the same input. -/
theorem noGuard_refuted :
    agreesMaskedOn noGuard guardInput = false ∧ agreesMaskedOn programMasked guardInput = true := by
  decide +kernel

end TilePattern

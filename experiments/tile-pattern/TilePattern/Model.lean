import Evidentc.Ir

/-!
# An 8×8 pattern tiled over the bytes of an image word

The model: an image is a sequence of bytes, `channels` bytes per pixel and `width` pixels per
row, packed four to a `u32` word, little-endian (byte `j` of word `w` is bits `8j` to `8j + 7`,
the byte at offset `4w + j`, as WGSL lays out a `u32` of an `array<u32>`, § 14.4.4 Internal
Layout of Values of the WGSL specification). A pattern of 8×8 bits is held in two words: bit
`k = px + 8 py` of the pattern (`px`, `py` from `0` to `7`) is bit `31 - k` of `g0` for `k < 32`
and bit `63 - k` of `g1` otherwise, so the first row is the top byte of `g0`. The pattern is
scaled by `scale` (each pattern cell covers `scale × scale` pixels) and tiled over the image.
For each byte of word `w`, at offset `b = 4w + j`, the pixel is `b / channels`, its column
`x = pixel % width` and row `y = pixel / width`, and the cell is
`k = (x / scale) % 8 + 8 ((y / scale) % 8)`. Where the pattern bit is set, the byte `v` becomes
`min(v + a, 255)`, and elsewhere `max(v - a, 0)`, with the amplitude `a` the low byte of `amp`:
every channel of a pixel is moved by the same amount, up or down. A divisor `channels`, `width`
or `scale` of `0` is read as `1`. The offset `4w + j` is taken modulo `2^32`, as `u32`
arithmetic does; it is the offset in the image only for `w < 2^30`.

`reference` is the model, written one byte at a time on natural numbers. `program` computes it
with the `u32` IR of the evidentc library (`Evidentc/Ir.lean`): a loop over the four bytes, the
quotients and remainders with `/` and `%` by a divisor guarded as `if d == 0 { 1 } else { d }`
(`Ir.Expr.nonZero`), the pattern bit as `(g >> ((!k) & 31)) & 1` with `g` the word `g0` or `g1`
chosen by `k < 32` (for `k < 64`, `(!k) & 31` is `31 - k` when `k < 32` and `63 - k` otherwise),
the byte as `(word >> sh) & 255` and its replacement as `nb << sh`, where the amount
`sh = (j << 3) & 24` is `8j` for the loop counter `j < 4`. The amounts of the shifts by an
expression are proven below 32 by the check (`Ir.Expr.below32`: an `&` with a literal below 32).
The saturating update is written without a branch: `v + a`, then `select` of it and `255` by
`v + a < 256`; `v - a`, the wrapping difference, and `select` of it and `0` by `v < a`.

What is proven here: the program passes the check (`program_checked`), and it returns the
reference on the inputs of `knownInputs` (`program_known`, by evaluation in the kernel). That
the program returns the reference on every input is proven in `TilePattern/Proof.lean`
(`program_eval`); it is also tested on the vectors of the generator (compiled Lean against
`reference`, and Python against both).
-/

namespace TilePattern

open Evidentc

/-- The divisor `d`, or `1` where `d` is `0`. -/
def guard (d : Nat) : Nat := if d = 0 then 1 else d

/-- Bit `k` of the 8×8 pattern held in `g0` and `g1`: bit `31 - k` of `g0` for `k < 32`, and bit
`63 - k` of `g1` otherwise. -/
def patternBit (g0 g1 k : Nat) : Bool :=
  if k < 32 then g0.testBit (31 - k) else g1.testBit (63 - k)

/-- The new value of byte `j` of word `w`. -/
def tileByte (g0 g1 w channels width scale amp word j : Nat) : Nat :=
  let b := (4 * w + j) % 2 ^ 32
  let pixel := b / guard channels
  let x := pixel % guard width
  let y := pixel / guard width
  let k := x / guard scale % 8 + 8 * (y / guard scale % 8)
  let v := word / 2 ^ (8 * j) % 256
  let a := amp % 256
  if patternBit g0 g1 k then min (v + a) 255 else v - a

/-- The reference: the new word, the four new bytes in little-endian order. -/
def reference (g0 g1 w channels width scale amp word : Nat) : Nat :=
  (List.range 4).foldl
    (fun acc j => acc + tileByte g0 g1 w channels width scale amp word j * 2 ^ (8 * j)) 0

/-! ## The program -/

open Ir

/-- `if d == 0 { 1 } else { d }`: a divisor that `Ir.Expr.nonZero` accepts. -/
def nz (d : Expr) : Expr := .select .eq d (.lit 0) (.lit 1) d

/-- `(j << 3) & 24`, the bit position `8j` of byte `j < 4`, below 32 by the mask. -/
def shiftOf (j : Expr) : Expr := .and (.shl j 3) (.lit 24)

/-- The program; its parameters in the order of `reference`. -/
def program : Program where
  params := ["g0", "g1", "w", "channels", "width", "scale", "amp", "word"]
  body := [
    .decl "a" (.and (.var "amp") (.lit 0xFF)),
    .decl "acc" (.lit 0),
    .loop "j" 4 [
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
      .decl "lo" (.select .lt (.var "v") (.var "a") (.lit 0)
        (.sub (.var "v") (.var "a"))),
      .decl "nb" (.select .eq (.var "bit") (.lit 0) (.var "lo") (.var "hi")),
      .assign "acc" (.or (.var "acc") (.shlBy (.var "nb") (shiftOf (.var "j"))))]]
  result := .var "acc"

theorem program_checked : program.checked = true := by decide

/-- The program with the amount of its last shift written `j << 3`, without the mask: the value
is the same (`j < 4`), but the check cannot show it below 32 (`Ir.Expr.below32`). -/
def unmasked : Program :=
  { program with body := program.body.map fun
      | .loop i n ss => .loop i n (ss.map fun
          | .assign n (.or acc (.shlBy nb _)) => .assign n (.or acc (.shlBy nb (.shl (.var "j") 3)))
          | s => s)
      | s => s }

/-- The check rejects the program whose shift amount is not proven below 32. -/
theorem unmasked_not_checked : unmasked.checked = false := by decide

/-- Whether the program `p` returns the reference on the arguments `args` (eight words). -/
def agreesOn (p : Program) (args : List Nat) : Bool :=
  match args with
  | [g0, g1, w, c, wd, s, a, word] =>
    p.eval (args.map (BitVec.ofNat 32)) == some (BitVec.ofNat 32 (reference g0 g1 w c wd s a word))
  | _ => false

/-- Whether `program` returns the reference on `args`. -/
def agrees (args : List Nat) : Bool := agreesOn program args

/-- Known inputs: a checkerboard pattern (`0xAA55AA55`, `0xAA55AA55`) on an RGBA image 16 pixels
wide, at scale 1 and 2, raising and lowering bytes and saturating at `255` and at `0`; the second half of the
pattern (`k ≥ 32`: one row of 8 pixels, row 5); zero divisors, read as `1`; and a word index whose
offset `4w + j` wraps modulo `2^32`. -/
def knownInputs : List (List Nat) := [
  [0xAA55AA55, 0xAA55AA55, 0, 4, 16, 1, 16, 0x80808080],
  [0xAA55AA55, 0xAA55AA55, 1, 4, 16, 2, 0x20, 0xFF01F00E],
  [0xFFFFFFFF, 0, 10, 1, 8, 1, 255, 0x01020304],
  [0x12345678, 0x9ABCDEF0, 10, 1, 8, 1, 7, 0xDEADBEEF],
  [0x12345678, 0x9ABCDEF0, 1000, 0, 0, 0, 7, 0xDEADBEEF],
  [0x0F0F0F0F, 0xF0F0F0F0, 0x40000001, 1, 3, 3, 0x1FF, 0x00FF00FF]]

/-- The program returns the reference on the known inputs (evaluation in the kernel). -/
theorem program_known : knownInputs.all agrees = true := by decide +kernel

end TilePattern

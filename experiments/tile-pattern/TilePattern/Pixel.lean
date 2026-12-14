import TilePattern.Proof

/-!
# The tiled pattern on the bytes of one pixel

The pixel model: the bytes (lanes) `j = 0..3` of `pixel`, little-endian, are the channels
`0..3` of the pixel at column `x` and row `y`. Every lane uses the pattern bit of the cell
`k = (x / scale) % 8 + 8 ((y / scale) % 8)` (`cellXY`, a `scale` of `0` read as `1`); lane `j`
moves as a byte of `TilePattern.reference` does if bit `j` of `mask` is set, and is left as it is
otherwise. Bits 4 to 31 of `mask` are not read. `referencePixel` is the model written one lane at
a time on natural numbers.

`programPixel` computes it with operations of the `u32` IR that `program` already uses: the cell
and the pattern bit once, before a loop over the four lanes, the lane as `(pixel >> ((j << 3) & 24)) & 255`,
the mask bit as `(mask >> (j & 31)) & 1` (the `& 31` lets the check prove the amount below 32;
for the loop counter `j < 4` it is `j`), and the new lane `select(m == 0, v, nb)`.

The negative controls are programs of the same IR: `swapsXY` takes the cell of `(y, x)`, and
`ignoresScale` the cell of `(x, y)` without dividing by `scale`. Both pass the check and are
refuted on an input (`swapsXY_refuted`, `ignoresScale_refuted`).

`programPixel_eval` proves that the program returns the model on every input, by the method of
`TilePattern/Proof.lean`. `maskedByte_eq_pixelLane` relates the model to the masked word model
`referenceMasked`: for a pixel at `x < width`, a lane `j < channels` with `j < 4` and the offset
`b = (y · width + x) · channels + j < 2^32`, byte `b % 4` of the masked word model on word `b / 4`
is lane `j` of the pixel model, where the image word and the pixel word hold the same byte.
`maskedByte_highChannel` adds that, with `mask < 16`, a byte of a channel `4` or more is left as it
is by the masked word model.
-/

namespace TilePattern

open Evidentc

/-! ## The model -/

/-- The pattern cell of the pixel at column `x` and row `y`. -/
def cellXY (x y scale : Nat) : Nat := x / guard scale % 8 + 8 * (y / guard scale % 8)

/-- The new value of lane `j` of the pixel at `(x, y)`, moved only where bit `j` of `mask` is
set. -/
def pixelLane (g0 g1 x y mask scale amp pixel j : Nat) : Nat :=
  let v := pixel / 2 ^ (8 * j) % 256
  let a := amp % 256
  if mask.testBit j then
    (if patternBit g0 g1 (cellXY x y scale) then min (v + a) 255 else v - a)
  else v

/-- The pixel reference: the new pixel word, the four new lanes in little-endian order. -/
def referencePixel (g0 g1 x y mask scale amp pixel : Nat) : Nat :=
  (List.range 4).foldl
    (fun acc j => acc + pixelLane g0 g1 x y mask scale amp pixel j * 2 ^ (8 * j)) 0

/-! ## The program -/

open Ir

/-- `(x / s) % 8 + ((y / s) % 8) * 8` with the guarded divisor `s` of `scale`. -/
def cellExpr (x y : Expr) : Expr :=
  .add (.rem (.div x (nz (.var "scale"))) (.lit 8))
    (.mul (.rem (.div y (nz (.var "scale"))) (.lit 8)) (.lit 8))

/-- The pixel program with the cell computed by `cell`; its parameters in the order of
`referencePixel`. -/
def pixelWith (cell : Expr) : Program where
  params := ["g0", "g1", "x", "y", "mask", "scale", "amp", "pixel"]
  body := [
    .decl "a" (.and (.var "amp") (.lit 0xFF)),
    .decl "k" cell,
    .decl "bit" (.and (.shrBy (.select .lt (.var "k") (.lit 32) (.var "g0") (.var "g1"))
      (.and (.not (.var "k")) (.lit 31))) (.lit 1)),
    .decl "acc" (.lit 0),
    .loop "j" 4 [
      .decl "v" (.and (.shrBy (.var "pixel") (shiftOf (.var "j"))) (.lit 0xFF)),
      .decl "s" (.add (.var "v") (.var "a")),
      .decl "hi" (.select .lt (.var "s") (.lit 256) (.var "s") (.lit 255)),
      .decl "lo" (.select .lt (.var "v") (.var "a") (.lit 0) (.sub (.var "v") (.var "a"))),
      .decl "nb" (.select .eq (.var "bit") (.lit 0) (.var "lo") (.var "hi")),
      .decl "m" (.and (.shrBy (.var "mask") (.and (.var "j") (.lit 31))) (.lit 1)),
      .decl "nv" (.select .eq (.var "m") (.lit 0) (.var "v") (.var "nb")),
      .assign "acc" (.or (.var "acc") (.shlBy (.var "nv") (shiftOf (.var "j"))))]]
  result := .var "acc"

/-- The pixel program. -/
def programPixel : Program := pixelWith (cellExpr (.var "x") (.var "y"))

theorem programPixel_checked : programPixel.checked = true := by decide

/-! ## Negative controls -/

/-- The cell of `(y, x)` in place of `(x, y)`. -/
def swapsXY : Program := pixelWith (cellExpr (.var "y") (.var "x"))

/-- The cell of `(x, y)` without the division by `scale`: the divisor is the guard of
`scale & 0`, which is `1` (the expression reads `scale` so that the check finds every value
read). -/
def ignoresScale : Program :=
  pixelWith (.add (.rem (.div (.var "x") (nz (.and (.var "scale") (.lit 0)))) (.lit 8))
    (.mul (.rem (.div (.var "y") (nz (.and (.var "scale") (.lit 0)))) (.lit 8)) (.lit 8)))

theorem swapsXY_checked : swapsXY.checked = true := by decide

theorem ignoresScale_checked : ignoresScale.checked = true := by decide

/-- Whether the program `p` returns the pixel reference on `args` (eight words). -/
def agreesPixelOn (p : Program) (args : List Nat) : Bool :=
  match args with
  | [g0, g1, x, y, m, s, a, pixel] =>
    p.eval (args.map (BitVec.ofNat 32)) ==
      some (BitVec.ofNat 32 (referencePixel g0 g1 x y m s a pixel))
  | _ => false

/-- Known inputs of the pixel function: the masks `0b0101`, `0b100`, `0b111`, `0b1111` and `0`;
a pixel on either side of a cell boundary at scale 3; scale 0 and 1000; the second half of the
pattern; the mask with every bit set; amplitudes 0 and 255 and saturation at 255 and at 0. -/
def knownPixelInputs : List (List Nat) := [
  [0xAA55AA55, 0xAA55AA55, 0, 0, 0b0101, 1, 16, 0x80808080],
  [0x80000000, 0, 2, 0, 0b100, 3, 0x20, 0xFF01F00E],
  [0x80000000, 0, 3, 0, 0b100, 3, 0x20, 0xFF01F00E],
  [0xFFFFFFFF, 0x0000FFFF, 5, 6, 0b111, 0, 255, 0x01020304],
  [0x12345678, 0x9ABCDEF0, 4000, 7000, 0b1111, 1000, 0, 0xDEADBEEF],
  [0x12345678, 0x9ABCDEF0, 7, 4, 0, 1, 7, 0xDEADBEEF],
  [0, 0xFFFFFFFF, 1, 7, 0xFFFFFFFF, 1, 0x1FF, 0x00FF00FF]]

/-- The pixel program returns the reference on the known inputs (evaluation in the kernel). -/
theorem programPixel_known : knownPixelInputs.all (agreesPixelOn programPixel) = true := by
  decide +kernel

/-- Only cell 1 is set (bit 30 of `g0`); the pixel `(1, 0)` is in cell 1 and moves up, while the
cell of `(0, 1)` is 8, whose bit is clear. -/
def swapInput : List Nat := [0x40000000, 0, 1, 0, 1, 1, 16, 0x80]

/-- Only cell 0 is set; the pixel `(1, 0)` at scale 2 is in cell 0, while without the division
by the scale it is in cell 1. -/
def scaleInput : List Nat := [0x80000000, 0, 1, 0, 1, 2, 16, 0x80]

/-- The program that swaps `x` and `y` does not realize the pixel model; the pixel program
agrees on the same input. -/
theorem swapsXY_refuted :
    agreesPixelOn swapsXY swapInput = false ∧ agreesPixelOn programPixel swapInput = true := by
  decide +kernel

/-- The program that ignores the scale does not realize the pixel model; the pixel program
agrees on the same input. -/
theorem ignoresScale_refuted :
    agreesPixelOn ignoresScale scaleInput = false ∧
      agreesPixelOn programPixel scaleInput = true := by
  decide +kernel

/-! ## The words the program computes -/

/-- The cell of `(x, y)`, as the program computes it. -/
def cellXYW (x y scale : BitVec 32) : BitVec 32 :=
  x / nzW scale % 8 + y / nzW scale % 8 * 8

/-- The new lane `j`, from the pattern bit `bit` and the amplitude `a`. -/
def laneW (bit mask a pixel j : BitVec 32) : BitVec 32 :=
  if (mask >>> (j &&& 31).toNat) &&& 1 == 0 then byteW pixel j else satW bit (byteW pixel j) a

/-- The environment of `programPixel` in its loop, outside the body. -/
def envPixel (acc bit k a g0 g1 x y mask scale amp pixel : BitVec 32) : Ir.Env :=
  [("acc", true, acc), ("bit", true, bit), ("k", true, k), ("a", true, a), ("g0", false, g0),
   ("g1", false, g1), ("x", false, x), ("y", false, y), ("mask", false, mask),
   ("scale", false, scale), ("amp", false, amp), ("pixel", false, pixel)]

/-- The loop body of `programPixel`. -/
def pixelBody : List Ir.Stmt := match programPixel.body with
  | [_, _, _, _, .loop _ _ body] => body
  | _ => []

theorem iterPixel (acc bit k a g0 g1 x y mask scale amp pixel : BitVec 32) (n : Nat) :
    Ir.loopIter "j" pixelBody n (envPixel acc bit k a g0 g1 x y mask scale amp pixel) =
    some (envPixel (acc ||| laneW bit mask a pixel (BitVec.ofNat 32 n) <<<
      ((BitVec.ofNat 32 n <<< 3) &&& 24).toNat) bit k a g0 g1 x y mask scale amp pixel) :=
  rfl

theorem loopPixel (bit k a g0 g1 x y mask scale amp pixel : BitVec 32) (n : Nat) :
    forRange (Ir.loopIter "j" pixelBody) n (envPixel 0 bit k a g0 g1 x y mask scale amp pixel) =
    some (envPixel (accW (laneW bit mask a pixel) n) bit k a g0 g1 x y mask scale amp pixel) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forRange_succ, ih, Option.bind_some, iterPixel]; rfl

/-! ## From words to natural numbers -/

theorem cellXYW_toNat (x y scale : BitVec 32) :
    (cellXYW x y scale).toNat = cellXY x.toNat y.toNat scale.toNat := by
  unfold cellXYW cellXY
  have h8 : (8 : BitVec 32).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv, nzW_toNat,
    h8]
  omega

theorem cellXY_lt (x y scale : Nat) : cellXY x y scale < 64 := by unfold cellXY; omega

theorem laneAmount_toNat (j : Nat) (hj : j < 4) : (BitVec.ofNat 32 j &&& 31).toNat = j := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem pixelLane_lt (g0 g1 x y mask scale amp pixel j : Nat) :
    pixelLane g0 g1 x y mask scale amp pixel j < 256 := by
  unfold pixelLane
  simp only
  split
  · split <;> omega
  · omega

theorem laneW_toNat (g0 g1 x y mask scale amp pixel : BitVec 32) (j : Nat) (hj : j < 4) :
    (laneW (patBitW g0 g1 (cellXYW x y scale)) mask (amp &&& 0xFF) pixel
        (BitVec.ofNat 32 j)).toNat =
      pixelLane g0.toNat g1.toNat x.toNat y.toNat mask.toNat scale.toNat amp.toNat pixel.toNat j := by
  have hv := byteW_toNat pixel j hj
  have ha := amp_toNat amp
  unfold laneW pixelLane
  rw [laneAmount_toNat j hj, bitW_beq]
  cases mask.toNat.testBit j
  · simp only [Bool.not_false, if_true, if_false, Bool.false_eq_true]
    exact hv
  · simp only [Bool.not_true, if_true, if_false, Bool.false_eq_true]
    rw [satW_toNat _ _ _ (by rw [hv]; omega) (by rw [ha]; omega),
      patBitW_eq _ _ _ (by rw [cellXYW_toNat]; exact cellXY_lt ..), cellXYW_toNat, hv, ha]
    split <;> simp_all

/-! ## The program -/

/-- `programPixel` returns `referencePixel` on every eight words. -/
theorem programPixel_eval (g0 g1 x y mask scale amp pixel : BitVec 32) :
    programPixel.eval [g0, g1, x, y, mask, scale, amp, pixel] =
      some (BitVec.ofNat 32 (referencePixel g0.toNat g1.toNat x.toNat y.toNat mask.toNat
        scale.toNat amp.toNat pixel.toNat)) := by
  have hp : programPixel.params.Nodup ∧
      [g0, g1, x, y, mask, scale, amp, pixel].length = programPixel.params.length :=
    ⟨by decide, rfl⟩
  let k := cellXYW x y scale
  let bit := patBitW g0 g1 k
  have hexec : Ir.execStmts (Ir.paramEnv programPixel.params
      [g0, g1, x, y, mask, scale, amp, pixel]) programPixel.body =
      some (envPixel (accW (laneW bit mask (amp &&& 0xFF) pixel) 4) bit k (amp &&& 0xFF)
        g0 g1 x y mask scale amp pixel) := by
    have hd : Ir.execStmts (Ir.paramEnv programPixel.params [g0, g1, x, y, mask, scale, amp, pixel])
        (programPixel.body.take 4) =
        some (envPixel 0 bit k (amp &&& 0xFF) g0 g1 x y mask scale amp pixel) := rfl
    have hb : programPixel.body = programPixel.body.take 4 ++ [.loop "j" 4 pixelBody] := rfl
    rw [hb, Ir.execStmts_append, hd, Option.bind_some]
    simp only [Ir.execStmts]
    rw [Ir.Stmt.exec_loop, loopPixel]
    rfl
  rw [Ir.Program.eval, if_pos hp, hexec]
  show some (accW _ 4) = _
  apply congrArg some
  apply BitVec.eq_of_toNat_eq
  let t := pixelLane g0.toNat g1.toNat x.toNat y.toNat mask.toNat scale.toNat amp.toNat
    pixel.toNat
  have ht : ∀ j, t j < 256 := fun j => pixelLane_lt ..
  rw [accW_toNat _ t ht (fun j hj => laneW_toNat g0 g1 x y mask scale amp pixel j hj) 4
    (by decide), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (partialSum_lt t ht 4)).symm

/-- Lane `j` of the pixel reference is the new lane `j`. -/
theorem referencePixel_lane (g0 g1 x y mask scale amp pixel j : Nat) (hj : j < 4) :
    referencePixel g0 g1 x y mask scale amp pixel / 2 ^ (8 * j) % 256 =
      pixelLane g0 g1 x y mask scale amp pixel j := by
  have h0 := pixelLane_lt g0 g1 x y mask scale amp pixel 0
  have h1 := pixelLane_lt g0 g1 x y mask scale amp pixel 1
  have h2 := pixelLane_lt g0 g1 x y mask scale amp pixel 2
  have h3 := pixelLane_lt g0 g1 x y mask scale amp pixel 3
  have hr : referencePixel g0 g1 x y mask scale amp pixel =
      pixelLane g0 g1 x y mask scale amp pixel 0 +
      pixelLane g0 g1 x y mask scale amp pixel 1 * 256 +
      pixelLane g0 g1 x y mask scale amp pixel 2 * 65536 +
      pixelLane g0 g1 x y mask scale amp pixel 3 * 16777216 := by
    show partialSum _ 4 = _
    simp only [partialSum_succ]
    show 0 + _ * 1 + _ * 256 + _ * 65536 + _ * 16777216 = _
    omega
  rw [hr]
  match j, hj with
  | 0, _ => show (_ : Nat) / 1 % 256 = _; omega
  | 1, _ => show (_ : Nat) / 256 % 256 = _; omega
  | 2, _ => show (_ : Nat) / 65536 % 256 = _; omega
  | 3, _ => show (_ : Nat) / 16777216 % 256 = _; omega

/-! ## Lanes the mask does not select -/

/-- A lane whose bit of `mask` is clear is left unchanged by the pixel model. -/
theorem referencePixel_unselected (g0 g1 x y mask scale amp pixel j : Nat) (hj : j < 4)
    (h : mask.testBit j = false) :
    referencePixel g0 g1 x y mask scale amp pixel / 2 ^ (8 * j) % 256 =
      pixel / 2 ^ (8 * j) % 256 := by
  rw [referencePixel_lane _ _ _ _ _ _ _ _ _ hj]
  unfold pixelLane
  rw [h]
  rfl

/-- The pixel program returns a word whose lane `j` is lane `j` of `pixel` wherever bit `j` of
`mask` is clear. -/
theorem programPixel_unselected (g0 g1 x y mask scale amp pixel : BitVec 32) (j : Nat)
    (hj : j < 4) (h : mask.toNat.testBit j = false) :
    ∃ r, programPixel.eval [g0, g1, x, y, mask, scale, amp, pixel] = some r ∧
      r.toNat / 2 ^ (8 * j) % 256 = pixel.toNat / 2 ^ (8 * j) % 256 := by
  refine ⟨_, programPixel_eval .., ?_⟩
  have hlt : referencePixel g0.toNat g1.toNat x.toNat y.toNat mask.toNat scale.toNat amp.toNat
      pixel.toNat < 2 ^ 32 :=
    partialSum_lt _ (fun j => pixelLane_lt ..) 4
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact referencePixel_unselected _ _ _ _ _ _ _ _ _ hj h

/-! ## The pixel model and the masked word model -/

/-- The offset `b = (y · width + x) · channels + c` of channel `c` of the pixel at column `x`
and row `y`, below `2^32`, as the masked word model reads it from word `b / 4` and byte `b % 4`:
the offset itself, its channel `c`, and its pixel's column `x` and row `y`. -/
theorem offset_split (channels width x y c : Nat) (hx : x < width) (hc : c < channels)
    (hb : (y * width + x) * channels + c < 2 ^ 32) :
    let b := (y * width + x) * channels + c
    (4 * (b / 4) + b % 4) % 2 ^ 32 = b ∧ b % guard channels = c ∧
      b / guard channels % guard width = x ∧ b / guard channels / guard width = y := by
  intro b
  have hgc : guard channels = channels := by unfold guard; split <;> omega
  have hgw : guard width = width := by unfold guard; split <;> omega
  have hc0 : 0 < channels := by omega
  have hw0 : 0 < width := by omega
  have hb' : b = c + (y * width + x) * channels := by omega
  have hdiv : b / channels = y * width + x := by
    rw [hb', Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : b % channels = c := by
    rw [hb', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have hp : y * width + x = x + y * width := by omega
  rw [hgc, hgw, hdiv, hp, Nat.add_mul_div_right _ _ hw0, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
  exact ⟨by omega, hmod, rfl, by omega⟩

/-- The bridge: for an image of `channels` bytes per pixel and `width` pixels per row, the pixel
at column `x < width` and row `y`, a lane `j` below `channels` and below 4, and the offset
`b = (y · width + x) · channels + j < 2^32`, byte `b % 4` of the masked word model on word
`b / 4` is lane `j` of the pixel model on that pixel, where byte `b % 4` of `word` and lane `j`
of `pixel` are the same byte. -/
theorem maskedByte_eq_pixelLane (g0 g1 channels mask width scale amp x y j word pixel : Nat)
    (hx : x < width) (hj : j < channels) (hj4 : j < 4)
    (hb : (y * width + x) * channels + j < 2 ^ 32)
    (hv : word / 2 ^ (8 * (((y * width + x) * channels + j) % 4)) % 256 =
      pixel / 2 ^ (8 * j) % 256) :
    referenceMasked g0 g1 (((y * width + x) * channels + j) / 4) channels mask width scale amp
        word / 2 ^ (8 * (((y * width + x) * channels + j) % 4)) % 256 =
      referencePixel g0 g1 x y mask scale amp pixel / 2 ^ (8 * j) % 256 := by
  obtain ⟨h1, h2, h3, h4⟩ := offset_split channels width x y j hx hj hb
  rw [referenceMasked_byte _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)),
    referencePixel_lane _ _ _ _ _ _ _ _ _ hj4]
  generalize (y * width + x) * channels + j = b at *
  unfold tileByteMasked tileByte pixelLane
  have hon : channelOn mask j = mask.testBit j := by
    unfold channelOn; simp [show j < 32 by omega]
  simp only [h1, h2, h3, h4, hon, hv]
  rfl

/-- With `mask < 16`, the masked word model leaves unchanged every byte of a channel `c ≥ 4`:
the byte at offset `b = (y · width + x) · channels + c < 2^32`, byte `b % 4` of word `b / 4`. -/
theorem maskedByte_highChannel (g0 g1 channels mask width scale amp x y c word : Nat)
    (hm : mask < 16) (hx : x < width) (hc : c < channels) (hc4 : 4 ≤ c)
    (hb : (y * width + x) * channels + c < 2 ^ 32) :
    referenceMasked g0 g1 (((y * width + x) * channels + c) / 4) channels mask width scale amp
        word / 2 ^ (8 * (((y * width + x) * channels + c) % 4)) % 256 =
      word / 2 ^ (8 * (((y * width + x) * channels + c) % 4)) % 256 := by
  obtain ⟨h1, h2, -, -⟩ := offset_split channels width x y c hx hc hb
  generalize (y * width + x) * channels + c = b at *
  apply referenceMasked_unselected _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide))
  rw [h1, h2]
  have hlt : mask < 2 ^ c :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hc4 : 2 ^ 4 ≤ 2 ^ c)
  unfold channelOn
  rw [Nat.testBit_lt_two_pow hlt]
  simp

end TilePattern

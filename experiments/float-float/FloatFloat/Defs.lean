import TwoSum
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Float-float arithmetic: definitions

A float-float value is a pair `(hi, lo)` of binary32 bit patterns that denotes the exact sum
`hi + lo` (in units of `2^-149`, `value hi lo = signedUnits hi + signedUnits lo`). It is
*normalized* (`Normalized`) when both parts are finite and `hi` is the sum rounded to nearest,
`hi = fl(hi + lo)`, that is `hi = rn(hi + lo)` on the integer grid of `TwoSum.Round`; then `|lo| ≤ u·|hi + lo|` with
`u = 2^-24`, so `lo` holds the next 24 bits below `hi`, and the pair carries a significand
of about 48 bits (more where `lo` is far below `hi`, see the README). The pair is not an IEEE
754 binary64 value: neither set of values contains the other (`FloatFloat.Proof.Controls`).

The operations, over every binary32 interface `ops` (`Evidentc.Binary32Ops`):

* `twoSum ops a b = (a + b, e)` with TwoSum's error term (`TwoSum.twoSumErr`, six operations).
* `add`: the accurate addition of the literature (Joldes, Muller and Popescu 2017,
  Algorithm 6, "AccurateDWPlusDW"; Bailey's QD library calls it the IEEE-style addition),
  `(sh, sl) = TwoSum(xh, yh)`, `(th, tl) = TwoSum(xl, yl)`, `c = sl + th`,
  `(vh, vl) = TwoSum(sh, c)`, `w = tl + vl`, `(zh, zl) = TwoSum(vh, w)`. The two
  renormalizations use TwoSum where the literature uses FastTwoSum: FastTwoSum needs
  `|c| ≤ |sh|` and `|w| ≤ |vh|`, which fail when `xh + yh` or `sh + c` cancels to zero, and its
  exactness under the weaker exponent condition is not proven in `experiments/two-sum`. That
  costs 6 operations: 26 instead of 20.
* `addSloppy`: the "sloppy" addition (Bailey's QD, `sloppy_add`; Joldes, Muller and Popescu,
  Algorithm 5), which adds the low parts with one rounded `+` instead of TwoSum. Its relative
  error is unbounded when the operands have opposite signs; a negative control only.
* `addNaive`: the pair of the rounded sums of the high and of the low parts, without
  renormalization; a negative control only.
* `mulWith ops prodErr`: the product of Joldes, Muller and Popescu's Algorithm 10
  ("DWTimesDW1") with the error term of `xh · yh` given by `prodErr` (TwoProd), and TwoSum in
  place of FastTwoSum for the last step: `ch = xh · yh`, `cl1 = prodErr xh yh`,
  `tl1 = xh · yl`, `tl2 = xl · yh`, `cl2 = tl1 + tl2`, `cl3 = cl1 + cl2`,
  `(zh, zl) = TwoSum(ch, cl3)`. `xl · yl` is dropped. `mulFma` takes the error term from the
  fused multiply-add of `TwoSum.TwoProd` (proven exact there; the shared IR has none), and
  `mulDekker` from Dekker's TwoProd with Veltkamp's splitting (`TwoSum.dekkerErr`, proven exact on a
  range in `experiments/two-sum`, `TwoSum.dekker_exact`), which the generated code uses.

Division is not defined: see the README.

`addHiProgram`, `addLoProgram`, `mulHiProgram` and `mulLoProgram` are `add` and `mulDekker`
as `f32` programs of the shared IR, one per part, since a program returns one `f32`; each
program's value over every binary32 interface is the part (`addHiProgram_evalWith` and the
others, by `rfl`), and the Rust and WGSL ASTs that the checked lowerings print return it
(`addLoRust_evalF32` and the others).

This module depends on Lean core, evidentc and `experiments/two-sum` only, so the generator
compiles no mathlib code.
-/

set_option exponentiation.threshold 512

namespace FloatFloat

open Evidentc Evidentc.Ir Evidentc.Binary32

section Generic

variable {F : Type} (ops : Binary32Ops F)

/-- TwoSum as a pair: the rounded sum and its error term. -/
def twoSum (a b : F) : F × F := (ops.add a b, TwoSum.twoSumErr ops a b)

/-- The accurate float-float addition (Algorithm 6 of Joldes, Muller and Popescu, with TwoSum
for both renormalizations). -/
def add (xh xl yh yl : F) : F × F :=
  let s := twoSum ops xh yh
  let t := twoSum ops xl yl
  let c := ops.add s.2 t.1
  let v := twoSum ops s.1 c
  let w := ops.add t.2 v.2
  twoSum ops v.1 w

/-- The sloppy addition: the low parts added with one rounding. A negative control. -/
def addSloppy (xh xl yh yl : F) : F × F :=
  let s := twoSum ops xh yh
  let v := ops.add xl yl
  let w := ops.add s.2 v
  twoSum ops s.1 w

/-- High and low parts added separately, without renormalization. A negative control. -/
def addNaive (xh xl yh yl : F) : F × F := (ops.add xh yh, ops.add xl yl)

/-- The float-float product with the error term of `xh · yh` from `prodErr`. -/
def mulWith (prodErr : F → F → F) (xh xl yh yl : F) : F × F :=
  let ch := ops.mul xh yh
  let cl1 := prodErr xh yh
  let tl1 := ops.mul xh yl
  let tl2 := ops.mul xl yh
  let cl2 := ops.add tl1 tl2
  let cl3 := ops.add cl1 cl2
  twoSum ops ch cl3

/-- The product with Dekker's TwoProd (Veltkamp's splitting), as the generated code computes it. -/
def mulDekker (xh xl yh yl : F) : F × F := mulWith ops (TwoSum.dekkerErr ops) xh xl yh yl

end Generic

/-- The product with TwoProd by the fused multiply-add of `TwoSum.TwoProd`, in the model. -/
def mulFma (xh xl yh yl : BitVec 32) : BitVec 32 × BitVec 32 :=
  mulWith rne TwoSum.twoProdErr xh xl yh yl

/-- The exact value of the pair, in units of `2^-149`. -/
def value (h l : BitVec 32) : Int := signedUnits h + signedUnits l

/-- A normalized pair: both parts finite, and `hi` is the sum `hi + lo` rounded to nearest,
ties to even (a finite `Binary32.add h l` with the value of `h`; `TwoSum.add_rn` makes this
`TwoSum.rn (hi + lo) = hi` on the grid). Written with `Binary32.add`, which the kernel
evaluates, rather than with `TwoSum.rn`, whose `Nat.log2` it does not. -/
def Normalized (h l : BitVec 32) : Bool :=
  isFinite h && isFinite l && isFinite (Binary32.add h l) && signedUnits (Binary32.add h l) == signedUnits h

/-- `|z − s| ≤ 2^-k · |s|`, as integers. -/
def Within (k : Nat) (z s : Int) : Bool := (2 ^ k : Int) * (z - s).natAbs ≤ s.natAbs

/-- `n` units of `2^-149` are a binary64 value: zero, or `n = m · 2^j` with `|m| < 2^53`.
(Every such value lies far inside the exponent range of binary64, whose subnormals reach
`2^-1074`.) -/
def RepB64 (n : Int) : Bool :=
  n == 0 || (List.range 300).any fun j => n.natAbs % 2 ^ j == 0 && n.natAbs / 2 ^ j < 2 ^ 53

/-! ## The programs of the shared IR -/

/-- The parameters of every program: the two pairs. -/
def params : List (String × Ty) := [("xh", .f32), ("xl", .f32), ("yh", .f32), ("yl", .f32)]

/-- The declarations of the addition up to `vh` and `w`: TwoSum of `xh`, `yh` into `sh`, `sl`
(intermediates `sap`, `sbp`, `sda`, `sdb`), TwoSum of `xl`, `yl` into `th`, `tl`, `c`, TwoSum
of `sh`, `c` into `vh`, `vl`, and `w`. -/
def addDecls : List (String × FExpr) :=
  [("sh", .add (.var "xh") (.var "yh")), ("sap", .sub (.var "sh") (.var "yh")),
    ("sbp", .sub (.var "sh") (.var "sap")), ("sda", .sub (.var "xh") (.var "sap")),
    ("sdb", .sub (.var "yh") (.var "sbp")), ("sl", .add (.var "sda") (.var "sdb")),
    ("th", .add (.var "xl") (.var "yl")), ("tap", .sub (.var "th") (.var "yl")),
    ("tbp", .sub (.var "th") (.var "tap")), ("tda", .sub (.var "xl") (.var "tap")),
    ("tdb", .sub (.var "yl") (.var "tbp")), ("tl", .add (.var "tda") (.var "tdb")),
    ("c", .add (.var "sl") (.var "th")),
    ("vh", .add (.var "sh") (.var "c")), ("vap", .sub (.var "vh") (.var "c")),
    ("vbp", .sub (.var "vh") (.var "vap")), ("vda", .sub (.var "sh") (.var "vap")),
    ("vdb", .sub (.var "c") (.var "vbp")), ("vl", .add (.var "vda") (.var "vdb")),
    ("w", .add (.var "tl") (.var "vl"))]

/-- `ff_add_hi`: the high part of the sum, `vh + w`. -/
def addHiProgram : F32Program where
  params := params
  body := []
  decls := addDecls
  result := .add (.var "vh") (.var "w")

/-- `ff_add_lo`: the low part of the sum, TwoSum's error term of `vh + w`. -/
def addLoProgram : F32Program where
  params := params
  body := []
  decls := addDecls ++ [("zh", .add (.var "vh") (.var "w")), ("zap", .sub (.var "zh") (.var "w")),
    ("zbp", .sub (.var "zh") (.var "zap")), ("zda", .sub (.var "vh") (.var "zap")),
    ("zdb", .sub (.var "w") (.var "zbp"))]
  result := .add (.var "zda") (.var "zdb")

/-- The declarations of the product up to `ch` and `cl3`: Dekker's TwoProd of `xh · yh`
(Veltkamp's splitting with `4097`), the cross products and their sums. -/
def mulDecls : List (String × FExpr) :=
  [("ch", .mul (.var "xh") (.var "yh")),
    ("ca", .mul (.lit 4097 0) (.var "xh")), ("ah", .sub (.var "ca") (.sub (.var "ca") (.var "xh"))),
    ("al", .sub (.var "xh") (.var "ah")),
    ("cb", .mul (.lit 4097 0) (.var "yh")), ("bh", .sub (.var "cb") (.sub (.var "cb") (.var "yh"))),
    ("bl", .sub (.var "yh") (.var "bh")),
    ("cl1", .add (.add (.add (.sub (.mul (.var "ah") (.var "bh")) (.var "ch"))
      (.mul (.var "ah") (.var "bl"))) (.mul (.var "al") (.var "bh"))) (.mul (.var "al") (.var "bl"))),
    ("tl1", .mul (.var "xh") (.var "yl")), ("tl2", .mul (.var "xl") (.var "yh")),
    ("cl2", .add (.var "tl1") (.var "tl2")), ("cl3", .add (.var "cl1") (.var "cl2"))]

/-- `ff_mul_hi`: the high part of the product, `ch + cl3`. -/
def mulHiProgram : F32Program where
  params := params
  body := []
  decls := mulDecls
  result := .add (.var "ch") (.var "cl3")

/-- `ff_mul_lo`: the low part of the product, TwoSum's error term of `ch + cl3`. -/
def mulLoProgram : F32Program where
  params := params
  body := []
  decls := mulDecls ++ [("zh", .add (.var "ch") (.var "cl3")), ("zap", .sub (.var "zh") (.var "cl3")),
    ("zbp", .sub (.var "zh") (.var "zap")), ("zda", .sub (.var "ch") (.var "zap")),
    ("zdb", .sub (.var "cl3") (.var "zbp"))]
  result := .add (.var "zda") (.var "zdb")

theorem addHiProgram_checked : addHiProgram.checked = true := by decide
theorem addLoProgram_checked : addLoProgram.checked = true := by decide
theorem mulHiProgram_checked : mulHiProgram.checked = true := by decide
theorem mulLoProgram_checked : mulLoProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

theorem addHiProgram_evalWith (xh xl yh yl : F) :
    addHiProgram.evalWith ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).1 :=
  rfl

theorem addLoProgram_evalWith (xh xl yh yl : F) :
    addLoProgram.evalWith ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).2 :=
  rfl

theorem mulHiProgram_evalWith (xh xl yh yl : F) :
    mulHiProgram.evalWith ops [.inr xh, .inr xl, .inr yh, .inr yl] =
      some (mulDekker ops xh xl yh yl).1 :=
  rfl

theorem mulLoProgram_evalWith (xh xl yh yl : F) :
    mulLoProgram.evalWith ops [.inr xh, .inr xl, .inr yh, .inr yl] =
      some (mulDekker ops xh xl yh yl).2 :=
  rfl

end Value

/-! ## The emitted functions -/

def addHiName : String := "ff_add_hi"
def addLoName : String := "ff_add_lo"
def mulHiName : String := "ff_mul_hi"
def mulLoName : String := "ff_mul_lo"

def addHiRust : Rust.F32FnDef := addHiProgram.toRust addHiName
def addLoRust : Rust.F32FnDef := addLoProgram.toRust addLoName
def mulHiRust : Rust.F32FnDef := mulHiProgram.toRust mulHiName
def mulLoRust : Rust.F32FnDef := mulLoProgram.toRust mulLoName
def addHiWgsl : Wgsl.F32FnDef := addHiProgram.toWgsl addHiName
def addLoWgsl : Wgsl.F32FnDef := addLoProgram.toWgsl addLoName
def mulHiWgsl : Wgsl.F32FnDef := mulHiProgram.toWgsl mulHiName
def mulLoWgsl : Wgsl.F32FnDef := mulLoProgram.toWgsl mulLoName

theorem addHi_toRust? : addHiProgram.toRust? addHiName = .ok addHiRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos addHiProgram_checked]; rfl
theorem addLo_toRust? : addLoProgram.toRust? addLoName = .ok addLoRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos addLoProgram_checked]; rfl
theorem mulHi_toRust? : mulHiProgram.toRust? mulHiName = .ok mulHiRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos mulHiProgram_checked]; rfl
theorem mulLo_toRust? : mulLoProgram.toRust? mulLoName = .ok mulLoRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos mulLoProgram_checked]; rfl
theorem addHi_toWgsl? : addHiProgram.toWgsl? addHiName = .ok addHiWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos addHiProgram_checked]; rfl
theorem addLo_toWgsl? : addLoProgram.toWgsl? addLoName = .ok addLoWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos addLoProgram_checked]; rfl
theorem mulHi_toWgsl? : mulHiProgram.toWgsl? mulHiName = .ok mulHiWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos mulHiProgram_checked]; rfl
theorem mulLo_toWgsl? : mulLoProgram.toWgsl? mulLoName = .ok mulLoWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos mulLoProgram_checked]; rfl

section Lowered

variable {F : Type} (ops : Binary32Ops F) (xh xl yh yl : F)

/-! Each Rust and WGSL AST returns its part of the sum or of the product over every binary32
interface. -/

theorem addHiRust_evalF32 :
    addHiRust.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).1 := by
  rw [Ir.F32Program.toRust?_eval ops addHiName addHiProgram addHiRust addHi_toRust?, addHiProgram_evalWith]

theorem addLoRust_evalF32 :
    addLoRust.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).2 := by
  rw [Ir.F32Program.toRust?_eval ops addLoName addLoProgram addLoRust addLo_toRust?, addLoProgram_evalWith]

theorem mulHiRust_evalF32 :
    mulHiRust.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (mulDekker ops xh xl yh yl).1 := by
  rw [Ir.F32Program.toRust?_eval ops mulHiName mulHiProgram mulHiRust mulHi_toRust?, mulHiProgram_evalWith]

theorem mulLoRust_evalF32 :
    mulLoRust.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (mulDekker ops xh xl yh yl).2 := by
  rw [Ir.F32Program.toRust?_eval ops mulLoName mulLoProgram mulLoRust mulLo_toRust?, mulLoProgram_evalWith]

theorem addHiWgsl_evalF32 :
    addHiWgsl.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops addHiName addHiProgram addHiWgsl addHi_toWgsl?, addHiProgram_evalWith]

theorem addLoWgsl_evalF32 :
    addLoWgsl.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (add ops xh xl yh yl).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops addLoName addLoProgram addLoWgsl addLo_toWgsl?, addLoProgram_evalWith]

theorem mulHiWgsl_evalF32 :
    mulHiWgsl.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (mulDekker ops xh xl yh yl).1 := by
  rw [Ir.F32Program.toWgsl?_eval ops mulHiName mulHiProgram mulHiWgsl mulHi_toWgsl?, mulHiProgram_evalWith]

theorem mulLoWgsl_evalF32 :
    mulLoWgsl.evalF32 ops [.inr xh, .inr xl, .inr yh, .inr yl] = some (mulDekker ops xh xl yh yl).2 := by
  rw [Ir.F32Program.toWgsl?_eval ops mulLoName mulLoProgram mulLoWgsl mulLo_toWgsl?, mulLoProgram_evalWith]

end Lowered

/-- No `+`, `-` or `*` of the four WGSL ASTs is a const-expression. -/
theorem wgsl_noConstArith :
    addHiWgsl.noConstArith = true ∧ addLoWgsl.noConstArith = true ∧
      mulHiWgsl.noConstArith = true ∧ mulLoWgsl.noConstArith = true :=
  ⟨Ir.F32Program.toWgsl?_noConstArith _ _ _ addHi_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ addLo_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ mulHi_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ mulLo_toWgsl?⟩

end FloatFloat

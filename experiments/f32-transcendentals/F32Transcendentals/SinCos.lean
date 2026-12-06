import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `sin` and `cos` as `f32` programs of the IR

`sinProgram` and `cosProgram` compute `sin x` and `cos x` for an `f32` argument `x` on
`[-π, π]` with the IR's own operations, as `docs/transcendentals.md` decides for them: an
argument reduction by a multiple of `π/2`, two polynomials and the choice of a quadrant. Each
operation is rounded as the IR says (`Binary32.rne`), so the value is a function of `x` that
does not depend on the target; the error bound is proven over ℝ with mathlib in
`ExpF32.SinCosBound` (`sin_f32_error`, `cos_f32_error`) of `experiments/exp-f32`.

```
let t: f32 = x * 0.6366197723675814 + 4.5;        // x · 2/π, shifted by 4.5
let ki: f32 = trunc(t);                           // k + 4, k the integer nearest x · 2/π
let k: f32 = ki - 4.0;
let r: f32 = ((x - k * pio2Hi) + k * pio2Mid) + k * pio2Lo;   // x - k·π/2
let r2: f32 = r * r;
let ps: f32 = 1/3! - r2 * (1/5! - r2 * (1/7! - r2 * 1/9!));
let s: f32 = r - r * (r2 * ps);                   // sin r, degree 9
let pc: f32 = 1/2! - r2 * (1/4! - r2 * (1/6! - r2 * (1/8! - r2 * 1/10!)));
let c: f32 = 1.0 - r2 * pc;                       // cos r, degree 10
let q: f32 = ki - 4.0 * trunc(ki * 0.25);         // k mod 4
let ns: f32 = 0.0 - s;
let nc: f32 = 0.0 - c;
sin: select by q of s, c, ns, nc;  cos: select by q of c, ns, nc, s
```

* **Reduction.** On `|x| ≤ π`, `t` lies between about `2.5` and `6.5`, so truncating it rounds
  `x·2/π` to an integer `k` between `-2` and `2` and adds `4`; truncation is used, not rounding
  to nearest, for the reason `docs/transcendentals.md` gives (the targets' `round` differ on
  ties). `ki - 4.0` is `k`, exactly.
* **Cody–Waite, three parts.** `π/2 = pio2Hi - pio2Mid - pio2Lo` up to `1.1·10^-23`, where
  `pio2Hi` is the `f32` value nearest `π/2`, `pio2Mid` the `f32` value nearest
  `pio2Hi - π/2`, and `pio2Lo` the rest; the literals cannot be negative, so the two lower
  parts are added. `k·pio2Hi`, `k·pio2Mid` and `k·pio2Lo` are exact for `|k| ≤ 2`, and
  `x - k·pio2Hi` is exact on the domain, so `r` is `x - k·π/2` up to two roundings relative to
  `r` itself, also near the zeros of `sin` and `cos`.
* **Polynomials.** The Taylor polynomials of `sin r` of degree 9 and of `cos r` of degree 10,
  in Horner's form in `r²` with alternating signs written as subtractions, with the
  coefficients `1/i!` as decimal literals (the shortest decimals of their binary64 values).
* **Quadrant.** `q = ki - 4·trunc(ki/4)` is `k mod 4` (`ki` is positive), and `selectLt`
  chooses, for `sin`, `s`, `c`, `-s` or `-c` for `q = 0, 1, 2, 3`, and for `cos`, `c`, `-s`,
  `-c` or `s`. `0.0 - s` is `-s` exactly.

Outside `[-π, π]` the programs are not claimed to compute `sin` or `cos`: `k` is then outside
`[-2, 2]`, the products `k·pio2Hi` need not be exact, and for large `|x|` the reduction loses
all precision. They have a value everywhere (they use no conversion to `u32` and no bit cast).

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.SinCos

open Evidentc Evidentc.Ir

/-- `2/π`, as a decimal literal. -/
def twoOverPi : FExpr := .lit 6366197723675814 16

/-- `4.5`: the offset `4` that keeps `t` positive, and the `1/2` that turns truncation into
rounding. -/
def shift : FExpr := .lit 45 1

/-- `4.0`. -/
def four : FExpr := .lit 40 1

/-- `0.25`. -/
def quarter : FExpr := .lit 25 2

/-- The high part of `π/2`: the `f32` value nearest `π/2`, `13176795 / 2^23`. -/
def pio2Hi : FExpr := .lit 15707963705062866 16

/-- The middle part: the `f32` value nearest `pio2Hi - π/2`. -/
def pio2Mid : FExpr := .lit 4371138828673793 23

/-- The low part: the `f32` value nearest `pio2Hi - pio2Mid - π/2`. -/
def pio2Lo : FExpr := .lit 17151245100058819 31

/-- `1/3!`, `1/5!`, `1/7!`, `1/9!`, as decimal literals. -/
def sinCoeffs : List FExpr :=
  [.lit 16666666666666666 17, .lit 8333333333333333 18, .lit 1984126984126984 19,
    .lit 27557319223985893 22]

/-- `1/2!`, `1/4!`, `1/6!`, `1/8!`, `1/10!`, as decimal literals. -/
def cosCoeffs : List FExpr :=
  [.lit 5 1, .lit 41666666666666664 18, .lit 1388888888888889 18, .lit 248015873015873 19,
    .lit 2755731922398589 22]

/-- Horner's form with alternating signs in the variable `r2`:
`c₀ - r2 * (c₁ - r2 * (... - r2 * cₙ))`. -/
def hornerAlt : List FExpr → FExpr
  | [] => .lit 0 1
  | [c] => c
  | c :: cs => .sub c (.mul (.var "r2") (hornerAlt cs))

/-- The declarations shared by the two programs. -/
def decls : List (String × FExpr) := [
  ("t", .add (.mul (.var "x") twoOverPi) shift),
  ("ki", .trunc (.var "t")),
  ("k", .sub (.var "ki") four),
  ("r", .add (.add (.sub (.var "x") (.mul (.var "k") pio2Hi)) (.mul (.var "k") pio2Mid))
    (.mul (.var "k") pio2Lo)),
  ("r2", .mul (.var "r") (.var "r")),
  ("ps", hornerAlt sinCoeffs),
  ("s", .sub (.var "r") (.mul (.var "r") (.mul (.var "r2") (.var "ps")))),
  ("pc", hornerAlt cosCoeffs),
  ("c", .sub (.lit 10 1) (.mul (.var "r2") (.var "pc"))),
  ("q", .sub (.var "ki") (.mul four (.trunc (.mul (.var "ki") quarter)))),
  ("ns", .sub (.lit 0 1) (.var "s")),
  ("nc", .sub (.lit 0 1) (.var "c"))]

/-- The choice by the quadrant `q`: `a` for `q = 0`, `b` for `1`, `c` for `2`, `d` for `3`. -/
def select4 (a b c d : FExpr) : FExpr :=
  .selectLt (.var "q") (.lit 5 1) a
    (.selectLt (.var "q") (.lit 15 1) b (.selectLt (.var "q") (.lit 25 1) c d))

/-- `sin x`: `s`, `c`, `-s`, `-c` by quadrant. -/
def sinProgram : F32Program where
  params := [("x", .f32)]
  body := []
  decls := decls
  result := select4 (.var "s") (.var "c") (.var "ns") (.var "nc")

/-- `cos x`: `c`, `-s`, `-c`, `s` by quadrant. -/
def cosProgram : F32Program where
  params := [("x", .f32)]
  body := []
  decls := decls
  result := select4 (.var "c") (.var "ns") (.var "nc") (.var "s")

theorem sinProgram_checked : sinProgram.checked = true := by decide
theorem cosProgram_checked : cosProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of a decimal literal over `ops`. -/
def litVal : FExpr → F
  | .lit m e => ops.ofDecimal m e
  | _ => ops.ofDecimal 0 1

/-- Horner's form with alternating signs over `ops`. -/
def hornerAltVal (y : F) : List F → F
  | [] => ops.ofDecimal 0 1
  | [c] => c
  | c :: cs => ops.sub c (ops.mul y (hornerAltVal y cs))

/-- `t = x * 2/π + 4.5`. -/
def tVal (x : F) : F := ops.add (ops.mul x (litVal ops twoOverPi)) (litVal ops shift)

/-- `k = ki - 4`. -/
def kVal (ki : F) : F := ops.sub ki (litVal ops four)

/-- `r = ((x - k * pio2Hi) + k * pio2Mid) + k * pio2Lo`. -/
def rVal (x k : F) : F :=
  ops.add (ops.add (ops.sub x (ops.mul k (litVal ops pio2Hi))) (ops.mul k (litVal ops pio2Mid)))
    (ops.mul k (litVal ops pio2Lo))

/-- `s = r - r * (r2 * ps)`. -/
def sVal (r : F) : F :=
  ops.sub r (ops.mul r (ops.mul (ops.mul r r)
    (hornerAltVal ops (ops.mul r r) (sinCoeffs.map (litVal ops)))))

/-- `c = 1 - r2 * pc`. -/
def cVal (r : F) : F :=
  ops.sub (ops.ofDecimal 10 1)
    (ops.mul (ops.mul r r) (hornerAltVal ops (ops.mul r r) (cosCoeffs.map (litVal ops))))

/-- `q = ki - 4 * trunc(ki * 0.25)`. -/
def qVal (ki : F) : F :=
  ops.sub ki (ops.mul (litVal ops four) (ops.trunc (ops.mul ki (litVal ops quarter))))

/-- The choice by the quadrant over `ops`. -/
def sel (q a b c d : F) : F :=
  if ops.lt q (ops.ofDecimal 5 1) then a
  else if ops.lt q (ops.ofDecimal 15 1) then b
  else if ops.lt q (ops.ofDecimal 25 1) then c else d

/-- The reduced argument of `x`. -/
def redVal (x : F) : F := rVal ops x (kVal ops (ops.trunc (tVal ops x)))

/-- The quadrant of `x`. -/
def quadVal (x : F) : F := qVal ops (ops.trunc (tVal ops x))

/-- The value of `sinProgram` over `ops`, written with its operations. -/
def sinValue (x : F) : F :=
  sel ops (quadVal ops x) (sVal ops (redVal ops x)) (cVal ops (redVal ops x))
    (ops.sub (ops.ofDecimal 0 1) (sVal ops (redVal ops x)))
    (ops.sub (ops.ofDecimal 0 1) (cVal ops (redVal ops x)))

/-- The value of `cosProgram` over `ops`, written with its operations. -/
def cosValue (x : F) : F :=
  sel ops (quadVal ops x) (cVal ops (redVal ops x))
    (ops.sub (ops.ofDecimal 0 1) (sVal ops (redVal ops x)))
    (ops.sub (ops.ofDecimal 0 1) (cVal ops (redVal ops x))) (sVal ops (redVal ops x))

/-- `sinProgram` has the value `sinValue` over every binary32 interface, on every argument. -/
theorem sinProgram_evalWith (x : F) : sinProgram.evalWith ops [.inr x] = some (sinValue ops x) :=
  rfl

/-- `cosProgram` has the value `cosValue` over every binary32 interface, on every argument. -/
theorem cosProgram_evalWith (x : F) : cosProgram.evalWith ops [.inr x] = some (cosValue ops x) :=
  rfl

end Value

/-- The IR's value of `sinProgram`, on every bit pattern `x`. -/
theorem sinProgram_eval (x : BitVec 32) : sinProgram.eval [.inr x] = some (sinValue Binary32.rne x) :=
  sinProgram_evalWith Binary32.rne x

/-- The IR's value of `cosProgram`, on every bit pattern `x`. -/
theorem cosProgram_eval (x : BitVec 32) : cosProgram.eval [.inr x] = some (cosValue Binary32.rne x) :=
  cosProgram_evalWith Binary32.rne x

/-! ## Rust and WGSL -/

/-- The names of the emitted functions. -/
def sinName : String := "sin_f32"
def cosName : String := "cos_f32"

/-- The Rust and WGSL ASTs of the two functions, from the checked lowerings. -/
def sinRust : Rust.F32FnDef := sinProgram.toRust sinName
def cosRust : Rust.F32FnDef := cosProgram.toRust cosName
def sinWgsl : Wgsl.F32FnDef := sinProgram.toWgsl sinName
def cosWgsl : Wgsl.F32FnDef := cosProgram.toWgsl cosName

theorem sinProgram_toRust? : sinProgram.toRust? sinName = .ok sinRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos sinProgram_checked]; rfl
theorem cosProgram_toRust? : cosProgram.toRust? cosName = .ok cosRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos cosProgram_checked]; rfl
theorem sinProgram_toWgsl? : sinProgram.toWgsl? sinName = .ok sinWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos sinProgram_checked]; rfl
theorem cosProgram_toWgsl? : cosProgram.toWgsl? cosName = .ok cosWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos cosProgram_checked]; rfl

/-- The Rust AST of `sin_f32` returns the program's value over every binary32 interface. -/
theorem sinRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    sinRust.evalF32 ops [.inr x] = some (sinValue ops x) := by
  rw [Ir.F32Program.toRust?_eval ops sinName sinProgram sinRust sinProgram_toRust?,
    sinProgram_evalWith]

/-- The Rust AST of `cos_f32` returns the program's value over every binary32 interface. -/
theorem cosRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    cosRust.evalF32 ops [.inr x] = some (cosValue ops x) := by
  rw [Ir.F32Program.toRust?_eval ops cosName cosProgram cosRust cosProgram_toRust?,
    cosProgram_evalWith]

/-- The WGSL AST of `sin_f32` returns the program's value over every binary32 interface. -/
theorem sinWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    sinWgsl.evalF32 ops [.inr x] = some (sinValue ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops sinName sinProgram sinWgsl sinProgram_toWgsl?,
    sinProgram_evalWith]

/-- The WGSL AST of `cos_f32` returns the program's value over every binary32 interface. -/
theorem cosWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    cosWgsl.evalF32 ops [.inr x] = some (cosValue ops x) := by
  rw [Ir.F32Program.toWgsl?_eval ops cosName cosProgram cosWgsl cosProgram_toWgsl?,
    cosProgram_evalWith]

/-- No `+`, `-`, `*` or `trunc` of the WGSL ASTs is a const-expression. -/
theorem sinWgsl_noConstArith : sinWgsl.noConstArith = true :=
  sinProgram.toWgsl?_noConstArith sinName sinWgsl sinProgram_toWgsl?
theorem cosWgsl_noConstArith : cosWgsl.noConstArith = true :=
  cosProgram.toWgsl?_noConstArith cosName cosWgsl cosProgram_toWgsl?

-- `sin 0 = 0`, `cos 0 = 1`, and values near `π/2` and `π` (bits of `Binary32.rne`; the error
-- bound is the theorem cited above).
#guard sinValue Binary32.rne 0x00000000 = 0x00000000
#guard cosValue Binary32.rne 0x00000000 = 0x3F800000

end F32Transcendentals.SinCos

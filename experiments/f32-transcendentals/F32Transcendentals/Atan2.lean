import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import F32Transcendentals.SinCos

/-!
# `atan2` as an `f32` program of the IR

`program` computes `atan2_f32(y, x)`, the angle of the point `(x, y)` in `[-π, π]`, with the
IR's `+`, `-`, `*`, `/`, `neg`, decimal literals, `selectLt` and `FExpr.selectLeGuard` only, as
pre-registered in `PREREGISTRATION-atan2.md`. Each operation is rounded as the IR says
(`Binary32.rne`), so the value is a function of `(y, x)` that does not depend on the target. An
error bound over ℝ with mathlib (`ExpF32.Atan2Bound.atan2_f32_error` of `experiments/exp-f32`)
was pre-registered and is proven there (`README.md`).

```
ay  = y < 0 ? -y : y;   ax = x < 0 ? -x : x
n   = ax < ay ? ax : ay;   d = ax < ay ? ay : ax          // swap: ax < ay
dd  = d - d                                             // 0, or a NaN when d is infinite
n1  = dd < 1 ? n : (n - n < 1 ? 0 : 1);   d1 = dd < 1 ? (0 < d ? d : 1) : 1
t   = d1 / 2^64                                         // big: !(t < 2^62), d1 ≥ 2^126
n2  = t < 2^62 ? n1 : n1 * 0.25;   d2 = t < 2^62 ? d1 : d1 * 0.25
nn  = n2 + n2                                           // fold: d2 < nn, ratio above 1/2
num = d2 < nn ? n2 - d2 : n2;   den = d2 < nn ? n2 + d2 : d2
q   = num / den;   r2 = q * q;   h = 1/3 - r2 * (1/5 - r2 * (... - r2 * 1/23))
p   = q - q * (r2 * h)                                  // arctan q, Taylor degree 23
np  = -p;   rx = 1 / x;   ry = 1 / y                    // rx, ry: the sign of a zero
sp  = xneg ? (swap ? p : np) : (swap ? np : p)          // xneg: x < 0 or rx < 0
khi = xneg ? (fold ? 3π/4 : (swap ? π/2 : π)) : (fold ? π/4 : (swap ? π/2 : 0))
klo = the same choice of the low parts
v   = sp - klo;   w = khi + v;   nw = -w
z   = x is a NaN ? x : (y is a NaN ? y : (yneg ? nw : w))   // yneg: y < 0 or ry < 0
```

* **Magnitudes.** `ay`, `ax` are `|y|`, `|x|` (a `-0` stays `-0`; only magnitudes are read).
  `n ≤ d`, and the ratio `n/d` is in `[0, 1]`; `swap` records that `|x| < |y|`.
* **Infinities and zeros.** If `d` is infinite, `(n1, d1)` is `(0, 1)` for a finite `n` and
  `(1, 1)` for an infinite one; if both are zero, `(n, 1)`. Otherwise `(n1, d1) = (n, d)`.
* **Scaling.** If `d1 ≥ 2^126`, both are multiplied by `0.25`, so that `n2 + d2` is finite.
  `2^126` has more than 20 digits, so the test divides by `2^64` and compares with `2^62`.
* **Fold.** If `n2/d2 > 1/2`, the ratio `ρ = (n2 - d2)/(n2 + d2)` in `[-1/3, 0)` is used, with
  `arctan r = π/4 + arctan ρ`; `n2 - d2` is exact (Sterbenz).
* **Polynomial.** The Taylor polynomial of `arctan` of degree 23, in Horner's form in `r2` with
  the alternating signs written as subtractions.
* **Reconstruction.** By the signs and the swap, the angle is `K ± p` with `K` one of `0`, `π/4`,
  `π/2`, `3π/4`, `π`, each split as `Khi - Klo` (`Khi` the binary32 value just above `K`), and
  `σp - Klo` is added to `Khi`. The sign of the result is that of `y`, a `-0` included.
* **Special values.** `1/x` and `1/y` are read only through their sign, to tell `-0` from `+0`.
  A NaN input is returned: `x` if it is a NaN, otherwise `y`.

The program has a value on every pair of bit patterns (no conversion and no bit cast).

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Atan2

open Evidentc Evidentc.Ir

/-- `0.0`, `1.0` and `0.25`. -/
def zero : FExpr := .lit 0 1
def one : FExpr := .lit 10 1
def quarter : FExpr := .lit 25 2

/-- `2^64` and `2^62`: `d1 / 2^64 < 2^62` is `d1 < 2^126`. -/
def two64 : FExpr := .lit 18446744073709551616 0
def two62 : FExpr := .lit 4611686018427387904 0

/-- The high parts of `π/4`, `π/2`, `3π/4`, `π`: the binary32 values just above them. -/
def pio4Hi : FExpr := .lit 7853982 7
def pio2Hi : FExpr := .lit 15707964 7
def tpio4Hi : FExpr := .lit 23561945 7
def piHi : FExpr := .lit 31415927 7

/-- The low parts: the binary32 values nearest `Khi - K`. -/
def pio4Lo : FExpr := .lit 21855694 15
def pio2Lo : FExpr := .lit 4371139 14
def tpio4Lo : FExpr := .lit 59624403 16
def piLo : FExpr := .lit 8742278 14

/-- `1/3, 1/5, …, 1/23`, the shortest decimals of their binary64 values. -/
def coeffs : List FExpr :=
  [.lit 3333333333333333 16, .lit 2 1, .lit 14285714285714285 17, .lit 1111111111111111 16,
   .lit 9090909090909091 17, .lit 7692307692307693 17, .lit 6666666666666667 17,
   .lit 58823529411764705 18, .lit 5263157894736842 17, .lit 47619047619047616 18,
   .lit 43478260869565216 18]

/-- The choice by the sign of `a` (its reciprocal `ra` tells `-0`): `t` if `a < 0` or
`ra < 0`, otherwise `f`. -/
def negSel (a ra : String) (t f : FExpr) : FExpr :=
  .selectLt (.var a) zero t (.selectLt (.var ra) zero t f)

/-- The choice by the swap: `t` if `ax < ay`. -/
def swapSel (t f : FExpr) : FExpr := .selectLt (.var "ax") (.var "ay") t f

/-- The choice by the fold: `t` if `d2 < n2 + n2`. -/
def foldSel (t f : FExpr) : FExpr := .selectLt (.var "d2") (.var "nn") t f

/-- The choice of an offset by the quadrant, from its four values. -/
def offset (k0 k4 k2 k34 k1 : FExpr) : FExpr :=
  negSel "x" "rx" (foldSel k34 (swapSel k2 k1)) (foldSel k4 (swapSel k2 k0))

/-- The declarations. -/
def decls : List (String × FExpr) := [
  ("ay", .selectLt (.var "y") zero (.neg (.var "y")) (.var "y")),
  ("ax", .selectLt (.var "x") zero (.neg (.var "x")) (.var "x")),
  ("n", swapSel (.var "ax") (.var "ay")),
  ("d", swapSel (.var "ay") (.var "ax")),
  ("dd", .sub (.var "d") (.var "d")),
  ("n1", .selectLt (.var "dd") one (.var "n")
    (.selectLt (.sub (.var "n") (.var "n")) one zero one)),
  ("d1", .selectLt (.var "dd") one (.selectLt zero (.var "d") (.var "d") one) one),
  ("t", .div (.var "d1") two64),
  ("n2", .selectLt (.var "t") two62 (.var "n1") (.mul (.var "n1") quarter)),
  ("d2", .selectLt (.var "t") two62 (.var "d1") (.mul (.var "d1") quarter)),
  ("nn", .add (.var "n2") (.var "n2")),
  ("num", foldSel (.sub (.var "n2") (.var "d2")) (.var "n2")),
  ("den", foldSel (.add (.var "n2") (.var "d2")) (.var "d2")),
  ("q", .div (.var "num") (.var "den")),
  ("r2", .mul (.var "q") (.var "q")),
  ("h", SinCos.hornerAlt coeffs),
  ("p", .sub (.var "q") (.mul (.var "q") (.mul (.var "r2") (.var "h")))),
  ("np", .neg (.var "p")),
  ("rx", .div one (.var "x")),
  ("ry", .div one (.var "y")),
  ("sp", negSel "x" "rx" (swapSel (.var "p") (.var "np")) (swapSel (.var "np") (.var "p"))),
  ("khi", offset zero pio4Hi pio2Hi tpio4Hi piHi),
  ("klo", offset zero pio4Lo pio2Lo tpio4Lo piLo),
  ("v", .sub (.var "sp") (.var "klo")),
  ("w", .add (.var "khi") (.var "v")),
  ("nw", .neg (.var "w"))]

/-- `atan2_f32(y, x)`: the parameters in the order of `f32::atan2` and WGSL's `atan2`. -/
def program : F32Program where
  params := [("y", .f32), ("x", .f32)]
  body := []
  decls := decls
  result := FExpr.selectLeGuard (.var "x")
    (FExpr.selectLeGuard (.var "y") (negSel "y" "ry" (.var "nw") (.var "w")) (.var "y")) (.var "x")

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of a decimal literal over `ops`. -/
def litVal : FExpr → F
  | .lit m e => ops.ofDecimal m e
  | _ => ops.ofDecimal 0 1

/-- `a < 0 ? -a : a`. -/
def absVal (a : F) : F := if ops.lt a (litVal ops zero) then ops.neg a else a

/-- `(n1, d1)` from `n` and `d`: `(n, d)` for a finite positive `d`. -/
def nd1 (n d : F) : F × F :=
  (if ops.lt (ops.sub d d) (litVal ops one) then n
    else if ops.lt (ops.sub n n) (litVal ops one) then litVal ops zero else litVal ops one,
   if ops.lt (ops.sub d d) (litVal ops one) then
      (if ops.lt (litVal ops zero) d then d else litVal ops one)
    else litVal ops one)

/-- The scaling by `0.25` when `d1 ≥ 2^126`. -/
def scale (st : F × F) : F × F :=
  (if ops.lt (ops.div st.2 (litVal ops two64)) (litVal ops two62) then st.1
    else ops.mul st.1 (litVal ops quarter),
   if ops.lt (ops.div st.2 (litVal ops two64)) (litVal ops two62) then st.2
    else ops.mul st.2 (litVal ops quarter))

/-- The fold test `d2 < n2 + n2`. -/
def foldB (st : F × F) : Bool := ops.lt st.2 (ops.add st.1 st.1)

/-- `q = num / den`. -/
def qVal (st : F × F) : F :=
  ops.div (if foldB ops st then ops.sub st.1 st.2 else st.1)
    (if foldB ops st then ops.add st.1 st.2 else st.2)

/-- Horner's form with alternating signs over `ops` (as `SinCos.hornerAltVal`). -/
def pVal (q : F) : F :=
  ops.sub q (ops.mul q (ops.mul (ops.mul q q)
    (SinCos.hornerAltVal ops (ops.mul q q) (coeffs.map (litVal ops)))))

/-- The choice by the sign of `a` and of `1/a` over `ops`. -/
def negV (a : F) (t f : F) : F :=
  if ops.lt a (litVal ops zero) then t
  else if ops.lt (ops.div (litVal ops one) a) (litVal ops zero) then t else f

/-- The choice of an offset over `ops`, by `x`, the swap and the fold. -/
def offsetV (x : F) (swap fold : Bool) (k0 k4 k2 k34 k1 : FExpr) : F :=
  negV ops x (if fold then litVal ops k34 else if swap then litVal ops k2 else litVal ops k1)
    (if fold then litVal ops k4 else if swap then litVal ops k2 else litVal ops k0)

/-- The reconstruction `w = khi + (sp - klo)` from `x`, the swap, the fold and `p`. -/
def wVal (x : F) (swap fold : Bool) (p : F) : F :=
  ops.add (offsetV ops x swap fold zero pio4Hi pio2Hi tpio4Hi piHi)
    (ops.sub (negV ops x (if swap then p else ops.neg p) (if swap then ops.neg p else p))
      (offsetV ops x swap fold zero pio4Lo pio2Lo tpio4Lo piLo))

/-- The NaN guard over `ops` (`FExpr.selectLeGuard` of a variable, with its literals `1` and
`0`). -/
def guardV (c y n : F) : F :=
  if ops.lt c (ops.ofDecimal 1 0) then y else if ops.lt (ops.ofDecimal 0 0) c then y else n

/-- The magnitudes `(n, d)` and the swap. -/
def swapB (y x : F) : Bool := ops.lt (absVal ops x) (absVal ops y)

def ndVal (y x : F) : F × F :=
  (if swapB ops y x then absVal ops x else absVal ops y,
   if swapB ops y x then absVal ops y else absVal ops x)

/-- The scaled pair `(n2, d2)`. -/
def st2 (y x : F) : F × F := scale ops (nd1 ops (ndVal ops y x).1 (ndVal ops y x).2)

/-- The value of `program` over `ops`, written with its operations. -/
def value (y x : F) : F :=
  guardV ops x (guardV ops y (negV ops y
      (ops.neg (wVal ops x (swapB ops y x) (foldB ops (st2 ops y x)) (pVal ops (qVal ops (st2 ops y x)))))
      (wVal ops x (swapB ops y x) (foldB ops (st2 ops y x)) (pVal ops (qVal ops (st2 ops y x))))) y) x

/-- `program` has the value `value` over every binary32 interface, on every pair of
arguments. -/
theorem program_evalWith (y x : F) :
    program.evalWith ops [.inr y, .inr x] = some (value ops y x) :=
  rfl

end Value

/-- The IR's value of `program`, on every pair of bit patterns. -/
theorem program_eval (y x : BitVec 32) :
    program.eval [.inr y, .inr x] = some (value Binary32.rne y x) :=
  program_evalWith Binary32.rne y x

/-! ## Special values -/

/-- The values at the eight pairs of zeros and of infinities, those of N1570 F.10.1.4 with
`π`, `π/2`, `π/4`, `3π/4` read as their high parts: `(±0, +0) → ±0`, `(±0, -0) → ±fl(π)`,
`(±∞, +∞) → ±fl(π/4)`, `(±∞, -∞) → ±fl(3π/4)`, decided by the kernel. -/
theorem special_zero_inf :
    value Binary32.rne 0x00000000 0x00000000 = 0x00000000 ∧
    value Binary32.rne 0x80000000 0x00000000 = 0x80000000 ∧
    value Binary32.rne 0x00000000 0x80000000 = 0x40490FDB ∧
    value Binary32.rne 0x80000000 0x80000000 = 0xC0490FDB ∧
    value Binary32.rne 0x7F800000 0x7F800000 = 0x3F490FDB ∧
    value Binary32.rne 0xFF800000 0x7F800000 = 0xBF490FDB ∧
    value Binary32.rne 0x7F800000 0xFF800000 = 0x4016CBE4 ∧
    value Binary32.rne 0xFF800000 0xFF800000 = 0xC016CBE4 := by
  decide +kernel

/-! ## Rust and WGSL -/

/-- The name of the emitted function. -/
def name : String := "atan2_f32"

/-- The Rust and WGSL ASTs, from the checked lowerings. -/
def atan2Rust : Rust.F32FnDef := program.toRust name
def atan2Wgsl : Wgsl.F32FnDef := program.toWgsl name

theorem program_toRust? : program.toRust? name = .ok atan2Rust := by
  unfold Ir.F32Program.toRust?; rw [if_pos program_checked]; rfl
theorem program_toWgsl? : program.toWgsl? name = .ok atan2Wgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos program_checked]; rfl

/-- The Rust AST of `atan2_f32` returns the program's value over every binary32 interface. -/
theorem atan2Rust_evalF32 {F : Type} (ops : Binary32Ops F) (y x : F) :
    atan2Rust.evalF32 ops [.inr y, .inr x] = some (value ops y x) := by
  rw [Ir.F32Program.toRust?_eval ops name program atan2Rust program_toRust?, program_evalWith]

/-- The WGSL AST of `atan2_f32` returns the program's value over every binary32 interface. -/
theorem atan2Wgsl_evalF32 {F : Type} (ops : Binary32Ops F) (y x : F) :
    atan2Wgsl.evalF32 ops [.inr y, .inr x] = some (value ops y x) := by
  rw [Ir.F32Program.toWgsl?_eval ops name program atan2Wgsl program_toWgsl?, program_evalWith]

/-- No `+`, `-`, `*` or `/` of the WGSL AST is a const-expression. -/
theorem atan2Wgsl_noConstArith : atan2Wgsl.noConstArith = true :=
  program.toWgsl?_noConstArith name atan2Wgsl program_toWgsl?

-- `atan2(1, 1) = fl(π/4)`, `atan2(1, 0) = fl(π/2)`, `atan2(1, -1) = fl(3π/4)`,
-- `atan2(0, -1) = fl(π)`, and a NaN is returned (bits of `Binary32.rne`).
#guard value Binary32.rne 0x3F800000 0x3F800000 = 0x3F490FDB
#guard value Binary32.rne 0x3F800000 0x00000000 = 0x3FC90FDB
#guard value Binary32.rne 0x3F800000 0xBF800000 = 0x4016CBE4
#guard value Binary32.rne 0x00000000 0xBF800000 = 0x40490FDB
#guard value Binary32.rne 0x3F800000 0x7FC00001 = 0x7FC00001
#guard value Binary32.rne 0x7FC00002 0x3F800000 = 0x7FC00002

end F32Transcendentals.Atan2

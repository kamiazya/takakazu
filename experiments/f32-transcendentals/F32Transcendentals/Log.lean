import Evidentc.Ir.Exp

/-!
# The natural logarithm as an `f32` program of the IR

`Log.program` computes `ln x` for an `f32` argument `x` with the IR's own operations, as
`docs/transcendentals.md` decides for `log`: the exponent found by comparisons and exact
scalings by powers of two, a series in `s = (m - 1) / (m + 1)`, and the reconstruction
`e·ln 2 + ln m`, each operation rounded as the IR says (`Binary32.rne`). Its error bound is
proven over ℝ (`ExpF32.LogBound.log_f32_error` in `experiments/exp-f32`, with mathlib): for
every positive normal `x` it returns a finite `z` with `|z - ln x| ≤ 5.5·u·|ln x|`,
`u = 2^-24`.

```
let y0: f32 = if x < 1.0 { (x * 2^64) * 2^63 } else { x };   // an input below 1 scaled up
let e0: f32 = if x < 1.0 { 1.0 } else { 128.0 };             // e + 128
// seven levels, j = 64, 32, 16, 8, 4, 2, 1:
let yj: f32 = if y < 2^j { y } else { y / 2^j };              // y in [1, 2) at the end
let ej: f32 = if y < 2^j { e } else { e + j };
let m: f32 = if y < 1.41421356 { y } else { y * 0.5 };        // m in [√2/2, √2)
let k: f32 = (if y < 1.41421356 { e } else { e + 1.0 }) - 128.0;
let f: f32 = m - 1.0;
let s: f32 = f / (f + 2.0);
let z: f32 = s * s;
let p: f32 = z * (1/3 + z * (1/5 + z * (1/7 + z * 1/9)));
let w: f32 = s + s;
let l: f32 = w + w * p;                                       // ln m
return k * ln2Hi + (l + k * ln2Lo);                           // k ln 2 + ln m
```

* **Exponent.** When this was written the IR had no read of the bits of an `f32`, so the exponent
  is not read from the bits. An input below `1` is first multiplied by `2^64` and by `2^63` (exactly: the
  product of a normal number below `1` stays below `2^127`), with the exponent's start `1`
  instead of `128`; then each level compares `y` with `2^j` and, when `y` is not below it,
  divides `y` by `2^j` (exactly) and adds `j` to `e` (exactly, an integer below `2^24`). Seven
  levels take every value of `[1, 2^128)` to `[1, 2)`. The division, not a product with
  `2^-j`, keeps every literal within the 20 significant digits of `Binary32.literalOk`. The
  last comparison is with `1.41421356`, whose binary32 value is just below `√2`; above it, `y`
  is halved and `e` incremented. So `x = m·2^k` with `m` in `[0.7071, 1.4143)` and the integer
  `k = e - 128`.
* **Series.** `f = m - 1` is exact (Sterbenz), `s = f / (f + 2)` has `|s| ≤ 0.1716`, and
  `ln m = 2·atanh(s) = 2s·(1 + s²/3 + s⁴/5 + ...)`; the program keeps the terms up to `s^9`, in
  Horner's form in `z = s²`.
* **Reconstruction.** `ln 2` is split as for `exp` (`Exp.ln2Hi`, `Exp.ln2Lo`): `k·ln2Hi` is
  exact for `|k| ≤ 128`, and the low part enters with `ln m`, both small.

The program has a value on every bit pattern: it uses no conversion and no bit cast. Outside
the positive normal numbers it is not claimed to compute `ln x`: the tests at the end record
what it returns at `±0`, `-1`, the smallest subnormal, `+∞` and a NaN.

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Log

open Evidentc Evidentc.Ir

/-- `1.0`. -/
def one : FExpr := .lit 10 1

/-- `2^64` and `2^63`, the scale of an input below `1`. `2^64` is written without a digit after
the point: with one, it would have 21 significant digits, more than `Binary32.literalOk`
admits. -/
def two64 : FExpr := .lit 18446744073709551616 0
def two63 : FExpr := .lit 92233720368547758080 1

/-- `128.0`, the exponent's bias. -/
def bias : FExpr := .lit 1280 1

/-- The literal `2^j` and the literal `j`, for a level `j`: `2^64` is `two64`. -/
def powLit (j : Nat) : FExpr := if j = 64 then two64 else .lit (2 ^ j * 10) 1
def natLit (j : Nat) : FExpr := .lit (j * 10) 1

/-- The binary32 value just below `√2`, the end of the interval of `m`. -/
def sqrt2 : FExpr := .lit 141421356 8

/-- `0.5`. -/
def half : FExpr := .lit 5 1

/-- `2.0`. -/
def two : FExpr := .lit 20 1

/-- The coefficients `1/3`, `1/5`, `1/7`, `1/9` of the series in `z = s²`, as decimal
literals (the shortest decimals of their binary64 values). -/
def c3 : FExpr := .lit 3333333333333333 16
def c5 : FExpr := .lit 2 1
def c7 : FExpr := .lit 14285714285714285 17
def c9 : FExpr := .lit 1111111111111111 16

/-- One level of the exponent: `y` divided by `2^j` and `j` added to `e`, where `y ≥ 2^j`. -/
def level (y e y' e' : String) (j : Nat) : List (String × FExpr) :=
  [(y', .selectLt (.var y) (powLit j) (.var y) (.div (.var y) (powLit j))),
   (e', .selectLt (.var y) (powLit j) (.var e) (.add (.var e) (natLit j)))]

/-- The program: one `f32` parameter `x`. -/
def program : F32Program where
  params := [("x", .f32)]
  body := []
  decls :=
    [("y0", .selectLt (.var "x") one (.mul (.mul (.var "x") two64) two63) (.var "x")),
     ("e0", .selectLt (.var "x") one (natLit 1) bias)] ++
    level "y0" "e0" "y1" "e1" 64 ++ level "y1" "e1" "y2" "e2" 32 ++
    level "y2" "e2" "y3" "e3" 16 ++ level "y3" "e3" "y4" "e4" 8 ++
    level "y4" "e4" "y5" "e5" 4 ++ level "y5" "e5" "y6" "e6" 2 ++
    level "y6" "e6" "y7" "e7" 1 ++
    [("m", .selectLt (.var "y7") sqrt2 (.var "y7") (.mul (.var "y7") half)),
     ("k", .sub (.selectLt (.var "y7") sqrt2 (.var "e7") (.add (.var "e7") one)) bias),
     ("f", .sub (.var "m") one),
     ("s", .div (.var "f") (.add (.var "f") two)),
     ("z", .mul (.var "s") (.var "s")),
     ("p", .mul (.var "z") (.add c3 (.mul (.var "z") (.add c5 (.mul (.var "z")
        (.add c7 (.mul (.var "z") c9))))))),
     ("w", .add (.var "s") (.var "s")),
     ("l", .add (.var "w") (.mul (.var "w") (.var "p")))]
  result := .add (.mul (.var "k") Exp.ln2Hi) (.add (.var "l") (.mul (.var "k") Exp.ln2Lo))

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of a decimal literal over `ops`. -/
def litVal : FExpr → F
  | .lit m e => ops.ofDecimal m e
  | _ => ops.ofDecimal 0 0

/-- The start: `x` scaled by `2^64·2^63` when below `1`, and the exponent's start. -/
def start (x : F) : F × F :=
  (if ops.lt x (litVal ops one) then
      ops.mul (ops.mul x (litVal ops two64)) (litVal ops two63) else x,
    if ops.lt x (litVal ops one) then litVal ops (natLit 1) else litVal ops bias)

/-- One level over `ops`. -/
def down (j : Nat) (st : F × F) : F × F :=
  (if ops.lt st.1 (litVal ops (powLit j)) then st.1 else ops.div st.1 (litVal ops (powLit j)),
    if ops.lt st.1 (litVal ops (powLit j)) then st.2 else ops.add st.2 (litVal ops (natLit j)))

/-- The seven levels. -/
def chain (x : F) : F × F :=
  down ops 1 (down ops 2 (down ops 4 (down ops 8 (down ops 16 (down ops 32 (down ops 64
    (start ops x)))))))

/-- `m` and `k = e - 128`, from `y` and `e`. -/
def mk (st : F × F) : F × F :=
  (if ops.lt st.1 (litVal ops sqrt2) then st.1 else ops.mul st.1 (litVal ops half),
    ops.sub (if ops.lt st.1 (litVal ops sqrt2) then st.2 else ops.add st.2 (litVal ops one))
      (litVal ops bias))

/-- `s = (m - 1) / ((m - 1) + 2)`. -/
def sVal (m : F) : F :=
  ops.div (ops.sub m (litVal ops one)) (ops.add (ops.sub m (litVal ops one)) (litVal ops two))

/-- `p = z·(1/3 + z·(1/5 + z·(1/7 + z·1/9)))`. -/
def pVal (z : F) : F :=
  ops.mul z (ops.add (litVal ops c3) (ops.mul z (ops.add (litVal ops c5) (ops.mul z
    (ops.add (litVal ops c7) (ops.mul z (litVal ops c9)))))))

/-- `ln m ≈ 2s + 2s·p`. -/
def lVal (m : F) : F :=
  ops.add (ops.add (sVal ops m) (sVal ops m))
    (ops.mul (ops.add (sVal ops m) (sVal ops m)) (pVal ops (ops.mul (sVal ops m) (sVal ops m))))

/-- `k·ln2Hi + (l + k·ln2Lo)`. -/
def recon (k l : F) : F :=
  ops.add (ops.mul k (litVal ops Exp.ln2Hi)) (ops.add l (ops.mul k (litVal ops Exp.ln2Lo)))

/-- The program's value over `ops`, written with its operations. -/
def value (x : F) : F :=
  recon ops (mk ops (chain ops x)).2 (lVal ops (mk ops (chain ops x)).1)

/-- The program's value over every binary32 interface is `value`. -/
theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = some (value ops x) := rfl

end Value

/-- The IR's value of the program, on every bit pattern `x`: `value` over `Binary32.rne`. -/
theorem program_eval (x : BitVec 32) : program.eval [.inr x] = some (value Binary32.rne x) :=
  program_evalWith Binary32.rne x

-- `ln 1 = 0`, `ln 2`, `ln 0.5`, the ends of the domain. (The bits are those of
-- `Binary32.rne`; the error bound is `ExpF32.LogBound.log_f32_error`.)
#guard value Binary32.rne 0x3F800000 = 0x00000000
#guard value Binary32.rne 0x40000000 = 0x3F317218
#guard value Binary32.rne 0x3F000000 = 0xBF317218
-- Outside the domain the program still has a value, which is not `ln x`: at `+0`, at `-0`
-- and at the smallest subnormal `2^-149` the finite `-91.6` (`0xC2B73566`, not `-∞`, and not
-- `ln 2^-149 = -103.3`), at `-1` the finite `-84.46` (not a NaN), at `+∞` and at a NaN a NaN.
#guard value Binary32.rne 0x00000000 = 0xC2B73566
#guard value Binary32.rne 0x80000000 = 0xC2B73566
#guard value Binary32.rne 0x00000001 = 0xC2B73566
#guard value Binary32.rne 0xBF800000 = 0xC2A8E901
#guard Binary32.isNaN (value Binary32.rne 0x7F800000)
#guard Binary32.isNaN (value Binary32.rne 0x7FC00000)

end F32Transcendentals.Log

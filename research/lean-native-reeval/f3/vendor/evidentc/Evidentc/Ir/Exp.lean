import Evidentc.Ir.Rename

/-!
# The exponential function as an `f32` program of the IR

`Exp.program` computes `e^x` for an `f32` argument `x` with the IR's own operations, as
`docs/transcendentals.md` decides for `exp`: an argument reduction, a polynomial and a
scaling by a power of two, each operation rounded as the IR says (`Binary32.rne`), so its
value is a function of `x` that does not depend on the target, and its error has a bound
proven over ℝ (`Binary32Real.exp_f32_error` in `experiments/binary32-real`, with mathlib):
on `|x| ≤ 87` it returns a finite `z` with `|z - e^x| ≤ 6·u·e^x`, `u = 2^-24`.

```
let t: f32 = x * 1.4426950408889634 + 127.5;          // x / ln 2, shifted by 127.5
let k: f32 = trunc(t) - 127.0;                        // the integer k nearest x / ln 2
let r: f32 = (x - k * 0.693145751953125) - k * 0.0000014286068203094172;
let p: f32 = 1.0 + r * (1.0 + r * (0.5 + r * (... + r * 0.0001984126984126984)));
return p * bitcast<f32>(u32(t) << 23u);               // p · 2^k
```

* **Reduction.** `x = k·ln 2 + r` with an integer `k` and `|r| ≤ ln 2 / 2` (up to roundings),
  so that `e^x = 2^k·e^r`. `t = x·log₂e + 127.5` is positive on `|x| ≤ 87` (between about 2
  and 253), so truncating it toward zero rounds `x·log₂e + 1/2` down, which is `x·log₂e`
  rounded to an integer, plus `127`. `trunc(t) - 127.0` is that integer `k` as an `f32`
  value, and `u32(t)` is `k + 127`, the biased exponent of `2^k`.
* **Cody–Waite.** `ln 2` is split into `0.693145751953125`, whose 15 significant bits make
  `k·ln2Hi` exact for `|k| ≤ 126` (at most 22 bits), and the rest `0.0000014286068203094172`.
  The difference `x - k·ln2Hi` is then rounded once, relative to its own small size, and the
  low part enters only in a term that is small itself.
* **Polynomial.** The Taylor polynomial of `e^r` of degree 7, `Σ r^i / i!`, in Horner's form,
  with the coefficients `1/i!` as decimal literals. On `|r| ≤ 0.3467` its own error is below
  `6·10^-9` (`Real.exp_bound`).
* **Scaling.** `u32(t) << 23` is the bit pattern of `2^k` (biased exponent `k + 127`, between
  `1` and `253`, trailing significand `0`), a normal number, which `bitcast<f32>` reads.

The interval `|x| ≤ 87` keeps `k` between `-126` and `126`: `2^k` is then a normal number,
and so is `e^x` (`e^-87 > 2^-126`, `e^87 < 2^128`). Outside it the program is not claimed to
compute `e^x`; for large `|x|` the conversion or the bit cast has no value, and the program
returns none.

**Splicing.** A caller with several exponentials splices copies of the declarations into its
own program: `decls p x` declares `p ++ "x"` as the argument expression `x`, then the
declarations of `program` with the prefix `p` on every name (`prefixDecls`), and `result p` is
the result of `program` with the same prefix. Whenever `x` has a value `v`, they compute
`value v` (`decls_evalWith`, from `execFDecls_rename`); two copies with different prefixes
declare different names, and a program with both can be `F32Program.checked` (the two Gaussian
bumps at the end of this module). The argument is declared rather than substituted: the base of
a power and the variable of a bit cast are names, not expressions, and a substituted `x` would be
computed twice. When `x` has no value, neither have the declarations.

This module depends on Lean core only.
-/

namespace Evidentc.Ir.Exp

/-- `log₂ e = 1 / ln 2`, as a decimal literal. -/
def log2e : FExpr := .lit 14426950408889634 16

/-- `127.5`: the exponent bias `127` and the `1/2` that turns truncation into rounding. -/
def shift : FExpr := .lit 1275 1

/-- `127.0`, the exponent bias. -/
def bias : FExpr := .lit 1270 1

/-- The high part of `ln 2`, `22713 / 2^15`, exactly. -/
def ln2Hi : FExpr := .lit 693145751953125 15

/-- The low part of `ln 2`: `ln 2 - ln2Hi` to 17 significant digits. -/
def ln2Lo : FExpr := .lit 14286068203094172 22

/-- The coefficients `1/i!` of the Taylor polynomial of `e^r`, `i = 0, ..., 7`, as decimal
literals (the shortest decimals that round to the binary64 values of `1/i!`). -/
def coeffs : List FExpr :=
  [.lit 10 1, .lit 10 1, .lit 5 1, .lit 16666666666666666 17, .lit 41666666666666664 18,
    .lit 8333333333333333 18, .lit 1388888888888889 18, .lit 1984126984126984 19]

/-- Horner's form of the polynomial with coefficients `c₀, ..., cₙ` (lowest degree first) in
the variable `r`: `c₀ + r * (c₁ + r * (... + r * cₙ))`. -/
def horner : List FExpr → FExpr
  | [] => .lit 0 0
  | [c] => c
  | c :: cs => .add c (.mul (.var "r") (horner cs))

/-- The program: one `f32` parameter `x`, the declarations `t`, `k`, `r` and `p`, and the
result `p * bitcast<f32>(u32(t) << 23)`. -/
def program : F32Program where
  params := [("x", .f32)]
  body := []
  decls := [
    ("t", .add (.mul (.var "x") log2e) shift),
    ("k", .sub (.trunc (.var "t")) bias),
    ("r", .sub (.sub (.var "x") (.mul (.var "k") ln2Hi)) (.mul (.var "k") ln2Lo)),
    ("p", horner coeffs)]
  result := .mul (.var "p") (.ofBits (.shl (.ofF32 "t") 23))

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of a decimal literal over `ops`. -/
def litVal : FExpr → F
  | .lit m e => ops.ofDecimal m e
  | _ => ops.ofDecimal 0 0

/-- Horner's form over `ops`, each `+` and `*` one operation of `ops`. -/
def hornerVal (r : F) : List F → F
  | [] => ops.ofDecimal 0 0
  | [c] => c
  | c :: cs => ops.add c (ops.mul r (hornerVal r cs))

/-- `t = x * log₂e + 127.5`. -/
def tVal (x : F) : F := ops.add (ops.mul x (litVal ops log2e)) (litVal ops shift)

/-- `k = trunc(t) - 127`. -/
def kVal (t : F) : F := ops.sub (ops.trunc t) (litVal ops bias)

/-- `r = (x - k * ln2Hi) - k * ln2Lo`. -/
def rVal (x k : F) : F :=
  ops.sub (ops.sub x (ops.mul k (litVal ops ln2Hi))) (ops.mul k (litVal ops ln2Lo))

/-- The polynomial at `r`. -/
def pVal (r : F) : F := hornerVal ops r (coeffs.map (litVal ops))

/-- The scale `2^k`: the bits `u32(t) << 23` read as an `f32` value, where both have one. -/
def sVal (t : F) : Option F := (ops.toU32 t).bind fun w => ops.ofBits (w <<< 23)

/-- The program's value over `ops`, written with its operations. -/
def value (x : F) : Option F :=
  (sVal ops (tVal ops x)).map (ops.mul (pVal ops (rVal ops x (kVal ops (tVal ops x)))))

/-- The program's value over every binary32 interface is `value`. -/
theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = value ops x := by
  have h : program.evalWith ops [.inr x] =
      (((ops.toU32 (tVal ops x)).bind fun v => pure (v <<< 23)).bind ops.ofBits).bind
        fun s => pure (ops.mul (pVal ops (rVal ops x (kVal ops (tVal ops x)))) s) := rfl
  rw [h]
  simp only [value, sVal]
  cases ops.toU32 (tVal ops x) with
  | none => rfl
  | some w =>
    show ((ops.ofBits (w <<< 23)).bind fun s => some (ops.mul _ s)) = (ops.ofBits (w <<< 23)).map _
    cases ops.ofBits (w <<< 23) <;> rfl

/-- The declarations and the result of `program`, run after an environment that binds `x` to
`x`, have the value `value x`, whatever the `u32` environment (the program reads no `u32`
variable). -/
theorem program_decls_evalWith (env : Env) (x : F) :
    (execFDecls ops env program.decls [("x", x)]).bind (program.result.evalWith ops env) =
      value ops x := by
  have h : (execFDecls ops env program.decls [("x", x)]).bind (program.result.evalWith ops env) =
      (((ops.toU32 (tVal ops x)).bind fun v => pure (v <<< 23)).bind ops.ofBits).bind
        fun s => pure (ops.mul (pVal ops (rVal ops x (kVal ops (tVal ops x)))) s) := rfl
  rw [h]
  simp only [value, sVal]
  cases ops.toU32 (tVal ops x) with
  | none => rfl
  | some w =>
    show ((ops.ofBits (w <<< 23)).bind fun s => some (ops.mul _ s)) = (ops.ofBits (w <<< 23)).map _
    cases ops.ofBits (w <<< 23) <;> rfl

/-- The declarations of `program` to splice into another program, for the argument expression
`x`: `p ++ "x"` declared as `x`, then the declarations of `program` with the prefix `p` on every
name. -/
def decls (p : String) (x : FExpr) : List (String × FExpr) :=
  (p ++ "x", x) :: prefixDecls p program.decls

/-- The result of `program` with the prefix `p` on every name, read after `decls p x`. -/
def result (p : String) : FExpr :=
  program.result.rename (p ++ ·)

/-- The spliced declarations compute `value`: in every environment in which the argument
expression `x` has the value `v`, running `decls p x` and evaluating `result p` gives
`value v`, over every binary32 interface. The environment may hold any other names, also
names with the prefix `p`, which the declarations hide. -/
theorem decls_evalWith (p : String) (x : FExpr) (env : Env) (fenv : List (String × F)) (v : F)
    (hx : x.evalWith ops env fenv = some v) :
    (execFDecls ops env (decls p x) fenv).bind ((result p).evalWith ops env) = value ops v := by
  have h : execFDecls ops env (decls p x) fenv =
      execFDecls ops env (prefixDecls p program.decls) ((p ++ "x", v) :: fenv) := by
    simp only [decls, execFDecls, hx]; rfl
  rw [h, ← program_decls_evalWith ops env v]
  refine execFDecls_rename ops (p ++ ·) (prefix_injective p) env [] program.result ["x"]
    program.decls [("x", v)] ((p ++ "x", v) :: fenv) (by decide) ?_
  intro n hn
  simp only [List.mem_singleton] at hn
  subst hn
  simp [List.lookup_cons]

end Value

/-- The IR's value of the program, on every bit pattern `x`: `value` over `Binary32.rne`. -/
theorem program_eval (x : BitVec 32) : program.eval [.inr x] = value Binary32.rne x :=
  program_evalWith Binary32.rne x

-- `e^0 = 1`, `e^1`, `e^-1` and `e^87`, `e^-87`; out of the interval, the conversion or the
-- bit cast has no value. (The bits are those of `Binary32.rne`; the error bound is the
-- theorem cited above.)
#guard value Binary32.rne 0x00000000 = some 0x3F800000
#guard value Binary32.rne 0x3F800000 = some 0x402DF854
#guard value Binary32.rne 0xBF800000 = some 0x3EBC5AB2
#guard (value Binary32.rne 0x42AE0000).isSome && (value Binary32.rne 0xC2AE0000).isSome
#guard value Binary32.rne 0x7F800000 = none
#guard value Binary32.rne 0xC3000000 = none

/-! ## Two copies in one program -/

/-- `0.7 * exp(-a²) + 0.6 * exp(-b²)`: two copies of the declarations, with the prefixes `ea_`
and `eb_`, each with its own argument expression. -/
def twoBumps : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := decls "ea_" (.sub (.lit 0 1) (.mul (.var "a") (.var "a"))) ++
    decls "eb_" (.sub (.lit 0 1) (.mul (.var "b") (.var "b")))
  result := .add (.mul (.lit 7 1) (result "ea_")) (.mul (.lit 6 1) (result "eb_"))

theorem twoBumps_checked : twoBumps.checked = true := by decide

-- The same prefix twice declares the same names, which the check refuses.
#guard ({ twoBumps with
  decls := decls "e_" (.sub (.lit 0 1) (.mul (.var "a") (.var "a"))) ++
    decls "e_" (.sub (.lit 0 1) (.mul (.var "b") (.var "b")))
  result := .add (.mul (.lit 7 1) (result "e_")) (.mul (.lit 6 1) (result "e_")) } : F32Program).checked
  = false

-- Its value is the sum of the two `value`s, at `0`, `±1`, `0.5`, a NaN and `10` (whose square
-- is out of the interval, so that the bump has no value).
#guard [(0x00000000, 0x00000000), (0x3F800000, 0xBF800000), (0x3F000000, 0x7FC00000),
  (0x41200000, 0x3F800000)].all fun (a, b) =>
  let ops := Binary32.rne
  twoBumps.eval [.inr a, .inr b] = (do
    let u ← value ops (ops.sub (ops.ofDecimal 0 1) (ops.mul a a))
    let w ← value ops (ops.sub (ops.ofDecimal 0 1) (ops.mul b b))
    pure (ops.add (ops.mul (ops.ofDecimal 7 1) u) (ops.mul (ops.ofDecimal 6 1) w)))
#guard twoBumps.eval [.inr 0x41200000, .inr 0] = none

end Evidentc.Ir.Exp

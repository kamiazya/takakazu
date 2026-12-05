import ComplexPairs.Defs

/-!
# Smith's division with the choice in the shared IR

`ComplexPairs.Defs` generates the two branches of Smith's algorithm, `smithC` and `smithD`,
and leaves the choice between them to the caller. This module generates the division with the
choice, on the comparison of the shared IR (`Evidentc.Ir.FExpr.selectLt`, `a < b`; in
`Evidentc.Binary32.rne`, IEEE 754 compareQuietLess): `smithD` where `|c| < |d|` and `smithC`
otherwise (`divSmithSel`), with each magnitude written with the same comparison (`absSel`:
`0 − x` if `x < 0`, otherwise `x`).

`divSmithSel` is not `divSmith` of `ComplexPairs.Defs` with `absLe`: it reads `|c| < |d|`
where `divSmith32` reads `absLe d c`, so the two choose different branches where `c` or `d` is
a NaN (`ops.lt` is then false). Both branches then give the pair `(nan, nan)` in
`Evidentc.Binary32.rne`, and over `rne` the two divisions have the same bits on every input
(`divSmithSel_eq_divSmith32` of `ComplexPairs.Proof.Select`); they are also compared on the
vectors (`generate smith-sel`, and the compiled Rust in vectors_cpu.rs).

The programs evaluate every declaration of both branches before the choice, and so does the
WGSL `select` they are lowered to. Where the branch that is not chosen divides by zero or
overflows (for one, `d = 0` makes `smithD` divide by zero), WGSL's Finite Math Assumption
(§ 15.7.2) lets the implementation treat the result of the `select` as an indeterminate value,
so the WGSL functions are not claimed to compute the model there; the Rust `if` evaluates only
the chosen value of the last division, after the declarations of both branches
(`Evidentc.Target.Rust`, `Evidentc.Target.Wgsl`).

This module depends on Lean core and evidentc only.
-/

set_option exponentiation.threshold 512

namespace ComplexPairs

open Evidentc Evidentc.Ir Evidentc.Binary32

section Generic

variable {F : Type} (ops : Binary32Ops F)

/-- `|x|` written with the comparison of the interface: `0 − x` if `x < 0`, otherwise `x`
(in `Evidentc.Binary32.rne`, a NaN and both zeros are kept as they are). -/
def absSel (x : F) : F :=
  if ops.lt x (ops.ofDecimal 0 0) then ops.sub (ops.ofDecimal 0 0) x else x

/-- `z / w` by Smith's algorithm with the branch chosen by the comparison of the interface:
`smithD` if `|c| < |d|` (`absSel`, `ops.lt`), otherwise `smithC`, so `smithC` also where `c`
or `d` is a NaN. Each component is chosen on its own, as the generated functions do. -/
def divSmithSel (z w : F × F) : F × F :=
  (if ops.lt (absSel ops w.1) (absSel ops w.2) then (smithD ops z w).1 else (smithC ops z w).1,
   if ops.lt (absSel ops w.1) (absSel ops w.2) then (smithD ops z w).2 else (smithC ops z w).2)

end Generic

/-- `|x|` in the shared IR: `selectLt x 0 (0 − x) x`. -/
def absExpr (n : String) : FExpr := .selectLt (v n) (.lit 0 0) (.sub (.lit 0 0) (v n)) (v n)

/-- The declarations of Smith's division with the choice in the IR: both magnitudes and the
ratio and the denominator of both branches. Every one is evaluated, whichever branch is chosen. -/
def smithDecls : List (String × FExpr) :=
  [("ac", absExpr "c"), ("ad", absExpr "d"),
   ("rc", .div (v "d") (v "c")), ("tc", .add (v "c") (.mul (v "d") (v "rc"))),
   ("rd", .div (v "c") (v "d")), ("td", .add (.mul (v "c") (v "rd")) (v "d"))]

def smithReProgram : F32Program where
  params := params
  body := []
  decls := smithDecls
  result := .selectLt (v "ac") (v "ad") (.div (.add (.mul (v "a") (v "rd")) (v "b")) (v "td"))
    (.div (.add (v "a") (.mul (v "b") (v "rc"))) (v "tc"))

def smithImProgram : F32Program where
  params := params
  body := []
  decls := smithDecls
  result := .selectLt (v "ac") (v "ad") (.div (.sub (.mul (v "b") (v "rd")) (v "a")) (v "td"))
    (.div (.sub (v "b") (.mul (v "a") (v "rc"))) (v "tc"))

section Value

variable {F : Type} (ops : Binary32Ops F) (a b c d : F)

theorem smithReProgram_evalWith :
    smithReProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).1 := rfl
theorem smithImProgram_evalWith :
    smithImProgram.evalWith ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).2 := rfl

end Value

def smithReName : String := "complex_div_smith_re"
def smithImName : String := "complex_div_smith_im"

theorem smithReProgram_checked : smithReProgram.checked = true := by decide +kernel
theorem smithImProgram_checked : smithImProgram.checked = true := by decide +kernel

def smithReRust : Rust.F32FnDef := smithReProgram.toRust smithReName
def smithReWgsl : Wgsl.F32FnDef := smithReProgram.toWgsl smithReName
def smithImRust : Rust.F32FnDef := smithImProgram.toRust smithImName
def smithImWgsl : Wgsl.F32FnDef := smithImProgram.toWgsl smithImName

theorem smithRe_toRust? : smithReProgram.toRust? smithReName = .ok smithReRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithReProgram_checked]; rfl
theorem smithRe_toWgsl? : smithReProgram.toWgsl? smithReName = .ok smithReWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithReProgram_checked]; rfl
theorem smithIm_toRust? : smithImProgram.toRust? smithImName = .ok smithImRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smithImProgram_checked]; rfl
theorem smithIm_toWgsl? : smithImProgram.toWgsl? smithImName = .ok smithImWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smithImProgram_checked]; rfl

section Lowered

variable {F : Type} (ops : Binary32Ops F) (a b c d : F)

theorem smithReRust_evalF32 :
    smithReRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).1 := by
  exact (Ir.F32Program.toRust?_eval ops smithReName smithReProgram smithReRust smithRe_toRust? _).trans
    (smithReProgram_evalWith ops a b c d)

theorem smithReWgsl_evalF32 :
    smithReWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).1 := by
  exact (Ir.F32Program.toWgsl?_eval ops smithReName smithReProgram smithReWgsl smithRe_toWgsl? _).trans
    (smithReProgram_evalWith ops a b c d)

theorem smithImRust_evalF32 :
    smithImRust.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).2 := by
  exact (Ir.F32Program.toRust?_eval ops smithImName smithImProgram smithImRust smithIm_toRust? _).trans
    (smithImProgram_evalWith ops a b c d)

theorem smithImWgsl_evalF32 :
    smithImWgsl.evalF32 ops [.inr a, .inr b, .inr c, .inr d] = some (divSmithSel ops (a, b) (c, d)).2 := by
  exact (Ir.F32Program.toWgsl?_eval ops smithImName smithImProgram smithImWgsl smithIm_toWgsl? _).trans
    (smithImProgram_evalWith ops a b c d)

end Lowered

/-- No `+`, `-`, `*` or `/` of the WGSL ASTs of Smith's division with the choice in the IR is a
const-expression. -/
theorem smith_wgsl_noConstArith :
    smithReWgsl.noConstArith = true ∧ smithImWgsl.noConstArith = true :=
  ⟨Ir.F32Program.toWgsl?_noConstArith _ _ _ smithRe_toWgsl?,
    Ir.F32Program.toWgsl?_noConstArith _ _ _ smithIm_toWgsl?⟩

end ComplexPairs

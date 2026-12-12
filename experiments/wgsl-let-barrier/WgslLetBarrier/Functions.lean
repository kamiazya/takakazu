import WgslLetBarrier.LetSplit
import WgslReassociation.Application

/-!
# H2: the functions

PREREGISTRATION.md, section 3.6. The decision functions F1–F4 (`f32` parameters, no statements,
no declarations), and the `F32Program`s behind the twelve functions of
`WgslReassociation.examined`, with the fact that each lowered under its name is that entry.
-/

namespace WgslLetBarrier

open Evidentc Evidentc.Ir

private def v (n : String) : FExpr := .var n

/-- `(x*x)*x`, written as products, not as a power. -/
def cube (x : String) : FExpr := .mul (.mul (v x) (v x)) (v x)

/-- F1 `cube_lit_diff(rl, rm)`: `((rl*rl)*rl)*k1 - ((rm*rm)*rm)*k2`, with `k1` and `-k2` the
first row of the published inverse OKLab matrix, as ten-digit literals. -/
def f1 : F32Program :=
  ⟨[("rl", .f32), ("rm", .f32)], [], [],
    .sub (.mul (cube "rl") (.lit 40767416621 10)) (.mul (cube "rm") (.lit 33077115913 10))⟩

/-- F2 `cube(r)`: `(r*r)*r`. -/
def f2 : F32Program := ⟨[("r", .f32)], [], [], cube "r"⟩

/-- F3 `cube_tenth(r)`: `((r*r)*r)*0.1` (wgsl-reassociation's C1). -/
def f3 : F32Program := ⟨[("r", .f32)], [], [], .mul (cube "r") (.lit 1 1)⟩

/-- F4 `sum_lit(l, a, b)`: `(l + a*0.1) + b*0.3` (wgsl-reassociation's C2). -/
def f4 : F32Program :=
  ⟨[("l", .f32), ("a", .f32), ("b", .f32)], [], [],
    .add (.add (v "l") (.mul (v "a") (.lit 1 1))) (.mul (v "b") (.lit 3 1))⟩

/-- The decision functions: (name, program). -/
def decisions : List (String × F32Program) :=
  [("cube_lit_diff", f1), ("cube", f2), ("cube_tenth", f3), ("sum_lit", f4)]

/-- The programs behind `WgslReassociation.examined`: (experiment, name, program). -/
def applications : List (String × String × F32Program) :=
  [("two-sum", TwoSum.fastName, TwoSum.fastProgram), ("two-sum", TwoSum.twoName, TwoSum.twoProgram),
    ("two-sum", TwoSum.dekkerName, TwoSum.dekkerProgram),
    ("posterize-f32", PosterizeF32.fnName, PosterizeF32.program),
    ("posterize-f32", PosterizeF32.floorName, PosterizeF32.floorProgram),
    ("posterize-f32", PosterizeF32.fractName, PosterizeF32.fractProgram),
    ("f32-transcendentals", F32Transcendentals.logFnName, F32Transcendentals.Log.program),
    ("f32-transcendentals", F32Transcendentals.SinCos.sinName, F32Transcendentals.SinCos.sinProgram),
    ("f32-transcendentals", F32Transcendentals.SinCos.cosName, F32Transcendentals.SinCos.cosProgram),
    ("f32-transcendentals", F32Transcendentals.Rings.name, F32Transcendentals.Rings.program),
    ("dimensioned-quantities", "rayleigh", Dimensioned.rayleighIr),
    ("evidentc", "exp_f32", Ir.Exp.program)]

/-- Each program lowered under its name is the entry of `examined` (kernel-decided). -/
theorem applications_examined :
    applications.map (fun a => (a.1, a.2.2.toWgsl a.2.1)) = WgslReassociation.examined := rfl

/-- All sixteen: (name, program). -/
def sixteen : List (String × F32Program) :=
  decisions ++ applications.map (·.2)

end WgslLetBarrier

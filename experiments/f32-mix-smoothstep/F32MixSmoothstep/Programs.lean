import F32MixSmoothstep.Defs
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# H3: two programs and their lowerings

`mixProgram` (parameters `a`, `b`, `t`, result `mix a b t`) and `smoothstepProgram` (parameters
`lo`, `hi`, `x`, result `smoothstep lo hi x`) are checked (`Evidentc.Ir.F32Program.checked`). Their
Rust and WGSL ASTs are the outputs of the checked lowerings of the evidentc library, and return
the programs' values over every binary32 interface on every list of arguments, as instances of
`Evidentc.Ir.F32Program.toRust?_eval` and `Evidentc.Ir.F32Program.toWgsl?_eval`; no `+`, `-`,
`*` or `/` of the WGSL is a const-expression (`Evidentc.Ir.F32Program.toWgsl?_noConstArith`).
No lowering code is added here. That the printed code calls no built-in `mix` or `smoothstep`
is checked by the `#guard` tests below and by a search in check.sh, not proven.
-/

namespace F32MixSmoothstep

open Evidentc Evidentc.Ir

def mixProgram : F32Program where
  params := [("a", .f32), ("b", .f32), ("t", .f32)]
  body := []
  decls := []
  result := mix (.var "a") (.var "b") (.var "t")

def smoothstepProgram : F32Program where
  params := [("lo", .f32), ("hi", .f32), ("x", .f32)]
  body := []
  decls := []
  result := smoothstep (.var "lo") (.var "hi") (.var "x")

theorem mixProgram_checked : mixProgram.checked = true := by decide

theorem smoothstepProgram_checked : smoothstepProgram.checked = true := by decide

def mixName : String := "mix_of"
def smoothstepName : String := "smoothstep_of"

def mixRust : Rust.F32FnDef := mixProgram.toRust mixName
def smoothstepRust : Rust.F32FnDef := smoothstepProgram.toRust smoothstepName
def mixWgsl : Wgsl.F32FnDef := mixProgram.toWgsl mixName
def smoothstepWgsl : Wgsl.F32FnDef := smoothstepProgram.toWgsl smoothstepName

theorem mixProgram_toRust? : mixProgram.toRust? mixName = .ok mixRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos mixProgram_checked]; rfl

theorem smoothstepProgram_toRust? : smoothstepProgram.toRust? smoothstepName = .ok smoothstepRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos smoothstepProgram_checked]; rfl

theorem mixProgram_toWgsl? : mixProgram.toWgsl? mixName = .ok mixWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos mixProgram_checked]; rfl

theorem smoothstepProgram_toWgsl? : smoothstepProgram.toWgsl? smoothstepName = .ok smoothstepWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos smoothstepProgram_checked]; rfl

/-- **H3.** The four ASTs return the programs' values over every binary32 interface, on every
list of arguments, and the WGSL has no constant arithmetic. -/
theorem mix_smoothstep_lowerings {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    mixRust.evalF32 ops args = mixProgram.evalWith ops args ∧
    smoothstepRust.evalF32 ops args = smoothstepProgram.evalWith ops args ∧
    mixWgsl.evalF32 ops args = mixProgram.evalWith ops args ∧
    smoothstepWgsl.evalF32 ops args = smoothstepProgram.evalWith ops args ∧
    mixWgsl.noConstArith = true ∧ smoothstepWgsl.noConstArith = true :=
  ⟨mixProgram.toRust?_eval ops mixName mixRust mixProgram_toRust? args,
    smoothstepProgram.toRust?_eval ops smoothstepName smoothstepRust smoothstepProgram_toRust? args,
    mixProgram.toWgsl?_eval ops mixName mixWgsl mixProgram_toWgsl? args,
    smoothstepProgram.toWgsl?_eval ops smoothstepName smoothstepWgsl smoothstepProgram_toWgsl? args,
    mixProgram.toWgsl?_noConstArith mixName mixWgsl mixProgram_toWgsl?,
    smoothstepProgram.toWgsl?_noConstArith smoothstepName smoothstepWgsl smoothstepProgram_toWgsl?⟩

/-- No call of a built-in `mix(` or `smoothstep(` in a printed text (`mix_of(` is not one). -/
def noBuiltinCall (s : String) : Bool :=
  (s.splitOn "mix(").length == 1 && (s.splitOn "smoothstep(").length == 1

#guard [mixRust.print, smoothstepRust.print, mixWgsl.print, smoothstepWgsl.print].all noBuiltinCall
-- The search has teeth: a text with a built-in call is caught.
#guard !noBuiltinCall "return mix(a, b, t);" && !noBuiltinCall "smoothstep(lo, hi, x)"
-- The formula as printed.
#guard mixRust.print = "pub fn mix_of(a: f32, b: f32, t: f32) -> f32 {\n    ((a) * ((1.0) - (t))) + ((b) * (t))\n}"
#guard mixWgsl.print = "fn mix_of(a: f32, b: f32, t: f32) -> f32 {\n    return ((a) * ((1.0) - (t))) + ((b) * (t));\n}"

end F32MixSmoothstep

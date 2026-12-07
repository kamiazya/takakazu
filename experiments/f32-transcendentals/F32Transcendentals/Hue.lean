import Evidentc.Ir.Rename
import F32Transcendentals.Atan2

/-!
# A shading kernel: the unit vector of a hue, as `f32` programs of the IR

A colour helper of a shading kernel reads the hue of a colour from its two chroma axes `a`, `b`
as the angle `atan2(b, a)` and turns it back into a direction with `cos` and `sin`. `Hue`
writes the two programs, as pre-registered in `PREREGISTRATION-atan2.md` (section 10):

```
g = a * a + b * b
h = 10^-12 < g ? atan2_f32(b, a) : 0        // a grey colour has no hue
hue_cos_f32 = cos_f32(h);   hue_sin_f32 = sin_f32(h)
```

Each is one `F32Program`, built from the programs of this experiment without a new operation,
as `sin(ln x)` is (`Rings.lean`):

* the declarations of `Atan2.program` renamed by `Evidentc.Ir.renameDecls` with `atanName`
  (`y` read as `b`, `x` as `a`, the rest prefixed `t_`), then `g` and `h`;
* the declarations of `SinCos.cosProgram` (`sinProgram`) renamed with `cName` (`x` read as `h`,
  the rest prefixed `c_`), then its result renamed alike.

Their values over every binary32 interface are `SinCos.cosValue` (`sinValue`) of `hVal`, the
guarded `Atan2.value` (`cos_evalWith`, `sin_evalWith`), by `rfl`, and their Rust and WGSL ASTs,
from the checked lowerings, return them. There is no hue shift: a shifted angle leaves
`[-π, π]`, where the bound of `sin` and `cos` holds. Their error bounds, to be composed with
mathlib from those of `atan2`, `sin` and `cos` (`ExpF32.HueBound`), are not proven (`README.md`).

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Hue

open Evidentc Evidentc.Ir

/-- The names of `atan2` in the kernel: `y` is `b`, `x` is `a`, the others are prefixed. -/
def atanName (n : String) : String := if n = "y" then "b" else if n = "x" then "a" else "t_" ++ n

/-- The names of `sin` and `cos` in the kernel: `x` is the angle `h`, the others are prefixed. -/
def cName (n : String) : String := if n = "x" then "h" else "c_" ++ n

/-- The guard `10^-12`. -/
def eps : FExpr := .lit 1 12

/-- The declarations up to the angle `h`. -/
def angleDecls : List (String × FExpr) :=
  renameDecls atanName Atan2.decls ++
    [("g", .add (.mul (.var "a") (.var "a")) (.mul (.var "b") (.var "b"))),
     ("h", .selectLt eps (.var "g") (Atan2.program.result.rename atanName) Atan2.zero)]

/-- The kernel with the result `r` of `SinCos`. -/
def kernel (r : FExpr) : F32Program where
  params := [("a", .f32), ("b", .f32)]
  body := []
  decls := angleDecls ++ renameDecls cName SinCos.decls
  result := r.rename cName

/-- `cos h`, the first component of the unit vector of the hue. -/
def cosProgram : F32Program := kernel SinCos.cosProgram.result

/-- `sin h`, the second component. -/
def sinProgram : F32Program := kernel SinCos.sinProgram.result

theorem cosProgram_checked : cosProgram.checked = true := by decide
theorem sinProgram_checked : sinProgram.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The guarded angle over `ops`. -/
def hVal (a b : F) : F :=
  if ops.lt (ops.ofDecimal 1 12) (ops.add (ops.mul a a) (ops.mul b b)) then Atan2.value ops b a
  else ops.ofDecimal 0 1

/-- `hue_cos_f32` has the value `cos_f32` of the guarded `atan2_f32(b, a)` over every binary32
interface, on every pair of arguments. -/
theorem cos_evalWith (a b : F) :
    cosProgram.evalWith ops [.inr a, .inr b] = some (SinCos.cosValue ops (hVal ops a b)) :=
  rfl

/-- `hue_sin_f32` has the value `sin_f32` of the guarded `atan2_f32(b, a)`. -/
theorem sin_evalWith (a b : F) :
    sinProgram.evalWith ops [.inr a, .inr b] = some (SinCos.sinValue ops (hVal ops a b)) :=
  rfl

end Value

theorem cos_eval (a b : BitVec 32) :
    cosProgram.eval [.inr a, .inr b] = some (SinCos.cosValue Binary32.rne (hVal Binary32.rne a b)) :=
  cos_evalWith Binary32.rne a b

theorem sin_eval (a b : BitVec 32) :
    sinProgram.eval [.inr a, .inr b] = some (SinCos.sinValue Binary32.rne (hVal Binary32.rne a b)) :=
  sin_evalWith Binary32.rne a b

/-! ## Rust and WGSL -/

def cosName : String := "hue_cos_f32"
def sinName : String := "hue_sin_f32"

def cosRust : Rust.F32FnDef := cosProgram.toRust cosName
def sinRust : Rust.F32FnDef := sinProgram.toRust sinName
def cosWgsl : Wgsl.F32FnDef := cosProgram.toWgsl cosName
def sinWgsl : Wgsl.F32FnDef := sinProgram.toWgsl sinName

theorem cosProgram_toRust? : cosProgram.toRust? cosName = .ok cosRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos cosProgram_checked]; rfl
theorem sinProgram_toRust? : sinProgram.toRust? sinName = .ok sinRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos sinProgram_checked]; rfl
theorem cosProgram_toWgsl? : cosProgram.toWgsl? cosName = .ok cosWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos cosProgram_checked]; rfl
theorem sinProgram_toWgsl? : sinProgram.toWgsl? sinName = .ok sinWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos sinProgram_checked]; rfl

/-- The Rust AST of `hue_cos_f32` returns the program's value over every binary32 interface. -/
theorem cosRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    cosRust.evalF32 ops [.inr a, .inr b] = some (SinCos.cosValue ops (hVal ops a b)) := by
  rw [Ir.F32Program.toRust?_eval ops cosName cosProgram cosRust cosProgram_toRust?, cos_evalWith]

/-- The Rust AST of `hue_sin_f32` returns the program's value. -/
theorem sinRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    sinRust.evalF32 ops [.inr a, .inr b] = some (SinCos.sinValue ops (hVal ops a b)) := by
  rw [Ir.F32Program.toRust?_eval ops sinName sinProgram sinRust sinProgram_toRust?, sin_evalWith]

/-- The WGSL AST of `hue_cos_f32` returns the program's value. -/
theorem cosWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    cosWgsl.evalF32 ops [.inr a, .inr b] = some (SinCos.cosValue ops (hVal ops a b)) := by
  rw [Ir.F32Program.toWgsl?_eval ops cosName cosProgram cosWgsl cosProgram_toWgsl?, cos_evalWith]

/-- The WGSL AST of `hue_sin_f32` returns the program's value. -/
theorem sinWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    sinWgsl.evalF32 ops [.inr a, .inr b] = some (SinCos.sinValue ops (hVal ops a b)) := by
  rw [Ir.F32Program.toWgsl?_eval ops sinName sinProgram sinWgsl sinProgram_toWgsl?, sin_evalWith]

/-- No `+`, `-`, `*` or `trunc` of the WGSL ASTs is a const-expression. -/
theorem cosWgsl_noConstArith : cosWgsl.noConstArith = true :=
  cosProgram.toWgsl?_noConstArith cosName cosWgsl cosProgram_toWgsl?
theorem sinWgsl_noConstArith : sinWgsl.noConstArith = true :=
  sinProgram.toWgsl?_noConstArith sinName sinWgsl sinProgram_toWgsl?

-- A grey colour: `(1, 0)`. The hue of `(0, 1)` is `fl(π/2)`, whose `cos` is not `0` but tiny.
#guard SinCos.cosValue Binary32.rne (hVal Binary32.rne 0x00000000 0x00000000) = 0x3F800000
#guard SinCos.sinValue Binary32.rne (hVal Binary32.rne 0x00000000 0x00000000) = 0x00000000
#guard SinCos.cosValue Binary32.rne (hVal Binary32.rne 0x3F800000 0x00000000) = 0x3F800000

end F32Transcendentals.Hue

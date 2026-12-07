import F32Transcendentals.Hue

/-!
# Mutants of the hue kernel, the negative controls of its measurement

Each mutant changes one part of `Hue.cosProgram` or `Hue.sinProgram` and is emitted through the
same Rust lowering under the same name, so that `check.sh` runs it through the measurement that
the programs pass (`hue_cpu.rs mutant`, the bound on S5), as section 10 of
`PREREGISTRATION-atan2.md` fixes them:

* `swap-cs`: `cos` and `sin` exchanged (`hue_cos_f32` computes `sin h`, `hue_sin_f32` `cos h`);
* `swap-ab`: `atan2(a, b)` in place of `atan2(b, a)`.

They are not models: nothing is proven about them. This module depends on Lean core and
evidentc only.
-/

namespace F32Transcendentals.HueMutant

open Evidentc Evidentc.Ir F32Transcendentals.Hue

/-- The names of `atan2` with `y` read as `a` and `x` as `b`. -/
def atanNameAB (n : String) : String :=
  if n = "y" then "a" else if n = "x" then "b" else "t_" ++ n

/-- A kernel with `atan2(a, b)`. -/
def swapAB (p : F32Program) : F32Program :=
  { p with
    decls := renameDecls atanNameAB Atan2.decls ++ (p.decls.drop Atan2.decls.length).map fun d =>
      if d.1 = "h" then ("h", .selectLt eps (.var "g") (Atan2.program.result.rename atanNameAB)
        Atan2.zero) else d }

/-- The mutants by name, as pairs of the two programs `(hue_cos_f32, hue_sin_f32)`. -/
def all : List (String × F32Program × F32Program) :=
  [("swap-cs", (sinProgram, cosProgram)),
   ("swap-ab", (swapAB cosProgram, swapAB sinProgram))]

-- Each mutant passes the IR's checks and differs from the kernel.
#guard all.all fun m => m.2.1.checked && m.2.2.checked && m.2.1 != cosProgram &&
  m.2.2 != sinProgram

end F32Transcendentals.HueMutant

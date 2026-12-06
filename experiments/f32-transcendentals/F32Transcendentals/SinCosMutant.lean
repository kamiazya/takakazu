import F32Transcendentals.SinCos

/-!
# Mutants of `sin` and `cos`, the negative controls of the measurement

Each mutant changes one part of `F32Transcendentals.SinCos.sinProgram` and `cosProgram`, and is emitted
through the same Rust lowering, so that `check.sh` runs it through the measurement that the
programs pass (`sincos_cpu.rs`):

* `quadrant`: the quadrants 1 and 3 exchanged in the choice;
* `noSin9`: the last coefficient of the `sin` polynomial, `1/9!`, dropped (degree 7);
* `noLo`: the third part of the Cody–Waite split, `k * pio2Lo`, dropped.

They are not models: nothing is proven about them. This module depends on Lean core and
evidentc only.
-/

namespace F32Transcendentals.SinCosMutant

open Evidentc Evidentc.Ir F32Transcendentals.SinCos

/-- The declarations with the declaration `name` replaced by `e`. -/
def replace (name : String) (e : FExpr) : List (String × FExpr) :=
  decls.map fun d => if d.1 = name then (name, e) else d

/-- The pair of programs of a mutant, from its declarations and its two choices. -/
def pair (ds : List (String × FExpr)) (sinRes cosRes : FExpr) : F32Program × F32Program :=
  (⟨[("x", .f32)], [], ds, sinRes⟩, ⟨[("x", .f32)], [], ds, cosRes⟩)

/-- The quadrants 1 and 3 exchanged. -/
def quadrant : F32Program × F32Program :=
  pair decls (select4 (.var "s") (.var "nc") (.var "ns") (.var "c"))
    (select4 (.var "c") (.var "s") (.var "nc") (.var "ns"))

/-- The `sin` polynomial without its last coefficient. -/
def noSin9 : F32Program × F32Program :=
  pair (replace "ps" (hornerAlt (sinCoeffs.take 3))) sinProgram.result cosProgram.result

/-- The reduction without the third part of `π/2`. -/
def noLo : F32Program × F32Program :=
  pair (replace "r" (.add (.sub (.var "x") (.mul (.var "k") pio2Hi)) (.mul (.var "k") pio2Mid)))
    sinProgram.result cosProgram.result

/-- The mutants by name. -/
def all : List (String × (F32Program × F32Program)) :=
  [("quadrant", quadrant), ("no-sin9", noSin9), ("no-lo", noLo)]

-- Each mutant passes the IR's checks, so the lowering prints it as it prints the programs.
#guard all.all fun m => m.2.1.checked && m.2.2.checked

end F32Transcendentals.SinCosMutant

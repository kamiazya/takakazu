import F32Transcendentals.Rings

/-!
# Mutants of the kernel `sin(ln x)`, the negative controls of the measurement

Each mutant changes one part of `F32Transcendentals.Rings.program`, and is emitted through the
same Rust lowering under the same name, so that `check.sh` runs it through the measurement that
the kernel passes (`rings_cpu.rs`):

* `cos`: the result of `cosProgram` in place of that of `sinProgram`, that is `cos(ln x)`;
* `no-ln2lo`: the low part of `ln 2` dropped from the reconstruction of `log`, `lnx` computed
  as `k * ln2Hi + l`.

They are not models: nothing is proven about them. This module depends on Lean core and
evidentc only.
-/

namespace F32Transcendentals.RingsMutant

open Evidentc Evidentc.Ir F32Transcendentals.Rings

/-- `cos(ln x)`. -/
def cos : F32Program := { program with result := renameSin SinCos.cosProgram.result }

/-- `sin(ln x)` with `ln x` computed without `k * ln2Lo`. -/
def noLn2Lo : F32Program :=
  { program with
    decls := program.decls.map fun d =>
      if d.1 = "lnx" then ("lnx", .add (.mul (.var "k") Exp.ln2Hi) (.var "l")) else d }

/-- The mutants by name. -/
def all : List (String × F32Program) := [("cos", cos), ("no-ln2lo", noLn2Lo)]

-- Each mutant passes the IR's checks, so the lowering prints it as it prints the kernel, and
-- each differs from the kernel.
#guard all.all fun m => m.2.checked && m.2 != program

end F32Transcendentals.RingsMutant

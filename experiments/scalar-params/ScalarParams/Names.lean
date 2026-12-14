import Evidentc

/-!
# The names before the move to evidentc

The programs with scalar parameters, their Rust and WGSL functions and the lowerings moved from
this experiment (namespaces `ScalarParams`, `ScalarParams.Rust`, `ScalarParams.Wgsl`) to the
evidentc library (`Evidentc.Ir.Params` and its submodules; namespaces `Evidentc.Ir`,
`Evidentc.Rust`, `Evidentc.Wgsl`). The claims of this experiment and the governance units of
scalar-params name the theorems and definitions by their names before the move. Each theorem name
below is a theorem with the same statement as the moved one, proven by it, so the claims' evidence
keeps naming theorems that exist and whose axioms `Axioms.lean` prints. The definitions that the
claims' scope names (`ParamProgram`, `ParamProgram.checked`, `ParamProgram.runWith`,
`Rust.PFnDef`, `Wgsl.PFnDef` and the `u32` ones) are the moved definitions.

The modules of this experiment that use the library (`ScalarParams.Wave`, `.Gather`, `.Mutant`,
`.U32Heat`, `.U32Mutant`) do not import this module, so they see one name for each theorem; the
modules under the old names (`ScalarParams.Ir`, `.Target`, `.Lower`, `.U32Ir`, `.U32Target`,
`.U32Lower`) import it with the library's module.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace ScalarParams

/-- `Evidentc.Ir.ParamProgram`, under its name before the move. -/
abbrev ParamProgram := Evidentc.Ir.ParamProgram
/-- `Evidentc.Ir.ParamProgram.checked`, under its name before the move. -/
abbrev ParamProgram.checked := @Evidentc.Ir.ParamProgram.checked
/-- `Evidentc.Ir.ParamProgram.runWith`, under its name before the move. -/
abbrev ParamProgram.runWith := @Evidentc.Ir.ParamProgram.runWith
/-- `Evidentc.Rust.PFnDef`, under its name before the move. -/
abbrev Rust.PFnDef := Evidentc.Rust.PFnDef
/-- `Evidentc.Wgsl.PFnDef`, under its name before the move. -/
abbrev Wgsl.PFnDef := Evidentc.Wgsl.PFnDef
/-- `Evidentc.Ir.U32ParamProgram`, under its name before the move. -/
abbrev U32ParamProgram := Evidentc.Ir.U32ParamProgram
/-- `Evidentc.Ir.U32ParamProgram.runWith`, under its name before the move. -/
abbrev U32ParamProgram.runWith := @Evidentc.Ir.U32ParamProgram.runWith
/-- `Evidentc.Ir.U32ParamProgram.stateChecked`, under its name before the move. -/
abbrev U32ParamProgram.stateChecked := @Evidentc.Ir.U32ParamProgram.stateChecked
/-- `Evidentc.Rust.U32PFnDef`, under its name before the move. -/
abbrev Rust.U32PFnDef := Evidentc.Rust.U32PFnDef
/-- `Evidentc.Wgsl.U32PFnDef`, under its name before the move. -/
abbrev Wgsl.U32PFnDef := Evidentc.Wgsl.U32PFnDef

-- f32 parameters: semantics, check and lowerings (unit scalar-params/lowering).
theorem ParamProgram.runWith_nil : type_of% @Evidentc.Ir.ParamProgram.runWith_nil :=
  @Evidentc.Ir.ParamProgram.runWith_nil
theorem ParamProgram.checked_nil : type_of% @Evidentc.Ir.ParamProgram.checked_nil :=
  @Evidentc.Ir.ParamProgram.checked_nil
theorem ParamProgram.runWith_eq_run : type_of% @Evidentc.Ir.ParamProgram.runWith_eq_run :=
  @Evidentc.Ir.ParamProgram.runWith_eq_run
theorem ParamProgram.toRust_runWith : type_of% @Evidentc.Ir.ParamProgram.toRust_runWith :=
  @Evidentc.Ir.ParamProgram.toRust_runWith
theorem ParamProgram.toRust_run : type_of% @Evidentc.Ir.ParamProgram.toRust_run :=
  @Evidentc.Ir.ParamProgram.toRust_run
theorem ParamProgram.toRust?_runWith : type_of% @Evidentc.Ir.ParamProgram.toRust?_runWith :=
  @Evidentc.Ir.ParamProgram.toRust?_runWith
theorem ParamProgram.toWgsl_runWith : type_of% @Evidentc.Ir.ParamProgram.toWgsl_runWith :=
  @Evidentc.Ir.ParamProgram.toWgsl_runWith
theorem ParamProgram.toWgsl_run : type_of% @Evidentc.Ir.ParamProgram.toWgsl_run :=
  @Evidentc.Ir.ParamProgram.toWgsl_run
theorem ParamProgram.toWgsl?_runWith : type_of% @Evidentc.Ir.ParamProgram.toWgsl?_runWith :=
  @Evidentc.Ir.ParamProgram.toWgsl?_runWith
theorem ParamProgram.toWgsl_noConstArith : type_of% @Evidentc.Ir.ParamProgram.toWgsl_noConstArith :=
  @Evidentc.Ir.ParamProgram.toWgsl_noConstArith
theorem ParamProgram.toWgsl?_noConstArith : type_of% @Evidentc.Ir.ParamProgram.toWgsl?_noConstArith :=
  @Evidentc.Ir.ParamProgram.toWgsl?_noConstArith
theorem Rust.PFnDef.print_nil : type_of% @Evidentc.Rust.PFnDef.print_nil :=
  @Evidentc.Rust.PFnDef.print_nil
theorem Rust.PFnDef.run_nil : type_of% @Evidentc.Rust.PFnDef.run_nil :=
  @Evidentc.Rust.PFnDef.run_nil
theorem Wgsl.PFnDef.print_nil : type_of% @Evidentc.Wgsl.PFnDef.print_nil :=
  @Evidentc.Wgsl.PFnDef.print_nil
theorem Wgsl.PFnDef.run_nil : type_of% @Evidentc.Wgsl.PFnDef.run_nil :=
  @Evidentc.Wgsl.PFnDef.run_nil

-- u32 parameters (unit scalar-params/u32).
theorem U32ParamProgram.runWith_nil : type_of% @Evidentc.Ir.U32ParamProgram.runWith_nil :=
  @Evidentc.Ir.U32ParamProgram.runWith_nil
theorem U32ParamProgram.checked_nil : type_of% @Evidentc.Ir.U32ParamProgram.checked_nil :=
  @Evidentc.Ir.U32ParamProgram.checked_nil
theorem U32ParamProgram.stateChecked_nil : type_of% @Evidentc.Ir.U32ParamProgram.stateChecked_nil :=
  @Evidentc.Ir.U32ParamProgram.stateChecked_nil
theorem U32ParamProgram.runWith_eq_run : type_of% @Evidentc.Ir.U32ParamProgram.runWith_eq_run :=
  @Evidentc.Ir.U32ParamProgram.runWith_eq_run
theorem U32ParamProgram.toRust_runWith : type_of% @Evidentc.Ir.U32ParamProgram.toRust_runWith :=
  @Evidentc.Ir.U32ParamProgram.toRust_runWith
theorem U32ParamProgram.toRust_run : type_of% @Evidentc.Ir.U32ParamProgram.toRust_run :=
  @Evidentc.Ir.U32ParamProgram.toRust_run
theorem U32ParamProgram.toRust?_runWith : type_of% @Evidentc.Ir.U32ParamProgram.toRust?_runWith :=
  @Evidentc.Ir.U32ParamProgram.toRust?_runWith
theorem U32ParamProgram.toRust_nil : type_of% @Evidentc.Ir.U32ParamProgram.toRust_nil :=
  @Evidentc.Ir.U32ParamProgram.toRust_nil
theorem U32ParamProgram.toWgsl_runWith : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl_runWith :=
  @Evidentc.Ir.U32ParamProgram.toWgsl_runWith
theorem U32ParamProgram.toWgsl_run : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl_run :=
  @Evidentc.Ir.U32ParamProgram.toWgsl_run
theorem U32ParamProgram.toWgsl?_runWith : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl?_runWith :=
  @Evidentc.Ir.U32ParamProgram.toWgsl?_runWith
theorem U32ParamProgram.toWgsl_noConstArith : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl_noConstArith :=
  @Evidentc.Ir.U32ParamProgram.toWgsl_noConstArith
theorem U32ParamProgram.toWgsl?_noConstArith : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl?_noConstArith :=
  @Evidentc.Ir.U32ParamProgram.toWgsl?_noConstArith
theorem U32ParamProgram.toWgsl_nil : type_of% @Evidentc.Ir.U32ParamProgram.toWgsl_nil :=
  @Evidentc.Ir.U32ParamProgram.toWgsl_nil
theorem Rust.U32PFnDef.print_nil : type_of% @Evidentc.Rust.U32PFnDef.print_nil :=
  @Evidentc.Rust.U32PFnDef.print_nil
theorem Rust.U32PFnDef.run_nil : type_of% @Evidentc.Rust.U32PFnDef.run_nil :=
  @Evidentc.Rust.U32PFnDef.run_nil
theorem Wgsl.U32PFnDef.print_nil : type_of% @Evidentc.Wgsl.U32PFnDef.print_nil :=
  @Evidentc.Wgsl.U32PFnDef.print_nil
theorem Wgsl.U32PFnDef.run_nil : type_of% @Evidentc.Wgsl.U32PFnDef.run_nil :=
  @Evidentc.Wgsl.U32PFnDef.run_nil

end ScalarParams

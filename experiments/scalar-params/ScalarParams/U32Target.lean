import Evidentc.Ir.Params.U32Target

/-!
# `ScalarParams.U32Target`, moved to `Evidentc.Ir.Params.U32Target`

This module held the Rust and WGSL `u32` indexed functions with `u32` parameters, their semantics
and printers. They moved to the evidentc library, module `Evidentc.Ir.Params.U32Target`; this module
imports it and declares the theorems and definitions that this module held under their names
before the move, each theorem with the moved theorem's statement, proven by it. It stays under its old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

/-- `Evidentc.Rust.U32PFnDef`, under its name before the move. -/
abbrev Rust.U32PFnDef := Evidentc.Rust.U32PFnDef

/-- `Evidentc.Wgsl.U32PFnDef`, under its name before the move. -/
abbrev Wgsl.U32PFnDef := Evidentc.Wgsl.U32PFnDef

theorem Rust.U32PFnDef.print_nil : type_of% @Evidentc.Rust.U32PFnDef.print_nil :=
  @Evidentc.Rust.U32PFnDef.print_nil

theorem Rust.U32PFnDef.run_nil : type_of% @Evidentc.Rust.U32PFnDef.run_nil :=
  @Evidentc.Rust.U32PFnDef.run_nil

theorem Wgsl.U32PFnDef.print_nil : type_of% @Evidentc.Wgsl.U32PFnDef.print_nil :=
  @Evidentc.Wgsl.U32PFnDef.print_nil

theorem Wgsl.U32PFnDef.run_nil : type_of% @Evidentc.Wgsl.U32PFnDef.run_nil :=
  @Evidentc.Wgsl.U32PFnDef.run_nil

end ScalarParams

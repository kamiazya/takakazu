import Evidentc.Ir.Params.Target

/-!
# `ScalarParams.Target`, moved to `Evidentc.Ir.Params.Target`

This module held the Rust and WGSL `f32` indexed functions with scalar parameters, their semantics
and printers. They moved to the evidentc library, module `Evidentc.Ir.Params.Target`; this module
imports it and declares the theorems and definitions that this module held under their names
before the move, each theorem with the moved theorem's statement, proven by it. It stays under its old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

/-- `Evidentc.Rust.PFnDef`, under its name before the move. -/
abbrev Rust.PFnDef := Evidentc.Rust.PFnDef

/-- `Evidentc.Wgsl.PFnDef`, under its name before the move. -/
abbrev Wgsl.PFnDef := Evidentc.Wgsl.PFnDef

theorem Rust.PFnDef.print_nil : type_of% @Evidentc.Rust.PFnDef.print_nil :=
  @Evidentc.Rust.PFnDef.print_nil

theorem Rust.PFnDef.run_nil : type_of% @Evidentc.Rust.PFnDef.run_nil :=
  @Evidentc.Rust.PFnDef.run_nil

theorem Wgsl.PFnDef.print_nil : type_of% @Evidentc.Wgsl.PFnDef.print_nil :=
  @Evidentc.Wgsl.PFnDef.print_nil

theorem Wgsl.PFnDef.run_nil : type_of% @Evidentc.Wgsl.PFnDef.run_nil :=
  @Evidentc.Wgsl.PFnDef.run_nil

end ScalarParams

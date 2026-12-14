import Evidentc.Ir.Params.U32

/-!
# `ScalarParams.U32Ir`, moved to `Evidentc.Ir.Params.U32`

This module held the `u32` indexed programs with `u32` parameters, their semantics and check. They
moved to the evidentc library, module `Evidentc.Ir.Params.U32`; this module imports it and declares
the theorems and definitions that this module held under their names before the move, each
theorem with the moved theorem's statement, proven by it. It stays under its
old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

/-- `Evidentc.Ir.U32ParamProgram`, under its name before the move. -/
abbrev U32ParamProgram := Evidentc.Ir.U32ParamProgram

/-- `Evidentc.Ir.U32ParamProgram.runWith`, under its name before the move. -/
abbrev U32ParamProgram.runWith := @Evidentc.Ir.U32ParamProgram.runWith

/-- `Evidentc.Ir.U32ParamProgram.stateChecked`, under its name before the move. -/
abbrev U32ParamProgram.stateChecked := @Evidentc.Ir.U32ParamProgram.stateChecked

theorem U32ParamProgram.runWith_nil : type_of% @Evidentc.Ir.U32ParamProgram.runWith_nil :=
  @Evidentc.Ir.U32ParamProgram.runWith_nil

theorem U32ParamProgram.checked_nil : type_of% @Evidentc.Ir.U32ParamProgram.checked_nil :=
  @Evidentc.Ir.U32ParamProgram.checked_nil

theorem U32ParamProgram.stateChecked_nil : type_of% @Evidentc.Ir.U32ParamProgram.stateChecked_nil :=
  @Evidentc.Ir.U32ParamProgram.stateChecked_nil

theorem U32ParamProgram.runWith_eq_run : type_of% @Evidentc.Ir.U32ParamProgram.runWith_eq_run :=
  @Evidentc.Ir.U32ParamProgram.runWith_eq_run

end ScalarParams

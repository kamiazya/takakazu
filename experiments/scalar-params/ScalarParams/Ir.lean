import Evidentc.Ir.Params

/-!
# `ScalarParams.Ir`, moved to `Evidentc.Ir.Params`

This module held the `f32` indexed programs with scalar parameters, their semantics and check. They
moved to the evidentc library, module `Evidentc.Ir.Params`; this module imports it and declares
the theorems and definitions that this module held under their names before the move, each
theorem with the moved theorem's statement, proven by it. It stays under its
old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

/-- `Evidentc.Ir.ParamProgram`, under its name before the move. -/
abbrev ParamProgram := Evidentc.Ir.ParamProgram

/-- `Evidentc.Ir.ParamProgram.checked`, under its name before the move. -/
abbrev ParamProgram.checked := @Evidentc.Ir.ParamProgram.checked

/-- `Evidentc.Ir.ParamProgram.runWith`, under its name before the move. -/
abbrev ParamProgram.runWith := @Evidentc.Ir.ParamProgram.runWith

theorem ParamProgram.runWith_nil : type_of% @Evidentc.Ir.ParamProgram.runWith_nil :=
  @Evidentc.Ir.ParamProgram.runWith_nil

theorem ParamProgram.checked_nil : type_of% @Evidentc.Ir.ParamProgram.checked_nil :=
  @Evidentc.Ir.ParamProgram.checked_nil

theorem ParamProgram.runWith_eq_run : type_of% @Evidentc.Ir.ParamProgram.runWith_eq_run :=
  @Evidentc.Ir.ParamProgram.runWith_eq_run

end ScalarParams

import Evidentc.Ir.Params.U32Lower

/-!
# `ScalarParams.U32Lower`, moved to `Evidentc.Ir.Params.U32Lower`

This module held the lowerings of `u32` indexed programs with `u32` parameters and their theorems.
They moved to the evidentc library, module `Evidentc.Ir.Params.U32Lower`; this module imports it and declares
the theorems and definitions that this module held under their names before the move, each
theorem with the moved theorem's statement, proven by it. It stays under its
old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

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

end ScalarParams

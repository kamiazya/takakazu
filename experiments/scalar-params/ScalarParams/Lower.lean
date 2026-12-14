import Evidentc.Ir.Params.Lower

/-!
# `ScalarParams.Lower`, moved to `Evidentc.Ir.Params.Lower`

This module held the lowerings of `f32` indexed programs with scalar parameters and their theorems.
They moved to the evidentc library, module `Evidentc.Ir.Params.Lower`; this module imports it and declares
the theorems and definitions that this module held under their names before the move, each
theorem with the moved theorem's statement, proven by it. It stays under its
old name because the claims of this experiment name the theorems in it.
-/

namespace ScalarParams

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

end ScalarParams

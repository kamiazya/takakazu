import ExpF32.Kernel
-- The error bounds, so that `lake build` checks them (Binary32Real.exp_f32_error,
-- ExpF32.LogBound.log_f32_error and ExpF32.SinCosBound.sin_f32_error, cos_f32_error, with
-- mathlib; the programs of the last three are F32Transcendentals.Log.program and
-- F32Transcendentals.SinCos.sinProgram, cosProgram, in experiments/f32-transcendentals).
import Binary32Real.Exp
import ExpF32.LogBound
import ExpF32.SinCosBound

import ExpF32.Kernel
-- The error bounds, so that `lake build` checks them (Binary32Real.exp_f32_error,
-- ExpF32.LogBound.log_f32_error and ExpF32.SinCosBound.sin_f32_error, cos_f32_error, with
-- mathlib; the programs of the last three are F32Transcendentals.Log.program and
-- F32Transcendentals.SinCos.sinProgram, cosProgram, in experiments/f32-transcendentals).
import Binary32Real.Exp
import ExpF32.LogBound
import ExpF32.SinCosBound
-- The error bound of the shading kernel sin(ln x), composed from those of log and sin
-- (ExpF32.RingsBound.rings_f32_error; the program is F32Transcendentals.Rings.program).
import ExpF32.RingsBound
-- The error bounds of atan2_f32 and of the hue kernel cos/sin(atan2(b, a))
-- (ExpF32.Atan2Bound.atan2_f32_error, ExpF32.HueBound.hue_cos_error, hue_sin_error; the programs
-- are F32Transcendentals.Atan2.program and F32Transcendentals.Hue.cosProgram, sinProgram).
import ExpF32.HueBound

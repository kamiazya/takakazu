import ExpF32
import Binary32Real.Exp
import ExpF32.LogBound
import ExpF32.SinCosBound
import ExpF32.RingsBound
import ExpF32.Atan2Bound
import ExpF32.HueBound
#print axioms Evidentc.Ir.Exp.program_checked
#print axioms Evidentc.Ir.Exp.program_evalWith
#print axioms Evidentc.Ir.Exp.program_eval
#print axioms ExpF32.expRust_evalF32
#print axioms ExpF32.expWgsl_evalF32
#print axioms ExpF32.expWgsl_noConstArith
#print axioms Evidentc.Ir.F32Program.toRust?_eval
#print axioms Evidentc.Ir.F32Program.toWgsl?_eval
#print axioms Evidentc.Ir.FWord.toRust_evalWord
#print axioms Evidentc.Ir.FWord.toWgsl_evalWord
#print axioms Binary32Real.reduce
#print axioms Binary32Real.reduced
#print axioms Binary32Real.poly
#print axioms Binary32Real.approx
#print axioms Binary32Real.exp_f32_error
#print axioms ExpF32.LogBound.reduce
#print axioms ExpF32.LogBound.lm_err
#print axioms ExpF32.LogBound.log_f32_error
#print axioms ExpF32.SinCosBound.add_exact_grid
#print axioms ExpF32.SinCosBound.add_rel
#print axioms ExpF32.SinCosBound.taylor
#print axioms ExpF32.SinCosBound.reduce
#print axioms ExpF32.SinCosBound.reduced
#print axioms ExpF32.SinCosBound.sincos_step
#print axioms ExpF32.SinCosBound.sinPoly
#print axioms ExpF32.SinCosBound.cosPoly
#print axioms ExpF32.SinCosBound.transfer
#print axioms ExpF32.SinCosBound.sin_f32_error
#print axioms ExpF32.SinCosBound.cos_f32_error
#print axioms ExpF32.RingsBound.abs_log_le
#print axioms ExpF32.RingsBound.rings_f32_error
#print axioms ExpF32.RingsBound.rings_f32_error_20u
#print axioms ExpF32.Atan2Bound.atan2_value
#print axioms ExpF32.Atan2Bound.atan2_f32_error
#print axioms ExpF32.HueBound.hue_cos_error
#print axioms ExpF32.HueBound.hue_sin_error

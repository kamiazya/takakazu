import AssumedOps

/-! The axioms of the theorems that the claims name (check.sh: scripts/check-axioms.py accepts
`propext`, `Classical.choice` and `Quot.sound` only). -/

-- H1: conservative extension.
#print axioms Evidentc.Assumed.AProgram.checked_ofCore
#print axioms Evidentc.Assumed.permits_ofCore
#print axioms Evidentc.Assumed.AProgram.print_toRust_ofCore
#print axioms Evidentc.Assumed.AProgram.print_toWgsl_ofCore
-- H2: the lowerings relative to the contract.
#print axioms Evidentc.Assumed.AProgram.toRust_results_iff
#print axioms Evidentc.Assumed.AProgram.toRust_sound
#print axioms Evidentc.Assumed.AProgram.toWgsl_results_iff
#print axioms Evidentc.Assumed.AProgram.toWgsl_sound
#print axioms Evidentc.Assumed.AProgram.toWgsl_noConstArith
#print axioms Evidentc.Assumed.permits_mono
-- The same theorems under their names before the move (AssumedOps.Names), which the claims name.
#print axioms AssumedOps.AProgram.checked_ofCore
#print axioms AssumedOps.permits_ofCore
#print axioms AssumedOps.AProgram.print_toRust_ofCore
#print axioms AssumedOps.AProgram.print_toWgsl_ofCore
#print axioms AssumedOps.AProgram.toRust_results_iff
#print axioms AssumedOps.AProgram.toRust_sound
#print axioms AssumedOps.AProgram.toWgsl_results_iff
#print axioms AssumedOps.AProgram.toWgsl_sound
#print axioms AssumedOps.AProgram.toWgsl_noConstArith
#print axioms AssumedOps.permits_mono
-- The channel.
#print axioms AssumedOps.Channel.program_checked
#print axioms AssumedOps.Channel.expNative_checked
#print axioms AssumedOps.Channel.program_permits
#print axioms AssumedOps.Channel.polyProgram_checked
-- Control 4: the refusal.
#print axioms AssumedOps.Claims.channelRust_assumed
#print axioms AssumedOps.Claims.refuses_assumed_for_proven
-- Calls of two arguments (AssumedOps.Binary): conservative extension, H2, the example and the
-- negative control.
#print axioms AssumedOps.Binary.checked_eq_of_unary
#print axioms AssumedOps.Binary.print_toRust_of_unary
#print axioms AssumedOps.Binary.print_toWgsl_of_unary
#print axioms AssumedOps.Binary.toRust_results_iff
#print axioms AssumedOps.Binary.toRust_sound
#print axioms AssumedOps.Binary.toWgsl_results_iff
#print axioms AssumedOps.Binary.toWgsl_sound
#print axioms AssumedOps.Binary.toWgsl_noConstArith
#print axioms AssumedOps.Binary.powNative_checked
#print axioms AssumedOps.Binary.refuses_wrong_arity
-- The listing of the assumed calls and the example with sin and pow (AssumedOps.Calls).
#print axioms AssumedOps.Calls.mem_assumedCalls
#print axioms AssumedOps.Calls.assumedCalls_eq_nil_iff
#print axioms AssumedOps.Calls.assumedCalls_ofCore
#print axioms AssumedOps.Calls.sinPow_checked

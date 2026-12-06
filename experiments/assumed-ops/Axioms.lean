import AssumedOps

/-! The axioms of the theorems that the claims name (check.sh: scripts/check-axioms.py accepts
`propext`, `Classical.choice` and `Quot.sound` only). -/

-- H1: conservative extension.
#print axioms AssumedOps.AProgram.checked_ofCore
#print axioms AssumedOps.permits_ofCore
#print axioms AssumedOps.AProgram.print_toRust_ofCore
#print axioms AssumedOps.AProgram.print_toWgsl_ofCore
-- H2: the lowerings relative to the contract.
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
-- H3: the contract instances.
#print axioms AssumedOps.Bound.rustExp_sub_wgslExp
#print axioms AssumedOps.Bound.poly_meets_wgslExp
#print axioms AssumedOps.Bound.three_not_wgslExp
#print axioms AssumedOps.Bound.three_not_rustExp
-- H4: the channel under each contract.
#print axioms AssumedOps.Bound.channel_error
#print axioms AssumedOps.Bound.channel_error_rust
#print axioms AssumedOps.Bound.channel_error_wgsl
-- The polynomial's bound (binary32-real).
#print axioms Binary32Real.exp_f32_error
-- Control 4: the refusal.
#print axioms AssumedOps.Claims.channelRust_assumed
#print axioms AssumedOps.Claims.refuses_assumed_for_proven

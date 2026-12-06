import LifecycleCompose.FTCompose

/-!
# The re-proven theorems have the statements of the originals (H7)

For each theorem of `FailureTransitions/Compose.lean`, the type of the re-proven theorem is
checked against the original in both directions.
-/

namespace LifecycleCompose.FTCheck

open LifecycleCompose.FT

example : type_of% @re_sl_final_append := @FailureTransitions.sl_final_append
example : type_of% @FailureTransitions.sl_final_append := @re_sl_final_append
example : type_of% @re_dr_final_append := @FailureTransitions.dr_final_append
example : type_of% @FailureTransitions.dr_final_append := @re_dr_final_append
example : type_of% @re_apply_error := @FailureTransitions.apply_error
example : type_of% @FailureTransitions.apply_error := @re_apply_error
example : type_of% @re_apply_of_error := @FailureTransitions.apply_of_error
example : type_of% @FailureTransitions.apply_of_error := @re_apply_of_error
example : type_of% @re_apply_of_ok := @FailureTransitions.apply_of_ok
example : type_of% @FailureTransitions.apply_of_ok := @re_apply_of_ok
example : type_of% @re_apply_heat := @FailureTransitions.apply_heat
example : type_of% @FailureTransitions.apply_heat := @re_apply_heat
example : type_of% @re_apply_pat := @FailureTransitions.apply_pat
example : type_of% @FailureTransitions.apply_pat := @re_apply_pat
example : type_of% @re_final_cons := @FailureTransitions.final_cons
example : type_of% @FailureTransitions.final_cons := @re_final_cons
example : type_of% @re_final_heat := @FailureTransitions.final_heat
example : type_of% @FailureTransitions.final_heat := @re_final_heat
example : type_of% @re_final_pat := @FailureTransitions.final_pat
example : type_of% @FailureTransitions.final_pat := @re_final_pat
example : type_of% @re_heat_reachable := @FailureTransitions.heat_reachable
example : type_of% @FailureTransitions.heat_reachable := @re_heat_reachable
example : type_of% @re_pat_reachable := @FailureTransitions.pat_reachable
example : type_of% @FailureTransitions.pat_reachable := @re_pat_reachable
example : type_of% @re_heat_inv := @FailureTransitions.heat_inv
example : type_of% @FailureTransitions.heat_inv := @re_heat_inv
example : type_of% @re_pat_inv := @FailureTransitions.pat_inv
example : type_of% @FailureTransitions.pat_inv := @re_pat_inv
example : type_of% @re_fwdHeat_ok := @FailureTransitions.fwdHeat_ok
example : type_of% @FailureTransitions.fwdHeat_ok := @re_fwdHeat_ok
example : type_of% @re_fwdPat_ok := @FailureTransitions.fwdPat_ok
example : type_of% @FailureTransitions.fwdPat_ok := @re_fwdPat_ok
example : type_of% @re_heatLive_ok := @FailureTransitions.heatLive_ok
example : type_of% @FailureTransitions.heatLive_ok := @re_heatLive_ok
example : type_of% @re_heatAny_ok := @FailureTransitions.heatAny_ok
example : type_of% @FailureTransitions.heatAny_ok := @re_heatAny_ok
example : type_of% @re_patLive_ok := @FailureTransitions.patLive_ok
example : type_of% @FailureTransitions.patLive_ok := @re_patLive_ok
example : type_of% @re_patAny_ok := @FailureTransitions.patAny_ok
example : type_of% @FailureTransitions.patAny_ok := @re_patAny_ok
example : type_of% @re_endLost_ok := @FailureTransitions.endLost_ok
example : type_of% @FailureTransitions.endLost_ok := @re_endLost_ok
example : type_of% @re_phaseObs_heat := @FailureTransitions.phaseObs_heat
example : type_of% @FailureTransitions.phaseObs_heat := @re_phaseObs_heat
example : type_of% @re_phaseObs_pattern := @FailureTransitions.phaseObs_pattern
example : type_of% @FailureTransitions.phaseObs_pattern := @re_phaseObs_pattern
example : type_of% @re_state_of_queryState := @FailureTransitions.state_of_queryState
example : type_of% @FailureTransitions.state_of_queryState := @re_state_of_queryState
example : type_of% @re_results_getElem? := @FailureTransitions.results_getElem?
example : type_of% @FailureTransitions.results_getElem? := @re_results_getElem?
example : type_of% @re_observed_state_sound := @FailureTransitions.observed_state_sound
example : type_of% @FailureTransitions.observed_state_sound := @re_observed_state_sound
example : type_of% @re_value_of_queryValue := @FailureTransitions.value_of_queryValue
example : type_of% @FailureTransitions.value_of_queryValue := @re_value_of_queryValue
example : type_of% @re_observed_value_sound := @FailureTransitions.observed_value_sound
example : type_of% @FailureTransitions.observed_value_sound := @re_observed_value_sound

end LifecycleCompose.FTCheck

-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Deprecated names of claims, statuses and requirement checks

The definitions and theorems of this module moved to `Evident.Verification.Assurance` (entry
module `Evident.Assurance`). This module keeps each public name as a deprecated alias of its new
name, so that code written against the old names still builds, with a deprecation warning.
Use the new names. The aliases are removed once no downstream consumer uses them.

A constructor or a field is reached through the aliased type with dot notation (`.nonzero`); a
fully qualified constructor name under the old namespace is not kept.
-/

@[deprecated Evident.Verification.Assurance.Claim.carried (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.carried := @Evident.Verification.Assurance.Claim.carried

@[deprecated Evident.Verification.Assurance.Claim.support (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.support := @Evident.Verification.Assurance.Claim.support

@[deprecated Evident.Verification.Assurance.Conclusion.addSupports (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.addSupports := @Evident.Verification.Assurance.Conclusion.addSupports

@[deprecated Evident.Verification.Assurance.Conclusion.derive (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.derive := @Evident.Verification.Assurance.Conclusion.derive

@[deprecated Evident.Verification.Assurance.Conclusion.deriveFrom (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.deriveFrom := @Evident.Verification.Assurance.Conclusion.deriveFrom

@[deprecated Evident.Verification.Assurance.Conclusion.ofClaim (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.ofClaim := @Evident.Verification.Assurance.Conclusion.ofClaim

@[deprecated Evident.Verification.Assurance.Profile (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Profile := @Evident.Verification.Assurance.Profile

@[deprecated Evident.Verification.Assurance.Requirement.Satisfied (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.Satisfied := @Evident.Verification.Assurance.Requirement.Satisfied

@[deprecated Evident.Verification.Assurance.Requirement.holds (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.holds := @Evident.Verification.Assurance.Requirement.holds

@[deprecated Evident.Verification.Assurance.Status.ble (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Status.ble := @Evident.Verification.Assurance.Status.ble

@[deprecated Evident.Verification.Assurance.Status.meet (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Status.meet := @Evident.Verification.Assurance.Status.meet

@[deprecated Evident.Verification.Assurance.Support.Le (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.Le := @Evident.Verification.Assurance.Support.Le

@[deprecated Evident.Verification.Assurance.Support.combine (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.combine := @Evident.Verification.Assurance.Support.combine

@[deprecated Evident.Verification.Assurance.SupportProfile (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportProfile := @Evident.Verification.Assurance.SupportProfile

@[deprecated Evident.Verification.Assurance.SupportRequirement.Meets (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.Meets := @Evident.Verification.Assurance.SupportRequirement.Meets

@[deprecated Evident.Verification.Assurance.SupportRequirement.Satisfied (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.Satisfied := @Evident.Verification.Assurance.SupportRequirement.Satisfied

@[deprecated Evident.Verification.Assurance.SupportRequirement.holds (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.holds := @Evident.Verification.Assurance.SupportRequirement.holds

@[deprecated Evident.Verification.Assurance.SupportRequirement.meets (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.meets := @Evident.Verification.Assurance.SupportRequirement.meets

@[deprecated Evident.Verification.Assurance.check (since := "2026-12-14")]
abbrev EvidentStd.Assurance.check := @Evident.Verification.Assurance.check

@[deprecated Evident.Verification.Assurance.checkSupports (since := "2026-12-14")]
abbrev EvidentStd.Assurance.checkSupports := @Evident.Verification.Assurance.checkSupports

@[deprecated Evident.Verification.Assurance.choices (since := "2026-12-14")]
abbrev EvidentStd.Assurance.choices := @Evident.Verification.Assurance.choices

@[deprecated Evident.Verification.Assurance.combineAssumptions (since := "2026-12-14")]
abbrev EvidentStd.Assurance.combineAssumptions := @Evident.Verification.Assurance.combineAssumptions

@[deprecated Evident.Verification.Assurance.combineStatus (since := "2026-12-14")]
abbrev EvidentStd.Assurance.combineStatus := @Evident.Verification.Assurance.combineStatus

@[deprecated Evident.Verification.Assurance.derive (since := "2026-12-14")]
abbrev EvidentStd.Assurance.derive := @Evident.Verification.Assurance.derive

@[deprecated Evident.Verification.Assurance.deriveFrom (since := "2026-12-14")]
abbrev EvidentStd.Assurance.deriveFrom := @Evident.Verification.Assurance.deriveFrom

@[deprecated Evident.Verification.Assurance.deriveSupports (since := "2026-12-14")]
abbrev EvidentStd.Assurance.deriveSupports := @Evident.Verification.Assurance.deriveSupports

@[deprecated Evident.Verification.Assurance.failing (since := "2026-12-14")]
abbrev EvidentStd.Assurance.failing := @Evident.Verification.Assurance.failing

@[deprecated Evident.Verification.Assurance.meetAll (since := "2026-12-14")]
abbrev EvidentStd.Assurance.meetAll := @Evident.Verification.Assurance.meetAll

@[deprecated Evident.Verification.Assurance.Extended.addSupports (since := "2026-12-14")]
theorem EvidentStd.Assurance.Extended.addSupports : type_of% @Evident.Verification.Assurance.Extended.addSupports := @Evident.Verification.Assurance.Extended.addSupports

@[deprecated Evident.Verification.Assurance.Extended.length_eq (since := "2026-12-14")]
theorem EvidentStd.Assurance.Extended.length_eq : type_of% @Evident.Verification.Assurance.Extended.length_eq := @Evident.Verification.Assurance.Extended.length_eq

@[deprecated Evident.Verification.Assurance.Extended.refl (since := "2026-12-14")]
theorem EvidentStd.Assurance.Extended.refl : type_of% @Evident.Verification.Assurance.Extended.refl := @Evident.Verification.Assurance.Extended.refl

@[deprecated Evident.Verification.Assurance.Requirement.Satisfied.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.Requirement.Satisfied.mono : type_of% @Evident.Verification.Assurance.Requirement.Satisfied.mono := @Evident.Verification.Assurance.Requirement.Satisfied.mono

@[deprecated Evident.Verification.Assurance.Requirement.holds_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.Requirement.holds_iff : type_of% @Evident.Verification.Assurance.Requirement.holds_iff := @Evident.Verification.Assurance.Requirement.holds_iff

@[deprecated Evident.Verification.Assurance.Status.le_antisymm (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_antisymm : type_of% @Evident.Verification.Assurance.Status.le_antisymm := @Evident.Verification.Assurance.Status.le_antisymm

@[deprecated Evident.Verification.Assurance.Status.le_meet (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_meet : type_of% @Evident.Verification.Assurance.Status.le_meet := @Evident.Verification.Assurance.Status.le_meet

@[deprecated Evident.Verification.Assurance.Status.le_proven (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_proven : type_of% @Evident.Verification.Assurance.Status.le_proven := @Evident.Verification.Assurance.Status.le_proven

@[deprecated Evident.Verification.Assurance.Status.le_refl (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_refl : type_of% @Evident.Verification.Assurance.Status.le_refl := @Evident.Verification.Assurance.Status.le_refl

@[deprecated Evident.Verification.Assurance.Status.le_trans (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_trans : type_of% @Evident.Verification.Assurance.Status.le_trans := @Evident.Verification.Assurance.Status.le_trans

@[deprecated Evident.Verification.Assurance.Status.meet_le_left (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.meet_le_left : type_of% @Evident.Verification.Assurance.Status.meet_le_left := @Evident.Verification.Assurance.Status.meet_le_left

@[deprecated Evident.Verification.Assurance.Status.meet_le_right (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.meet_le_right : type_of% @Evident.Verification.Assurance.Status.meet_le_right := @Evident.Verification.Assurance.Status.meet_le_right

@[deprecated Evident.Verification.Assurance.Status.not_total (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.not_total : type_of% @Evident.Verification.Assurance.Status.not_total := @Evident.Verification.Assurance.Status.not_total

@[deprecated Evident.Verification.Assurance.Status.refuted_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.refuted_le : type_of% @Evident.Verification.Assurance.Status.refuted_le := @Evident.Verification.Assurance.Status.refuted_le

@[deprecated Evident.Verification.Assurance.Status.tested_assumed_incomparable (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.tested_assumed_incomparable : type_of% @Evident.Verification.Assurance.Status.tested_assumed_incomparable := @Evident.Verification.Assurance.Status.tested_assumed_incomparable

@[deprecated Evident.Verification.Assurance.SupportRequirement.Meets.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.Meets.mono : type_of% @Evident.Verification.Assurance.SupportRequirement.Meets.mono := @Evident.Verification.Assurance.SupportRequirement.Meets.mono

@[deprecated Evident.Verification.Assurance.SupportRequirement.Satisfied.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.Satisfied.mono : type_of% @Evident.Verification.Assurance.SupportRequirement.Satisfied.mono := @Evident.Verification.Assurance.SupportRequirement.Satisfied.mono

@[deprecated Evident.Verification.Assurance.SupportRequirement.holds_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.holds_iff : type_of% @Evident.Verification.Assurance.SupportRequirement.holds_iff := @Evident.Verification.Assurance.SupportRequirement.holds_iff

@[deprecated Evident.Verification.Assurance.SupportRequirement.meets_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.meets_iff : type_of% @Evident.Verification.Assurance.SupportRequirement.meets_iff := @Evident.Verification.Assurance.SupportRequirement.meets_iff

@[deprecated Evident.Verification.Assurance.checkSupports_addSupports_refuted (since := "2026-12-14")]
theorem EvidentStd.Assurance.checkSupports_addSupports_refuted : type_of% @Evident.Verification.Assurance.checkSupports_addSupports_refuted := @Evident.Verification.Assurance.checkSupports_addSupports_refuted

@[deprecated Evident.Verification.Assurance.checkSupports_eq_nil_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.checkSupports_eq_nil_iff : type_of% @Evident.Verification.Assurance.checkSupports_eq_nil_iff := @Evident.Verification.Assurance.checkSupports_eq_nil_iff

@[deprecated Evident.Verification.Assurance.checkSupports_mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.checkSupports_mono : type_of% @Evident.Verification.Assurance.checkSupports_mono := @Evident.Verification.Assurance.checkSupports_mono

@[deprecated Evident.Verification.Assurance.check_eq (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_eq : type_of% @Evident.Verification.Assurance.check_eq := @Evident.Verification.Assurance.check_eq

@[deprecated Evident.Verification.Assurance.check_met_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_met_iff : type_of% @Evident.Verification.Assurance.check_met_iff := @Evident.Verification.Assurance.check_met_iff

@[deprecated Evident.Verification.Assurance.check_mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_mono : type_of% @Evident.Verification.Assurance.check_mono := @Evident.Verification.Assurance.check_mono

@[deprecated Evident.Verification.Assurance.check_unmet_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_unmet_iff : type_of% @Evident.Verification.Assurance.check_unmet_iff := @Evident.Verification.Assurance.check_unmet_iff

@[deprecated Evident.Verification.Assurance.check_unmet_mem (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_unmet_mem : type_of% @Evident.Verification.Assurance.check_unmet_mem := @Evident.Verification.Assurance.check_unmet_mem

@[deprecated Evident.Verification.Assurance.check_unmet_of_not_satisfied (since := "2026-12-14")]
theorem EvidentStd.Assurance.check_unmet_of_not_satisfied : type_of% @Evident.Verification.Assurance.check_unmet_of_not_satisfied := @Evident.Verification.Assurance.check_unmet_of_not_satisfied

@[deprecated Evident.Verification.Assurance.choices_mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.choices_mono : type_of% @Evident.Verification.Assurance.choices_mono := @Evident.Verification.Assurance.choices_mono

@[deprecated Evident.Verification.Assurance.choices_singletons (since := "2026-12-14")]
theorem EvidentStd.Assurance.choices_singletons : type_of% @Evident.Verification.Assurance.choices_singletons := @Evident.Verification.Assurance.choices_singletons

@[deprecated Evident.Verification.Assurance.combineAssumptions_assumed (since := "2026-12-14")]
theorem EvidentStd.Assurance.combineAssumptions_assumed : type_of% @Evident.Verification.Assurance.combineAssumptions_assumed := @Evident.Verification.Assurance.combineAssumptions_assumed

@[deprecated Evident.Verification.Assurance.combineAssumptions_superset (since := "2026-12-14")]
theorem EvidentStd.Assurance.combineAssumptions_superset : type_of% @Evident.Verification.Assurance.combineAssumptions_superset := @Evident.Verification.Assurance.combineAssumptions_superset

@[deprecated Evident.Verification.Assurance.combineStatus_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.combineStatus_le : type_of% @Evident.Verification.Assurance.combineStatus_le := @Evident.Verification.Assurance.combineStatus_le

@[deprecated Evident.Verification.Assurance.combineStatus_refuted (since := "2026-12-14")]
theorem EvidentStd.Assurance.combineStatus_refuted : type_of% @Evident.Verification.Assurance.combineStatus_refuted := @Evident.Verification.Assurance.combineStatus_refuted

@[deprecated Evident.Verification.Assurance.combine_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.combine_le : type_of% @Evident.Verification.Assurance.combine_le := @Evident.Verification.Assurance.combine_le

@[deprecated Evident.Verification.Assurance.combine_mem_deriveSupports (since := "2026-12-14")]
theorem EvidentStd.Assurance.combine_mem_deriveSupports : type_of% @Evident.Verification.Assurance.combine_mem_deriveSupports := @Evident.Verification.Assurance.combine_mem_deriveSupports

@[deprecated Evident.Verification.Assurance.combine_status_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.combine_status_le : type_of% @Evident.Verification.Assurance.combine_status_le := @Evident.Verification.Assurance.combine_status_le

@[deprecated Evident.Verification.Assurance.deriveSupports_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.deriveSupports_le : type_of% @Evident.Verification.Assurance.deriveSupports_le := @Evident.Verification.Assurance.deriveSupports_le

@[deprecated Evident.Verification.Assurance.deriveSupports_mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.deriveSupports_mono : type_of% @Evident.Verification.Assurance.deriveSupports_mono := @Evident.Verification.Assurance.deriveSupports_mono

@[deprecated Evident.Verification.Assurance.deriveSupports_no_silent_weakening (since := "2026-12-14")]
theorem EvidentStd.Assurance.deriveSupports_no_silent_weakening : type_of% @Evident.Verification.Assurance.deriveSupports_no_silent_weakening := @Evident.Verification.Assurance.deriveSupports_no_silent_weakening

@[deprecated Evident.Verification.Assurance.deriveSupports_ofClaim (since := "2026-12-14")]
theorem EvidentStd.Assurance.deriveSupports_ofClaim : type_of% @Evident.Verification.Assurance.deriveSupports_ofClaim := @Evident.Verification.Assurance.deriveSupports_ofClaim

@[deprecated Evident.Verification.Assurance.deriveSupports_refuted (since := "2026-12-14")]
theorem EvidentStd.Assurance.deriveSupports_refuted : type_of% @Evident.Verification.Assurance.deriveSupports_refuted := @Evident.Verification.Assurance.deriveSupports_refuted

@[deprecated Evident.Verification.Assurance.le_combineStatus (since := "2026-12-14")]
theorem EvidentStd.Assurance.le_combineStatus : type_of% @Evident.Verification.Assurance.le_combineStatus := @Evident.Verification.Assurance.le_combineStatus

@[deprecated Evident.Verification.Assurance.le_meetAll (since := "2026-12-14")]
theorem EvidentStd.Assurance.le_meetAll : type_of% @Evident.Verification.Assurance.le_meetAll := @Evident.Verification.Assurance.le_meetAll

@[deprecated Evident.Verification.Assurance.meetAll_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.meetAll_le : type_of% @Evident.Verification.Assurance.meetAll_le := @Evident.Verification.Assurance.meetAll_le

@[deprecated Evident.Verification.Assurance.mem_addSupports (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_addSupports : type_of% @Evident.Verification.Assurance.mem_addSupports := @Evident.Verification.Assurance.mem_addSupports

@[deprecated Evident.Verification.Assurance.mem_checkSupports (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_checkSupports : type_of% @Evident.Verification.Assurance.mem_checkSupports := @Evident.Verification.Assurance.mem_checkSupports

@[deprecated Evident.Verification.Assurance.mem_choices_of_mem (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_choices_of_mem : type_of% @Evident.Verification.Assurance.mem_choices_of_mem := @Evident.Verification.Assurance.mem_choices_of_mem

@[deprecated Evident.Verification.Assurance.mem_combineAssumptions (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_combineAssumptions : type_of% @Evident.Verification.Assurance.mem_combineAssumptions := @Evident.Verification.Assurance.mem_combineAssumptions

@[deprecated Evident.Verification.Assurance.mem_deriveSupports (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_deriveSupports : type_of% @Evident.Verification.Assurance.mem_deriveSupports := @Evident.Verification.Assurance.mem_deriveSupports

@[deprecated Evident.Verification.Assurance.mem_failing (since := "2026-12-14")]
theorem EvidentStd.Assurance.mem_failing : type_of% @Evident.Verification.Assurance.mem_failing := @Evident.Verification.Assurance.mem_failing

@[deprecated Evident.Verification.Assurance.no_silent_weakening (since := "2026-12-14")]
theorem EvidentStd.Assurance.no_silent_weakening : type_of% @Evident.Verification.Assurance.no_silent_weakening := @Evident.Verification.Assurance.no_silent_weakening

@[deprecated Evident.Verification.Assurance.not_satisfied_of_refuted (since := "2026-12-14")]
theorem EvidentStd.Assurance.not_satisfied_of_refuted : type_of% @Evident.Verification.Assurance.not_satisfied_of_refuted := @Evident.Verification.Assurance.not_satisfied_of_refuted

@[deprecated Evident.Verification.Assurance.Claim (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim := @Evident.Verification.Assurance.Claim

@[deprecated Evident.Verification.Assurance.Conclusion (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion := @Evident.Verification.Assurance.Conclusion

@[deprecated Evident.Verification.Assurance.Extended (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Extended := @Evident.Verification.Assurance.Extended

@[deprecated Evident.Verification.Assurance.Requirement (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement := @Evident.Verification.Assurance.Requirement

@[deprecated Evident.Verification.Assurance.Status (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Status := @Evident.Verification.Assurance.Status

@[deprecated Evident.Verification.Assurance.Strengthened (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Strengthened := @Evident.Verification.Assurance.Strengthened

@[deprecated Evident.Verification.Assurance.Support (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support := @Evident.Verification.Assurance.Support

@[deprecated Evident.Verification.Assurance.SupportRequirement (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement := @Evident.Verification.Assurance.SupportRequirement

@[deprecated Evident.Verification.Assurance.Verdict (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Verdict := @Evident.Verification.Assurance.Verdict

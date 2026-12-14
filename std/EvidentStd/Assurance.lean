-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Deprecated names of claims, statuses and requirement checks

The definitions and theorems of this module moved to `Evident.Verification.Assurance` (entry
module `Evident.Assurance`). This module keeps each public name as a deprecated alias of its new
name, so that code written against the old names still builds, with a deprecation warning.
Use the new names. The aliases are removed once no downstream consumer uses them.

Constructors and fields have aliases too, so `Status.proven` and `Claim.status` under the old
namespace still resolve; a constructor alias also works as a pattern.
-/

@[deprecated Evident.Verification.Assurance.Profile (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Profile := @Evident.Verification.Assurance.Profile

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

@[deprecated Evident.Verification.Assurance.Claim.carried (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.carried (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.carried self

@[deprecated Evident.Verification.Assurance.Claim.support (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.support (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.support self

@[deprecated Evident.Verification.Assurance.Conclusion.addSupports (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.addSupports (self : EvidentStd.Assurance.Conclusion) :=
  @Evident.Verification.Assurance.Conclusion.addSupports self

@[deprecated Evident.Verification.Assurance.Conclusion.derive (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.derive := @Evident.Verification.Assurance.Conclusion.derive

@[deprecated Evident.Verification.Assurance.Conclusion.deriveFrom (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.deriveFrom := @Evident.Verification.Assurance.Conclusion.deriveFrom

@[deprecated Evident.Verification.Assurance.Conclusion.ofClaim (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.ofClaim := @Evident.Verification.Assurance.Conclusion.ofClaim

@[deprecated Evident.Verification.Assurance.Requirement.Satisfied (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.Satisfied (a0 : _) (self : EvidentStd.Assurance.Requirement) :=
  @Evident.Verification.Assurance.Requirement.Satisfied a0 self

@[deprecated Evident.Verification.Assurance.Requirement.holds (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.holds (a0 : _) (self : EvidentStd.Assurance.Requirement) :=
  @Evident.Verification.Assurance.Requirement.holds a0 self

@[deprecated Evident.Verification.Assurance.Status.ble (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Status.ble (self : EvidentStd.Assurance.Status) :=
  @Evident.Verification.Assurance.Status.ble self

@[deprecated Evident.Verification.Assurance.Status.meet (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Status.meet (self : EvidentStd.Assurance.Status) :=
  @Evident.Verification.Assurance.Status.meet self

@[deprecated Evident.Verification.Assurance.Support.Le (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.Le (self : EvidentStd.Assurance.Support) :=
  @Evident.Verification.Assurance.Support.Le self

@[deprecated Evident.Verification.Assurance.Support.combine (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.combine := @Evident.Verification.Assurance.Support.combine

@[deprecated Evident.Verification.Assurance.SupportProfile (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportProfile := @Evident.Verification.Assurance.SupportProfile

@[deprecated Evident.Verification.Assurance.SupportRequirement.Meets (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.Meets (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.Meets self

@[deprecated Evident.Verification.Assurance.SupportRequirement.Satisfied (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.Satisfied (a0 : _) (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.Satisfied a0 self

@[deprecated Evident.Verification.Assurance.SupportRequirement.holds (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.holds (a0 : _) (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.holds a0 self

@[deprecated Evident.Verification.Assurance.SupportRequirement.meets (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.meets (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.meets self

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
theorem EvidentStd.Assurance.Extended.length_eq {a0 : _} {a1 : _} (self : EvidentStd.Assurance.Extended _ _) :
    type_of% (@Evident.Verification.Assurance.Extended.length_eq a0 a1 self) :=
  @Evident.Verification.Assurance.Extended.length_eq a0 a1 self

@[deprecated Evident.Verification.Assurance.Extended.refl (since := "2026-12-14")]
theorem EvidentStd.Assurance.Extended.refl : type_of% @Evident.Verification.Assurance.Extended.refl := @Evident.Verification.Assurance.Extended.refl

@[deprecated Evident.Verification.Assurance.Requirement.Satisfied.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.Requirement.Satisfied.mono : type_of% @Evident.Verification.Assurance.Requirement.Satisfied.mono := @Evident.Verification.Assurance.Requirement.Satisfied.mono

@[deprecated Evident.Verification.Assurance.Requirement.holds_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.Requirement.holds_iff (a0 : _) (self : EvidentStd.Assurance.Requirement) :
    type_of% (@Evident.Verification.Assurance.Requirement.holds_iff a0 self) :=
  @Evident.Verification.Assurance.Requirement.holds_iff a0 self

@[deprecated Evident.Verification.Assurance.Status.le_antisymm (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_antisymm : type_of% @Evident.Verification.Assurance.Status.le_antisymm := @Evident.Verification.Assurance.Status.le_antisymm

@[deprecated Evident.Verification.Assurance.Status.le_meet (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_meet : type_of% @Evident.Verification.Assurance.Status.le_meet := @Evident.Verification.Assurance.Status.le_meet

@[deprecated Evident.Verification.Assurance.Status.le_proven (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_proven (self : EvidentStd.Assurance.Status) :
    type_of% (@Evident.Verification.Assurance.Status.le_proven self) :=
  @Evident.Verification.Assurance.Status.le_proven self

@[deprecated Evident.Verification.Assurance.Status.le_refl (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_refl (self : EvidentStd.Assurance.Status) :
    type_of% (@Evident.Verification.Assurance.Status.le_refl self) :=
  @Evident.Verification.Assurance.Status.le_refl self

@[deprecated Evident.Verification.Assurance.Status.le_trans (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.le_trans : type_of% @Evident.Verification.Assurance.Status.le_trans := @Evident.Verification.Assurance.Status.le_trans

@[deprecated Evident.Verification.Assurance.Status.meet_le_left (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.meet_le_left (self : EvidentStd.Assurance.Status) :
    type_of% (@Evident.Verification.Assurance.Status.meet_le_left self) :=
  @Evident.Verification.Assurance.Status.meet_le_left self

@[deprecated Evident.Verification.Assurance.Status.meet_le_right (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.meet_le_right (self : EvidentStd.Assurance.Status) :
    type_of% (@Evident.Verification.Assurance.Status.meet_le_right self) :=
  @Evident.Verification.Assurance.Status.meet_le_right self

@[deprecated Evident.Verification.Assurance.Status.not_total (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.not_total : type_of% @Evident.Verification.Assurance.Status.not_total := @Evident.Verification.Assurance.Status.not_total

@[deprecated Evident.Verification.Assurance.Status.refuted_le (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.refuted_le (self : EvidentStd.Assurance.Status) :
    type_of% (@Evident.Verification.Assurance.Status.refuted_le self) :=
  @Evident.Verification.Assurance.Status.refuted_le self

@[deprecated Evident.Verification.Assurance.Status.tested_assumed_incomparable (since := "2026-12-14")]
theorem EvidentStd.Assurance.Status.tested_assumed_incomparable : type_of% @Evident.Verification.Assurance.Status.tested_assumed_incomparable := @Evident.Verification.Assurance.Status.tested_assumed_incomparable

@[deprecated Evident.Verification.Assurance.SupportRequirement.Meets.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.Meets.mono : type_of% @Evident.Verification.Assurance.SupportRequirement.Meets.mono := @Evident.Verification.Assurance.SupportRequirement.Meets.mono

@[deprecated Evident.Verification.Assurance.SupportRequirement.Satisfied.mono (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.Satisfied.mono : type_of% @Evident.Verification.Assurance.SupportRequirement.Satisfied.mono := @Evident.Verification.Assurance.SupportRequirement.Satisfied.mono

@[deprecated Evident.Verification.Assurance.SupportRequirement.holds_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.holds_iff (a0 : _) (self : EvidentStd.Assurance.SupportRequirement) :
    type_of% (@Evident.Verification.Assurance.SupportRequirement.holds_iff a0 self) :=
  @Evident.Verification.Assurance.SupportRequirement.holds_iff a0 self

@[deprecated Evident.Verification.Assurance.SupportRequirement.meets_iff (since := "2026-12-14")]
theorem EvidentStd.Assurance.SupportRequirement.meets_iff (self : EvidentStd.Assurance.SupportRequirement) :
    type_of% (@Evident.Verification.Assurance.SupportRequirement.meets_iff self) :=
  @Evident.Verification.Assurance.SupportRequirement.meets_iff self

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

@[deprecated Evident.Verification.Assurance.Claim.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Claim.mk := @Evident.Verification.Assurance.Claim.mk

@[deprecated Evident.Verification.Assurance.Conclusion.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Conclusion.mk := @Evident.Verification.Assurance.Conclusion.mk

@[deprecated Evident.Verification.Assurance.Extended.cons (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Extended.cons := @Evident.Verification.Assurance.Extended.cons

@[deprecated Evident.Verification.Assurance.Extended.nil (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Extended.nil := @Evident.Verification.Assurance.Extended.nil

@[deprecated Evident.Verification.Assurance.Requirement.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Requirement.mk := @Evident.Verification.Assurance.Requirement.mk

@[deprecated Evident.Verification.Assurance.Status.assumed (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Status.assumed := @Evident.Verification.Assurance.Status.assumed

@[deprecated Evident.Verification.Assurance.Status.proven (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Status.proven := @Evident.Verification.Assurance.Status.proven

@[deprecated Evident.Verification.Assurance.Status.refuted (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Status.refuted := @Evident.Verification.Assurance.Status.refuted

@[deprecated Evident.Verification.Assurance.Status.tested (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Status.tested := @Evident.Verification.Assurance.Status.tested

@[deprecated Evident.Verification.Assurance.Status.unknown (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Status.unknown := @Evident.Verification.Assurance.Status.unknown

@[deprecated Evident.Verification.Assurance.Strengthened.cons (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Strengthened.cons := @Evident.Verification.Assurance.Strengthened.cons

@[deprecated Evident.Verification.Assurance.Strengthened.nil (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Strengthened.nil := @Evident.Verification.Assurance.Strengthened.nil

@[deprecated Evident.Verification.Assurance.Support.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Support.mk := @Evident.Verification.Assurance.Support.mk

@[deprecated Evident.Verification.Assurance.SupportRequirement.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.SupportRequirement.mk := @Evident.Verification.Assurance.SupportRequirement.mk

@[deprecated Evident.Verification.Assurance.Verdict.met (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Verdict.met := @Evident.Verification.Assurance.Verdict.met

@[deprecated Evident.Verification.Assurance.Verdict.unmet (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Assurance.Verdict.unmet := @Evident.Verification.Assurance.Verdict.unmet

@[deprecated Evident.Verification.Assurance.Claim.assumptions (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.assumptions (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.assumptions self

@[deprecated Evident.Verification.Assurance.Claim.evidence (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.evidence (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.evidence self

@[deprecated Evident.Verification.Assurance.Claim.id (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.id (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.id self

@[deprecated Evident.Verification.Assurance.Claim.premises (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.premises (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.premises self

@[deprecated Evident.Verification.Assurance.Claim.scope (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.scope (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.scope self

@[deprecated Evident.Verification.Assurance.Claim.status (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Claim.status (self : EvidentStd.Assurance.Claim) :=
  @Evident.Verification.Assurance.Claim.status self

@[deprecated Evident.Verification.Assurance.Conclusion.id (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.id (self : EvidentStd.Assurance.Conclusion) :=
  @Evident.Verification.Assurance.Conclusion.id self

@[deprecated Evident.Verification.Assurance.Conclusion.supports (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Conclusion.supports (self : EvidentStd.Assurance.Conclusion) :=
  @Evident.Verification.Assurance.Conclusion.supports self

@[deprecated Evident.Verification.Assurance.Requirement.claim (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.claim (self : EvidentStd.Assurance.Requirement) :=
  @Evident.Verification.Assurance.Requirement.claim self

@[deprecated Evident.Verification.Assurance.Requirement.required (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Requirement.required (self : EvidentStd.Assurance.Requirement) :=
  @Evident.Verification.Assurance.Requirement.required self

@[deprecated Evident.Verification.Assurance.Support.assumptions (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.assumptions (self : EvidentStd.Assurance.Support) :=
  @Evident.Verification.Assurance.Support.assumptions self

@[deprecated Evident.Verification.Assurance.Support.evidence (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.evidence (self : EvidentStd.Assurance.Support) :=
  @Evident.Verification.Assurance.Support.evidence self

@[deprecated Evident.Verification.Assurance.Support.scope (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.scope (self : EvidentStd.Assurance.Support) :=
  @Evident.Verification.Assurance.Support.scope self

@[deprecated Evident.Verification.Assurance.Support.status (since := "2026-12-14")]
abbrev EvidentStd.Assurance.Support.status (self : EvidentStd.Assurance.Support) :=
  @Evident.Verification.Assurance.Support.status self

@[deprecated Evident.Verification.Assurance.SupportRequirement.allowed (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.allowed (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.allowed self

@[deprecated Evident.Verification.Assurance.SupportRequirement.conclusion (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.conclusion (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.conclusion self

@[deprecated Evident.Verification.Assurance.SupportRequirement.required (since := "2026-12-14")]
abbrev EvidentStd.Assurance.SupportRequirement.required (self : EvidentStd.Assurance.SupportRequirement) :=
  @Evident.Verification.Assurance.SupportRequirement.required self

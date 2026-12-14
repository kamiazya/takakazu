-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Contract

/-!
# Deprecated names of the contract language

The definitions and theorems of this module moved to `Evident.Verification.Contract` (entry
module `Evident.Contract`). This module keeps each public name as a deprecated alias of its new
name, so that code written against the old names still builds, with a deprecation warning.
Use the new names. The aliases are removed once no downstream consumer uses them.

Constructors and fields have aliases too, so `StatePred.nonzero` and `Contract.requires` under the old
namespace still resolve; a constructor alias also works as a pattern.
-/

@[deprecated Evident.Verification.Contract (since := "2026-12-14")]
abbrev EvidentStd.Contract := @Evident.Verification.Contract

@[deprecated Evident.Verification.StatePred (since := "2026-12-14")]
abbrev EvidentStd.StatePred := @Evident.Verification.StatePred

@[deprecated Evident.Verification.Contract.Sound (since := "2026-12-14")]
abbrev EvidentStd.Contract.Sound (self : EvidentStd.Contract) :=
  @Evident.Verification.Contract.Sound self

@[deprecated Evident.Verification.StatePred.all (since := "2026-12-14")]
abbrev EvidentStd.StatePred.all := @Evident.Verification.StatePred.all

@[deprecated Evident.Verification.StatePred.holds (since := "2026-12-14")]
abbrev EvidentStd.StatePred.holds (self : EvidentStd.StatePred) :=
  @Evident.Verification.StatePred.holds self

@[deprecated Evident.Verification.StatePred.mem_all (since := "2026-12-14")]
theorem EvidentStd.StatePred.mem_all (self : EvidentStd.StatePred) :
    type_of% (@Evident.Verification.StatePred.mem_all self) :=
  @Evident.Verification.StatePred.mem_all self

@[deprecated Evident.Verification.Contract.mk (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.Contract.mk := @Evident.Verification.Contract.mk

@[deprecated Evident.Verification.StatePred.nonzero (since := "2026-12-14"), match_pattern]
abbrev EvidentStd.StatePred.nonzero := @Evident.Verification.StatePred.nonzero

@[deprecated Evident.Verification.Contract.ensures (since := "2026-12-14")]
abbrev EvidentStd.Contract.ensures (self : EvidentStd.Contract) :=
  @Evident.Verification.Contract.ensures self

@[deprecated Evident.Verification.Contract.requires (since := "2026-12-14")]
abbrev EvidentStd.Contract.requires (self : EvidentStd.Contract) :=
  @Evident.Verification.Contract.requires self

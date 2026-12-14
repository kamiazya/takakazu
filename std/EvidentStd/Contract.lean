-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Contract

/-!
# Deprecated names of the contract language

The definitions and theorems of this module moved to `Evident.Verification.Contract` (entry
module `Evident.Contract`). This module keeps each public name as a deprecated alias of its new
name, so that code written against the old names still builds, with a deprecation warning.
Use the new names. The aliases are removed once no downstream consumer uses them.

A constructor or a field is reached through the aliased type with dot notation (`.nonzero`); a
fully qualified constructor name under the old namespace is not kept.
-/

@[deprecated Evident.Verification.Contract.Sound (since := "2026-12-14")]
abbrev EvidentStd.Contract.Sound := @Evident.Verification.Contract.Sound

@[deprecated Evident.Verification.StatePred.all (since := "2026-12-14")]
abbrev EvidentStd.StatePred.all := @Evident.Verification.StatePred.all

@[deprecated Evident.Verification.StatePred.holds (since := "2026-12-14")]
abbrev EvidentStd.StatePred.holds := @Evident.Verification.StatePred.holds

@[deprecated Evident.Verification.StatePred.mem_all (since := "2026-12-14")]
theorem EvidentStd.StatePred.mem_all : type_of% @Evident.Verification.StatePred.mem_all := @Evident.Verification.StatePred.mem_all

@[deprecated Evident.Verification.Contract (since := "2026-12-14")]
abbrev EvidentStd.Contract := @Evident.Verification.Contract

@[deprecated Evident.Verification.StatePred (since := "2026-12-14")]
abbrev EvidentStd.StatePred := @Evident.Verification.StatePred

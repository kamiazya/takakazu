import Evident.Contract
import Evident.Assurance
import EvidentStd
import Lean

/-!
# Entry modules and deprecated names resolve to the canonical declarations

For every short name that an entry module of Evident exports, `#same_const` checks that the
short name and the canonical name resolve to the same constant, so that importing through the
entry module gives the same definitions and theorems as importing the implementation module.
For a sample of each kind of deprecated alias in `EvidentStd`, `rfl` checks that it is the
canonical declaration, and code written against the old names (constructors, patterns, fields
and dot notation) still elaborates. `#exports_are` checks that the list of `#same_const` lines
covers every name exported into `Evident`. Any failure is an error, which fails `check.sh`.
Add a line here for each name an entry module exports.
-/

open Lean Elab Command

/-- `#same_const a b`: the identifiers `a` and `b` resolve to the same constant. -/
elab "#same_const " a:ident b:ident : command => do
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  unless ca == cb do
    throwError "{a} resolves to {ca}, but {b} resolves to {cb}"

/-- `#exports_are [a, b, ...]`: the names exported into the `Evident` namespace (aliases made by
`export` in an entry module) are exactly these. -/
elab "#exports_are " "[" names:ident,* "]" : command => do
  let env ← getEnv
  let listed := names.getElems.map (·.getId) |>.qsort Name.lt
  let actual := (Lean.aliasExtension.getState env).toList.map (·.1)
    |>.filter (fun n => (`Evident).isPrefixOf n && !(`Evident.Verification).isPrefixOf n)
    |>.toArray.qsort Name.lt
  unless listed == actual do
    throwError "the entry modules export {actual}, but this file lists {listed}"

-- Evident.Contract
#same_const Evident.StatePred Evident.Verification.StatePred
#same_const Evident.Contract Evident.Verification.Contract

-- Evident.Assurance
#same_const Evident.Assurance.Status Evident.Verification.Assurance.Status
#same_const Evident.Assurance.Claim Evident.Verification.Assurance.Claim
#same_const Evident.Assurance.Requirement Evident.Verification.Assurance.Requirement
#same_const Evident.Assurance.Profile Evident.Verification.Assurance.Profile
#same_const Evident.Assurance.Verdict Evident.Verification.Assurance.Verdict
#same_const Evident.Assurance.Support Evident.Verification.Assurance.Support
#same_const Evident.Assurance.Conclusion Evident.Verification.Assurance.Conclusion
#same_const Evident.Assurance.SupportRequirement Evident.Verification.Assurance.SupportRequirement
#same_const Evident.Assurance.check Evident.Verification.Assurance.check
#same_const Evident.Assurance.derive Evident.Verification.Assurance.derive
#same_const Evident.Assurance.deriveFrom Evident.Verification.Assurance.deriveFrom

#exports_are [Evident.StatePred, Evident.Contract, Evident.Assurance.Status,
  Evident.Assurance.Claim, Evident.Assurance.Requirement, Evident.Assurance.Profile,
  Evident.Assurance.Verdict, Evident.Assurance.Support, Evident.Assurance.Conclusion,
  Evident.Assurance.SupportRequirement, Evident.Assurance.check, Evident.Assurance.derive,
  Evident.Assurance.deriveFrom]

-- Dot notation reaches the canonical declarations through a short name.
example (c : Evident.Contract) (f : BitVec 32 → BitVec 32) :
    c.Sound f = Evident.Verification.Contract.Sound c f := rfl

-- The deprecated aliases are the canonical declarations.
set_option linter.deprecated false in
example : @EvidentStd.StatePred = @Evident.Verification.StatePred := rfl
set_option linter.deprecated false in
example : @EvidentStd.Contract.Sound = @Evident.Verification.Contract.Sound := rfl
set_option linter.deprecated false in
example : @EvidentStd.Assurance.check = @Evident.Verification.Assurance.check := rfl
-- Code written against the old names: constructors, patterns, fields and dot notation.
section
set_option linter.deprecated false
open EvidentStd.Assurance
example : Status.proven = Evident.Verification.Assurance.Status.proven := rfl
example : (.proven : Status) = Evident.Verification.Assurance.Status.proven := rfl
example (s : Status) : Bool := match s with | Status.proven => true | _ => false
example (c : Claim) : c.status = Evident.Verification.Assurance.Claim.status c := rfl
example (c : Claim) : Claim.status c = c.status := rfl
example (cs : List Claim) (r : Requirement) :
    r.holds cs = Evident.Verification.Assurance.Requirement.holds cs r := rfl
example (c : EvidentStd.Contract) : c.requires = EvidentStd.Contract.requires c := rfl
example : EvidentStd.StatePred.nonzero = Evident.Verification.StatePred.nonzero := rfl
end
set_option linter.deprecated false in
example : @EvidentStd.Assurance.check_met_iff = @Evident.Verification.Assurance.check_met_iff := rfl

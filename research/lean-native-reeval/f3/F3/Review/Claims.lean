import F3.CaseC

/-! Review attack `Claims.lean` (f3-review/attacks), copied as a recorded control. Import and module prefix
adapted; `#guard_msgs in` added before each command that reports. The pinned messages are the
results of the current checker; the v1 results are in `out/review-v1.log` and REPORT.md §1 and §5. -/
namespace F3.Attack
open F3.CaseC
-- (a) bit claim on an empty reference list
/--
error: refused (precondition): `F3.Attack.expand_bits_empty`: the sample is empty
-/
#guard_msgs in
@[f3_claim polyQ] theorem expand_bits_empty : ClaimBitsOnSample expandF [] := by decide
-- (b) bit claim against a "reference" produced by the procedure itself
def selfRef : List (UInt64 × UInt64) := sample.map fun x => (x.toBits, (expandF x).toBits)
#guard_msgs in
@[f3_claim polyQ] theorem expand_bits_self : ClaimBitsOnSample expandF selfRef := by decide +kernel
-- (c) error claim on an empty sample with bound 0
/--
error: refused (precondition): `F3.Attack.reassoc_err_empty`: the sample is empty
-/
#guard_msgs in
@[f3_claim polyQ] theorem reassoc_err_empty : ClaimErrorOnSample polyQ reassocF [] 0 := by decide
-- (d) error claim with a bound of 10^9
#guard_msgs in
@[f3_claim polyQ] theorem expand_err_huge : ClaimErrorOnSample polyQ expandF sample (10 ^ 9) := by decide +kernel
-- (e) the sampled bit check, registered as kind (i) "proof (every input)" over a finite index, carrier Nat
def refOut (i : Fin 48) : Nat := (refBits[i.1]!).2.toNat
def hornerOut (i : Fin 48) : Nat := (hornerF (Float.ofBits (refBits[i.1]!).1)).toBits.toNat
/--
error: refused (capability): `F3.Attack.horner_bits_as_exact` claims exact equality over `Nat`, which is not an exact carrier [Rat]
-/
#guard_msgs in
@[f3_claim refOut] theorem horner_bits_as_exact : ClaimExact refOut hornerOut := by decide +kernel
/--
info: ["ClaimBitsOnSample (kernel-decided on a finite sample): F3.CaseC.expandF by F3.Attack.expand_bits_self",
  "ClaimBitsOnSample (kernel-decided on a finite sample): F3.CaseC.hornerF by F3.CaseC.horner_bits",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.expandF by F3.Attack.expand_err_huge",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.expandF by F3.CaseC.expand_err",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.hornerF by F3.CaseC.horner_err",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.reassocF by F3.CaseC.reassoc_err",
  "ClaimExact (proof (every input)): F3.CaseC.hornerQ by F3.CaseC.horner_exact",
  "ClaimExact (proof (every input)): F3.CaseC.reassocQ by F3.CaseC.reassoc_exact"]
-/
#guard_msgs in
#eval R.claimsFor ``polyQ
/--
info: []
-/
#guard_msgs in
#eval R.claimsFor ``refOut
end F3.Attack

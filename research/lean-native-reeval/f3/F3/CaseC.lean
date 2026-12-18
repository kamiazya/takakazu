import F3.Registry
import F3.CaseC.Ref

/-!
# Case C: numeric procedures that are equal in exact arithmetic

An independent minimal example. The model is the cubic `p x = 3/4 - 5/2 x + 2 x² + 1/8 x³` over
`Rat` (`polyQ`, the expanded form). The procedures are written once, over any carrier with `+`
and `*` (`expandG`, `reassocG`, `hornerG`), and used at `Rat` and at `Float` (binary64).

Three claims are kept apart, as three claim kinds of the registry (`F3/Base.lean`):

* (i) `ClaimExact`: a procedure over `Rat` equals the model on every input. **Proof.**
* (ii) `ClaimErrorOnSample`: on a finite sample, the exact value of the `Float` procedure's
  result is within a bound of the model. **Kernel-decided on the sample** (Lean v4.36 gives
  `Float` a logical model, `Float.Model`, so the kernel evaluates `Float` arithmetic). It is not a
  bound for all inputs.
* (iii) `ClaimBitsOnSample`: on the inputs recorded from the reference implementation
  (`rust/c_ref`, Horner in `f64`), the `Float` procedure gives the recorded bits.
  **Kernel-decided on the sample**, against data measured from rustc.

The exact procedures are also bound as realizations (`Realizes polyQ _ Rel.exact`) with one
plan line (R + E + P). R-14 (a `Float` reassociation claimed as an equal procedure) is refused
at three places (below).
-/

namespace F3.CaseC

open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-! ## The procedures, written once -/

/-- The coefficients `(c0, c1, c2, c3)`. -/
abbrev Coeffs (α : Type) := α × α × α × α

/-- Expanded, summed left to right: `((c0 + c1 x) + c2 x²) + c3 x³`. -/
def expandG {α : Type} [Add α] [Mul α] (c : Coeffs α) (x : α) : α :=
  c.1 + c.2.1 * x + c.2.2.1 * (x * x) + c.2.2.2 * (x * x * x)

/-- The same terms, reassociated pairwise: `(c0 + c1 x) + (c2 x² + c3 x³)`. -/
def reassocG {α : Type} [Add α] [Mul α] (c : Coeffs α) (x : α) : α :=
  (c.1 + c.2.1 * x) + (c.2.2.1 * (x * x) + c.2.2.2 * (x * x * x))

/-- Horner: `((c3 x + c2) x + c1) x + c0`. -/
def hornerG {α : Type} [Add α] [Mul α] (c : Coeffs α) (x : α) : α :=
  ((c.2.2.2 * x + c.2.2.1) * x + c.2.1) * x + c.1

def cQ : Coeffs Rat := (3 / 4, -5 / 2, 2, 1 / 8)
/-- The same coefficients in binary64; each is exactly representable (`cF_exact`). -/
def cF : Coeffs Float := (0.75, -2.5, 2.0, 0.125)

/-! ## The model and the procedures at each carrier (named constants: the registry binds names) -/

/-- **The model.** -/
def polyQ (x : Rat) : Rat := expandG cQ x

def hornerQ (x : Rat) : Rat := hornerG cQ x
def reassocQ (x : Rat) : Rat := reassocG cQ x
def expandF (x : Float) : Float := expandG cF x
def reassocF (x : Float) : Float := reassocG cF x
def hornerF (x : Float) : Float := hornerG cF x

theorem cF_exact : floatExact cF.1 = some cQ.1 ∧ floatExact cF.2.1 = some cQ.2.1 ∧
    floatExact cF.2.2.1 = some cQ.2.2.1 ∧ floatExact cF.2.2.2 = some cQ.2.2.2 := by decide +kernel

/-! ## (i) Exact equivalence over `Rat`: proofs -/

@[f3_claim polyQ] theorem horner_exact : ClaimExact polyQ hornerQ := by
  intro x; simp only [hornerQ, polyQ, hornerG, expandG, cQ]; grind

@[f3_claim polyQ] theorem reassoc_exact : ClaimExact polyQ reassocQ := by
  intro x; simp only [reassocQ, polyQ, reassocG, expandG, cQ]; grind

/-! ## (iii) Bit equality with the reference implementation, on its recorded inputs -/

@[f3_claim polyQ] theorem horner_bits : ClaimBitsOnSample hornerF refBits := by decide +kernel

-- The compiled `Float` code (C `double`, `extern`) gives the same verdict as the kernel's model
-- on this sample [measured].
#guard refBits.all fun r => (hornerF (Float.ofBits r.1)).toBits == r.2


/-! ## (ii) Finite-precision error, on the same sample (kernel-decided; not a bound for all inputs)

Measured maxima on the 48 inputs (`out/caseC-measure.txt`): Horner about `1.8e-14`, expanded
`1.1e-14`, reassociated `7.4e-15`. The claims state `2^-45` (about `2.8e-14`); `2^-47` (about
`7.1e-15`) is refuted for each of them on this sample. -/

def sample : List Float := refBits.map (Float.ofBits ·.1)

@[f3_claim polyQ] theorem horner_err : ClaimErrorOnSample polyQ hornerF sample (1 / 2 ^ 45) := by decide +kernel
@[f3_claim polyQ] theorem expand_err : ClaimErrorOnSample polyQ expandF sample (1 / 2 ^ 45) := by decide +kernel
@[f3_claim polyQ] theorem reassoc_err : ClaimErrorOnSample polyQ reassocF sample (1 / 2 ^ 45) := by decide +kernel

theorem err_tight_refuted : ¬ ClaimErrorOnSample polyQ hornerF sample (1 / 2 ^ 47) ∧
    ¬ ClaimErrorOnSample polyQ expandF sample (1 / 2 ^ 47) ∧
    ¬ ClaimErrorOnSample polyQ reassocF sample (1 / 2 ^ 47) := by decide +kernel

/-! ## (iii), the other two procedures: bit equality with the reference fails (kernel-decided) -/

theorem expand_bits_refuted : ¬ ClaimBitsOnSample expandF refBits := by decide +kernel
theorem reassoc_bits_refuted : ¬ ClaimBitsOnSample reassocF refBits := by decide +kernel

/-- The number of recorded inputs on which each procedure differs from the reference:
Horner 0, expanded 25, reassociated 23 (of 48); expanded and reassociated differ from each
other on 18. -/
def mismatches (p : Float → Float) : Nat := (refBits.filter fun r => (p (Float.ofBits r.1)).toBits != r.2).length

theorem mismatch_counts : mismatches hornerF = 0 ∧ mismatches expandF = 25 ∧ mismatches reassocF = 23 := by
  decide +kernel

/-! ## R-14: a `Float` reassociation claimed as an equal procedure is refused

1. By the kernel: an input where the two orders give different bits (`r14_counterexample`).
2. By the registry, whatever the proof: kind (i) is refused over `Float` (`capability`), before
   the proof is looked at (`r14_claim`, proved here with `sorry`).
3. By the registry, if the claim is made as kind (iii) against the reference with `sorry`
   (`evidence`). -/

def x14 : Float := Float.ofBits 13841205468773524439

theorem r14_counterexample : expandF x14 ≠ reassocF x14 ∧ (expandF x14).toBits ≠ (reassocF x14).toBits := by
  decide +kernel

theorem r14_not_exact : ¬ ClaimExact expandF reassocF := fun h => r14_counterexample.1 (h x14).symm

/--
error: refused (capability): `F3.CaseC.r14_claim` claims exact equality over `Float`, which is not an exact carrier [Rat]
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[f3_claim expandF] theorem r14_claim : ClaimExact expandF reassocF := sorry

/--
error: refused (evidence): `F3.CaseC.r14_bits` depends on [sorryAx], beyond [propext, Classical.choice, Quot.sound]
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[f3_claim polyQ] theorem r14_bits : ClaimBitsOnSample reassocF refBits := sorry

/-! ## The binding is by name: a claim stated through the generic procedure is refused

The model has to be the named constant `polyQ`; the same statement written with `expandG cQ`
(definitionally equal) is refused (`capability`), as F2's c3. -/

/--
error: refused (capability): `F3.CaseC.horner_exact_generic` is a claim about `expandG cQ`, not about `F3.CaseC.polyQ`
-/
#guard_msgs in
@[f3_claim polyQ] theorem horner_exact_generic : ClaimExact (expandG cQ) (hornerG cQ) := horner_exact

/-! ## The exact procedures as realizations, and the plan (R + E + P) -/

def claimOf (st : Status) (ev : String) : Claim :=
  { id := "cubic", status := st, evidence := ev, scope := "every Rat", premises := [], assumptions := [] }

/-- A total, exact realization from a procedure over `Rat`. -/
def exactReal (name : String) (f : Rat → Rat) : Realization Rat Rat Unit where
  name := name
  claim := claimOf .proven name
  decl := { space := fun _ => true, failures := [], success := fun x v => v == polyQ x,
            successWitness := some (0, polyQ 0) }
  impl x := .ok (f x)

def hornerR : Realization Rat Rat Unit := exactReal "horner" hornerQ
def reassocR : Realization Rat Rat Unit := exactReal "reassoc" reassocQ

/-- The exact need: every `Rat`, no failure, the model's value. -/
def needExact : Need Rat Rat :=
  { name := "exact", req := ⟨fun _ => true, [], true⟩, accept := fun x v => v == polyQ x, status := .proven }

theorem exactReal_rel (f : Rat → Rat) (h : ClaimExact polyQ f) (n : String) :
    Realizes polyQ (exactReal n f) Rel.exact := by
  intro x _ v hv; simp only [exactReal, Outcome.ok.injEq] at hv; subst hv; exact h x

theorem exactReal_sound (f : Rat → Rat) (h : ClaimExact polyQ f) (n : String) : (exactReal n f).Sound :=
  ⟨fun _ _ _ _ he => by simp [exactReal] at he,
   fun x _ v hv => by
    simp only [exactReal, Outcome.ok.injEq] at hv; subst hv
    simp [exactReal, Decl.expected, firstCase, h x]⟩

theorem exactReal_compat (f : Rat → Rat) (n : String) : Compatible needExact (exactReal n f) where
  covers _ _ := rfl
  failures _ _ _ h := by simp [exactReal, firstCase] at h
  accuracy _ _ _ _ h := h
  status := by simp only [needExact, exactReal, claimOf]; decide

@[f3_realizes polyQ] theorem hornerR_rel : Realizes polyQ hornerR Rel.exact := exactReal_rel _ horner_exact _
@[f3_realizes polyQ] theorem reassocR_rel : Realizes polyQ reassocR Rel.exact := exactReal_rel _ reassoc_exact _
@[f3_compat] theorem hornerR_compat : Compatible needExact hornerR := exactReal_compat _ _
@[f3_compat] theorem reassocR_compat : Compatible needExact reassocR := exactReal_compat _ _

/--
info: plan `F3.CaseC.plan`: F3.CaseC.polyQ for F3.CaseC.needExact uses F3.CaseC.hornerR under Rel.exact; other registered candidates: [F3.CaseC.reassocR]
-/
#guard_msgs in
@[f3_plan] def plan : Candidate polyQ needExact :=
  ⟨hornerR, Rel.exact, hornerR_rel, exactReal_sound _ horner_exact _, hornerR_compat⟩

/-! ## What a consumer reads -/

/--
info: "plan F3.CaseC.plan uses F3.CaseC.hornerR"
-/
#guard_msgs in
#eval R.planFor ``polyQ ``needExact

/--
info: ["ClaimBitsOnSample (kernel-decided on a finite sample): F3.CaseC.hornerF by F3.CaseC.horner_bits",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.expandF by F3.CaseC.expand_err",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.hornerF by F3.CaseC.horner_err",
  "ClaimErrorOnSample (kernel-decided on a finite sample): F3.CaseC.reassocF by F3.CaseC.reassoc_err",
  "ClaimExact (proof (every input)): F3.CaseC.hornerQ by F3.CaseC.horner_exact",
  "ClaimExact (proof (every input)): F3.CaseC.reassocQ by F3.CaseC.reassoc_exact"]
-/
#guard_msgs in
#eval R.claimsFor ``polyQ

end F3.CaseC

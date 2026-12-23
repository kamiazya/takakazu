import Evident.Verification.Assurance

/-!
# Trial 7: the fixtures of the IS and SC self-tests, over `main` only

`p1c/DECISIONS.md` item 2: trial 6's controls name E′ and are not reused; these fixtures are
written over `main` (`fee578cefa04ec2d875954e787448a3b29d0167f`) only. They use
`Evident.Verification.Assurance.check` and `check_unmet_iff` (`Assurance.lean`:2681, :2714 at
`main`), which are not declarations of sections 2 and 5 (DECISIONS.md item 4). Built at `main`
only, and run by `mains/T7Meta.lean fixtures` after P3 and before P4. Nothing in this file had been
elaborated when it was written.

IS (section 6.4: "a changed relation, a swapped binder order, an explicit binder"):

* `IS_fix` must be accepted against `check_unmet_iff`;
* `IS_negRel` (`↔` changed to `→`), `IS_negOrder` (`{p}` before `{cs}`) and `IS_negExplicit`
  (`(cs)` explicit) must each be rejected.

SC (flagged: `Assurance.check`, `Assurance.check_unmet_iff`, `sorryAx`):

* `SCfix_clean` must report nothing;
* `SCfix_direct` must be flagged at step 1 (its own proof uses `check_unmet_iff`);
* `SCfix_trans` must be flagged through step 2 only (its type and value name neither flagged
  constant; `SCfix_mid`, which it uses, rewrites with `SCfix_h`, whose type names
  `Assurance.check`).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Trial7Fixtures

open Evident.Verification

/-! ## IS -/

def ISfix_Stmt (C : List Assurance.Claim → Assurance.Profile → Assurance.Verdict) : Prop :=
  ∀ {cs : List Assurance.Claim} {p : Assurance.Profile} {f : List Assurance.Requirement},
    C cs p = .unmet f ↔ f = Assurance.failing cs p ∧ f ≠ []

def ISneg_Rel (C : List Assurance.Claim → Assurance.Profile → Assurance.Verdict) : Prop :=
  ∀ {cs : List Assurance.Claim} {p : Assurance.Profile} {f : List Assurance.Requirement},
    C cs p = .unmet f → f = Assurance.failing cs p ∧ f ≠ []

def ISneg_Order (C : List Assurance.Claim → Assurance.Profile → Assurance.Verdict) : Prop :=
  ∀ {p : Assurance.Profile} {cs : List Assurance.Claim} {f : List Assurance.Requirement},
    C cs p = .unmet f ↔ f = Assurance.failing cs p ∧ f ≠ []

def ISneg_Explicit (C : List Assurance.Claim → Assurance.Profile → Assurance.Verdict) : Prop :=
  ∀ (cs : List Assurance.Claim) {p : Assurance.Profile} {f : List Assurance.Requirement},
    C cs p = .unmet f ↔ f = Assurance.failing cs p ∧ f ≠ []

def IS_fix : Prop := ISfix_Stmt Assurance.check
def IS_negRel : Prop := ISneg_Rel Assurance.check
def IS_negOrder : Prop := ISneg_Order Assurance.check
def IS_negExplicit : Prop := ISneg_Explicit Assurance.check

/-! ## SC -/

/-- A copy of the body of `Assurance.check`. -/
def SCfix_check (cs : List Assurance.Claim) (p : Assurance.Profile) : Assurance.Verdict :=
  match Assurance.failing cs p with
  | [] => .met
  | f@(_ :: _) => .unmet f

theorem SCfix_h : SCfix_check = Assurance.check := by
  funext cs p
  unfold SCfix_check Assurance.check
  cases Assurance.failing cs p <;> rfl

theorem SCfix_clean : SCfix_check [] [] = .met := rfl

theorem SCfix_direct {cs : List Assurance.Claim} {p : Assurance.Profile}
    {f : List Assurance.Requirement} (h : Assurance.check cs p = .unmet f) : f ≠ [] :=
  (Assurance.check_unmet_iff.1 h).2

theorem SCfix_mid : SCfix_check [] [] = .met := by
  rw [SCfix_h]
  rfl

theorem SCfix_trans : SCfix_check [] [] = .met := SCfix_mid

end Trial7Fixtures

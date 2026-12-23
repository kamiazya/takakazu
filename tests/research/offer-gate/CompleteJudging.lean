import Evidentc.Realization.GenerateExamples

/-!
# Research: judging a plan and a generation against the issuer's inventory

Research prototype, outside the `Evidentc` library (its globs do not select this directory), so
the library check and its axiom shards do not read it. Run from the repository root after
`lake build Evidentc.Realization.GenerateExamples`:

    lake env lean tests/research/offer-gate/CompleteJudging.lean

**The hole.** `Plan.check` judges the claims with `Assurance.check`, which reads the records it
is given: a refuted record removed from them leaves the rest, and a check that the refuted
record failed now passes (`Requirement.satisfied_of_refutation_deleted` in the library; the
`#guard`s below on the fixture of `direct`). `Offer.generate` passes its claims to
`Plan.check`, so it has the same hole.

**The wrapper.** `checkPlanComplete inv` runs `Plan.check` unchanged and then
`Assurance.checkComplete inv` over the same requirements (`Plan.requirements`), so a
requirement also fails when the number of records with its id and its subject is not the one
the issuer's `ClaimInventory` says. `generateComplete inv` does the same after `Offer.generate`,
over what the generation asked of the chosen offer (`Offer.feasibleProfile`: the code link, the
entry's claim and the further requirements).

Proved here:

* `checkPlanComplete_ok_iff`, `generateComplete_ok_iff`: what the wrappers accept;
* `checkPlanComplete_of_sublist`: against an inventory that the full records match, the wrapper
  accepts a sublist of the records only if `Plan.check` accepts the full records;
* `generateComplete_of_sublist`: likewise, the full records meet every requirement the
  generation asked of the chosen offer. It does not say that `Offer.generate` on the full
  records chooses the same offer;
* `checkPlanComplete_reissued`, `generateComplete_reissued` (**the residual hole**): with the
  inventory counted from the records themselves (`inventoryOf cs`), the wrappers are exactly
  `Plan.check` and `Offer.generate`. An attacker who removes a record and reissues the inventory
  with it passes. The integrity of the inventory is an assumption, as the library states for
  `checkComplete`.

Two more residual holes, against the issuer's own inventory `inventoryOf full` (`#guard`s only):
a count inventory misses a **count-preserving replacement** and a **rewritten range**.

* `replaced`: the refuted record swapped for a second copy of the proven record of `direct`. The
  count per id and subject is unchanged, so `complete` and `generateComplete` accept;
* `moved`: the refuted record kept, its range rewritten to `[70000, 70001]`, which is elsewhere
  than the asked range. The count is unchanged and the refutation no longer applies, so
  `complete` accepts.

The `#guard`s are evaluated by compiled code on the fixture of `direct` in Rust: tests of these
inputs, not theorems, and they share the gap of compiled code (`@[implemented_by]`) stated in
`OfferAxiomGate.lean`. No `check.sh` and no CI job runs this directory: the guards are evidence
only when run by hand.
-/

namespace OfferGate.Complete

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The inventory counted from the records `cs`: for each id and subject, the number of records
with that id and that subject. -/
def inventoryOf (cs : List Assurance.Claim) : Assurance.ClaimInventory :=
  fun k s => cs.countP fun c => c.id == k && c.subject == s

theorem inventoryOf_reads (cs : List Assurance.Claim) (r : Assurance.Requirement) :
    inventoryOf cs r.claim r.subject = cs.countP r.reads := rfl

/-- Against the inventory counted from the records themselves, `checkComplete` is `check`. -/
theorem checkComplete_inventoryOf (cs : List Assurance.Claim) (p : Assurance.Profile) :
    Assurance.checkComplete (inventoryOf cs) cs p = Assurance.check cs p := by
  have : (fun r => !r.holdsComplete (inventoryOf cs) cs) =
      fun r : Assurance.Requirement => !r.holds cs := by
    funext r
    simp [Assurance.Requirement.holdsComplete, inventoryOf_reads]
  unfold Assurance.checkComplete Assurance.check Assurance.failing
  rw [this]

/-- "Met" against an inventory is "met" by the plain check. -/
theorem check_of_checkComplete {inv : Assurance.ClaimInventory} {cs : List Assurance.Claim}
    {p : Assurance.Profile} (h : Assurance.checkComplete inv cs p = .met) :
    Assurance.check cs p = .met :=
  Assurance.check_met_iff.2 fun r hr => (Assurance.checkComplete_met_iff.1 h r hr).2

/-! ## The plan -/

/-- **Check a plan against an inventory**: `Plan.check`, then `Assurance.checkComplete inv`
over the plan's requirements about the code it returned. -/
def checkPlanComplete (inv : Assurance.ClaimInventory) (req : Request)
    (claims : List Assurance.Claim) (available : List Site) (p : Plan m need)
    (l : Lowering conv p.chosen.impl.impl) (b : Bounds need conv) (name : String) :
    Except (List Refusal) Code :=
  match Plan.check req claims available p l b name with
  | .error rs => .error rs
  | .ok code =>
    match Assurance.checkComplete inv claims (p.requirements req l b code) with
    | .met => .ok code
    | .unmet failing => .error (failing.map .unmetAssurance)

variable {inv : Assurance.ClaimInventory} {req : Request} {claims : List Assurance.Claim}
  {available : List Site} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
  {b : Bounds need conv} {name : String} {code : Code}

theorem checkPlanComplete_ok_iff :
    checkPlanComplete inv req claims available p l b name = .ok code ↔
      Plan.check req claims available p l b name = .ok code ∧
        Assurance.checkComplete inv claims (p.requirements req l b code) = .met := by
  unfold checkPlanComplete
  constructor
  · intro h
    split at h
    · cases h
    · next c hc =>
      split at h
      · next hv => cases h; exact ⟨hc, hv⟩
      · cases h
  · rintro ⟨hc, hv⟩
    simp [hc, hv]

/-- **Removing records is detected against the issuer's inventory**: if the records `full`
match `inv` on every requirement of the plan about its code, a sublist of them that the wrapper
accepts is one whose full records `Plan.check` accepts. -/
theorem checkPlanComplete_of_sublist {full stripped : List Assurance.Claim}
    (hsub : stripped.Sublist full)
    (hinv : ∀ r ∈ p.requirements req l b code, full.countP r.reads = inv r.claim r.subject)
    (h : checkPlanComplete inv req stripped available p l b name = .ok code) :
    Plan.check req full available p l b name = .ok code := by
  obtain ⟨hc, hv⟩ := checkPlanComplete_ok_iff.1 h
  obtain ⟨hcode, hsite, -⟩ := Plan.check_ok_iff.1 hc
  exact Plan.check_ok_iff.2
    ⟨hcode, hsite, check_of_checkComplete (Assurance.checkComplete_of_sublist hsub hinv hv)⟩

/-- **The residual hole**: against the inventory counted from the records it is given, the
wrapper is `Plan.check`. An inventory reissued together with the records detects nothing. -/
theorem checkPlanComplete_reissued :
    checkPlanComplete (inventoryOf claims) req claims available p l b name =
      Plan.check req claims available p l b name := by
  unfold checkPlanComplete
  cases hc : Plan.check req claims available p l b name with
  | error rs => rfl
  | ok c =>
    obtain ⟨-, -, hmet⟩ := Plan.check_ok_iff.1 hc
    simp only [checkComplete_inventoryOf, hmet]

/-! ## The generation -/

/-- Why the generation against an inventory refuses: the generation's own refusal, or the
requirements the chosen offer's records do not meet against the inventory. -/
inductive CompleteRefusal where
  | generation (r : Offer.GenerationRefusal)
  | incomplete (failing : List Assurance.Requirement)

/-- What the generation asked of the claims for the offer it chose. -/
def chosenProfile (input : GenerationInput m need conv) (g : Offer.Generated m need conv) :
    Assurance.Profile :=
  g.chosen.offer.feasibleProfile g.chosen.member input g.code

/-- **Generate against an inventory**: `Offer.generate`, then `Assurance.checkComplete inv` over
what it asked of the chosen offer. -/
def generateComplete (inv : Assurance.ClaimInventory) (input : GenerationInput m need conv) :
    Except CompleteRefusal (Offer.Generated m need conv) :=
  match Offer.generate input with
  | .error r => .error (.generation r)
  | .ok g =>
    match Assurance.checkComplete inv input.claims (chosenProfile input g) with
    | .met => .ok g
    | .unmet failing => .error (.incomplete failing)

variable {input : GenerationInput m need conv} {g : Offer.Generated m need conv}

theorem generateComplete_ok_iff :
    generateComplete inv input = .ok g ↔
      Offer.generate input = .ok g ∧
        Assurance.checkComplete inv input.claims (chosenProfile input g) = .met := by
  unfold generateComplete
  constructor
  · intro h
    split at h
    · cases h
    · next g' hc =>
      split at h
      · next hv => cases h; exact ⟨hc, hv⟩
      · cases h
  · rintro ⟨hc, hv⟩
    simp [hc, hv]

/-- **Removing records is detected against the issuer's inventory**: if the generation on a
sublist of the records `full` is accepted against an inventory that `full` matches, `full` meets
every requirement the generation asked of the offer it chose. Whether `Offer.generate` on
`full` chooses the same offer is not claimed. -/
theorem generateComplete_of_sublist {full : List Assurance.Claim}
    (hsub : input.claims.Sublist full)
    (hinv : ∀ r ∈ chosenProfile input g, full.countP r.reads = inv r.claim r.subject)
    (h : generateComplete inv input = .ok g) :
    Assurance.check full (chosenProfile input g) = .met :=
  check_of_checkComplete
    (Assurance.checkComplete_of_sublist hsub hinv (generateComplete_ok_iff.1 h).2)

/-- **The residual hole**: against the inventory counted from the input's own claims, the
wrapper accepts exactly what `Offer.generate` accepts. -/
theorem generateComplete_reissued :
    (∃ g, generateComplete (inventoryOf input.claims) input = .ok g) ↔
      ∃ g, Offer.generate input = .ok g := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, (generateComplete_ok_iff.1 h).1⟩
  · rintro ⟨g, h⟩
    refine ⟨g, generateComplete_ok_iff.2 ⟨h, ?_⟩⟩
    rw [checkComplete_inventoryOf]
    exact Assurance.check_met_iff.2 (Offer.generate_meets_request h).1

/-! ## The fixture: `direct` in Rust, with a refuted record of its claim -/

open Examples RangeExamples OfferExamples FeasibleExamples

/-- A refuted record of the claim of `direct`, about its Rust text and over the range of
`needSmall`: what the issuer also issued. -/
def refutedDirect : Assurance.Claim :=
  { provenAbout "direct" .rust directRust 0 65535 with status := .refuted }

/-- Every record the issuer issued: the claim of `direct`, the code link, and the refutation. -/
def full : List Assurance.Claim := directClaims ++ [refutedDirect]

/-- The records with the refutation removed. -/
def stripped : List Assurance.Claim := directClaims

theorem stripped_sublist : stripped.Sublist full := List.sublist_append_left _ _

/-- The fit of `direct` to `needSmall` in Rust. -/
theorem directFit : Fit needSmall direct.contract .rust :=
  ⟨fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega, rfl, rfl⟩

/-- The plan of `direct` in Rust. -/
def directPlan : Plan scale needSmall :=
  (directAt .rust).planOf (directMember .rust) directFit direct.realizes

/-- `Plan.check` of `directPlan` on the claims `cs`. -/
def plain (cs : List Assurance.Claim) : Except (List Refusal) Code :=
  Plan.check askProven cs [.rust, .wgsl] directPlan (directAt .rust).lowering smallRange.bounds
    "scale"

/-- The wrapper on `directPlan`, the inventory `inv` and the claims `cs`. -/
def complete (inv : Assurance.ClaimInventory) (cs : List Assurance.Claim) :
    Except (List Refusal) Code :=
  checkPlanComplete inv askProven cs [.rust, .wgsl] directPlan (directAt .rust).lowering
    smallRange.bounds "scale"

def isOk {ε β : Type} : Except ε β → Bool
  | .ok _ => true
  | .error _ => false

-- The refutation, present, refuses under the plain check.
#guard !isOk (plain full)
-- The hole: the refutation removed, the plain check accepts.
#guard isOk (plain stripped)
-- Against the issuer's inventory, the removal is refused, naming the claim of `direct`.
#guard match complete (inventoryOf full) stripped with
  | .error rs => rs.map (fun | .unmetAssurance r => r.claim | _ => "") == ["direct"]
  | .ok _ => false
-- And the full records are refused against it as by the plain check.
#guard !isOk (complete (inventoryOf full) full)
-- A true ask with complete records passes: the issuer issued no refutation.
#guard isOk (complete (inventoryOf directClaims) directClaims)
-- The residual hole: records and inventory reissued together pass.
#guard isOk (complete (inventoryOf stripped) stripped)

-- The same on the generation.
#guard isOk (Offer.generate (input [directAt .rust] stripped))
#guard match generateComplete (inventoryOf full) (input [directAt .rust] stripped) with
  | .error (.incomplete f) => f.map (·.claim) == ["direct"]
  | _ => false
#guard isOk (generateComplete (inventoryOf directClaims) (input [directAt .rust] directClaims))
#guard isOk (generateComplete (inventoryOf stripped) (input [directAt .rust] stripped))

/-- The theorem on this fixture: against the issuer's inventory, the wrapper accepts the stripped
records only if `Plan.check` accepts the full ones (which the first `#guard` shows it does not,
on compiled code). -/
theorem complete_stripped {code : Code} (h : complete (inventoryOf full) stripped = .ok code) :
    plain full = .ok code :=
  checkPlanComplete_of_sublist stripped_sublist (fun r _ => (inventoryOf_reads full r).symm) h

/-! ## Residual holes against the issuer's inventory -/

/-- The refutation replaced by a second copy of the proven record of `direct`: the count per id
and subject is kept. -/
def replaced : List Assurance.Claim :=
  directClaims ++ [provenAbout "direct" .rust directRust 0 65535]

/-- The refutation kept, with its range rewritten to one elsewhere than the asked range. -/
def moved : List Assurance.Claim :=
  directClaims ++ [{ refutedDirect with domain := some (inputs 70000 70001) }]

-- A count-preserving replacement passes the issuer's inventory.
#guard isOk (complete (inventoryOf full) replaced)
#guard isOk (generateComplete (inventoryOf full) (input [directAt .rust] replaced))
-- A rewritten range passes it too.
#guard isOk (complete (inventoryOf full) moved)

end OfferGate.Complete

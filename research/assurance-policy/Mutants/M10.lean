import Evidentc.Realization.Feasible

/-!
# The copied policy path (the zero copy)

A copy of every definition of the policy path at T (`f6dfa9c`) that a mutant can reach, in the
order of section 6 of the preregistration: `Request.strict`, `Policy.request`, `Policy.lists`,
`Policy.shaped`, `Policy.strict?`, `Policy.allowOwn`, `adoptedBy`, `adoptedNames`,
`Plan.policyRequirements`, `Plan.checkUnder`, the strict entry `Plan.check` (as `check`),
`Offer.feasibleCandidate`, `Offer.selectFrom`, `Offer.selectUnder` and `Offer.generateUnder`.

Each body is the body at T with three mechanical changes and nothing else:

* every reference from one copy to another is written with its fully qualified name in
  `AssurancePolicyTrial.Copy`;
* no dot notation is used on a type of the library: projections and library functions are
  written by their names (`Evidentc.Realization.Policy.further pol`, not `pol.further`);
* `Offer.feasibleCandidates` and `Offer.findFeasible`, which `Offer.selectFrom` and
  `Offer.selectUnder` call at T and which call the library's `Offer.feasibleCandidate`, are
  written in place (`List.filterMap` and `List.find?` over the copy's `Offer.feasibleCandidate`),
  so that no copy reaches a library counterpart of a copied definition.

The copy calls the library only for what is not copied: the assurance model, `Plan.code?`,
`Plan.claimRequirement`, `Plan.requirements`, `Offer.toCandidate`, and the shared selection
body `selectWithAllowingWith`.
-/

namespace AssurancePolicyTrial.Copy

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
open Evident.Computation.Quality (TieRule)

variable {α : Type} {m : α → Nat} {need : Need Site α}
  {conv : Convention (Evident.Computation.Need.interface need)}

/-- Copy of `Request.strict`. -/
def Request.strict (req : Evidentc.Realization.Request) : Evidentc.Realization.Policy :=
  { evidence := Evidentc.Realization.Request.evidence req,
    further := List.map (fun f => { toFurther := f }) (Evidentc.Realization.Request.further req) }

/-- Copy of `Policy.request`. -/
def Policy.request (pol : Evidentc.Realization.Policy) : Evidentc.Realization.Request :=
  { evidence := Evidentc.Realization.Policy.evidence pol,
    further := List.map Evidentc.Realization.AllowingFurther.toFurther
      (Evidentc.Realization.Policy.further pol) }

/-- Copy of the private `Policy.lists` of `Feasible.lean`. -/
def Policy.lists (pol : Evidentc.Realization.Policy) : List (List String) :=
  Evidentc.Realization.Policy.ownAllowed pol ::
    List.map Evidentc.Realization.AllowingFurther.allowed (Evidentc.Realization.Policy.further pol)

/-- Copy of the private `Policy.shaped` of `Feasible.lean`. -/
def Policy.shaped (pol : Evidentc.Realization.Policy) (c : Selection.Candidate) : Bool :=
  match Selection.Candidate.own c with
  | r :: rs =>
    Assurance.Requirement.subject r == some (Selection.Candidate.subject c) &&
      Assurance.Requirement.required r ==
        Evidentc.Level.toStatus (Evidentc.Realization.Policy.evidence pol) &&
      Option.isSome (Assurance.Requirement.domain r) &&
      rs == List.map
        (fun f => Evidentc.Realization.Further.requirement
          (Evidentc.Realization.AllowingFurther.toFurther f))
        (Evidentc.Realization.Policy.further pol)
  | [] => false

/-- Copy of `Policy.strict?`. -/
def Policy.strict? (pol : Evidentc.Realization.Policy) : Bool :=
  List.isEmpty (Evidentc.Realization.Policy.ownAllowed pol) &&
    List.all (Evidentc.Realization.Policy.further pol)
      (fun f => List.isEmpty (Evidentc.Realization.AllowingFurther.allowed f))

/-- Copy of the private `Policy.allowOwn` of `Feasible.lean`. -/
def Policy.allowOwn (pol : Evidentc.Realization.Policy) (c : Selection.Candidate) :
    Assurance.AllowingProfile :=
  if AssurancePolicyTrial.Copy.Policy.shaped pol c then
    List.map (fun (r, a) => { toRequirement := r, allowed := a })
      (List.zip (Selection.Candidate.own c) (AssurancePolicyTrial.Copy.Policy.lists pol))
  else List.map (fun r => { toRequirement := r }) (Selection.Candidate.own c)

/-- Copy of `adoptedBy`. -/
def adoptedBy (cs : List Assurance.Claim) (p : Assurance.AllowingProfile) :
    List (Assurance.AllowingRequirement × List String) :=
  List.map (fun r => (r, List.eraseDups (List.flatMap
    (fun k => List.filter (fun a => List.contains (Assurance.AllowingRequirement.allowed r) a)
      (Assurance.Claim.carried k))
    (List.filter (Assurance.Requirement.reads (Assurance.AllowingRequirement.toRequirement r))
      cs)))) p

/-- Copy of `adoptedNames`. -/
def adoptedNames (a : List (Assurance.AllowingRequirement × List String)) : List String :=
  List.eraseDups (List.flatMap Prod.snd a)

/-- Copy of `Plan.policyRequirements`. -/
def Plan.policyRequirements (pol : Evidentc.Realization.Policy) (p : Evidentc.Realization.Plan m need)
    (l : Lowering conv (Evidentc.Realization.Plan.chosen p)) (b : Bounds need conv) (code : Code) :
    Assurance.AllowingProfile :=
  { toRequirement := Evidentc.Realization.Plan.claimRequirement
      (AssurancePolicyTrial.Copy.Policy.request pol) p l b code,
    allowed := Evidentc.Realization.Policy.ownAllowed pol } ::
    List.map (fun f =>
      { toRequirement := Evidentc.Realization.Further.requirement
          (Evidentc.Realization.AllowingFurther.toFurther f),
        allowed := Evidentc.Realization.AllowingFurther.allowed f })
      (Evidentc.Realization.Policy.further pol)

/-- Copy of `Plan.checkUnder`. -/
def Plan.checkUnder (pol : Evidentc.Realization.Policy) (claims : List Assurance.Claim)
    (available : List Site) (p : Evidentc.Realization.Plan m need)
    (l : Lowering conv (Evidentc.Realization.Plan.chosen p)) (b : Bounds need conv)
    (name : String) : Except (List Refusal) Generated :=
  let site := if List.contains available (Realization.site (Evidentc.Realization.Plan.chosen p))
    then [] else [Refusal.siteUnavailable (Realization.site (Evidentc.Realization.Plan.chosen p))]
  match Evidentc.Realization.Plan.code? p l name with
  | Except.error r => Except.error (site ++ [r])
  | Except.ok code =>
    let claims := List.map (fun k =>
      if Assurance.Claim.id k == Realization.claim (Evidentc.Realization.Plan.chosen p) then
        { k with subject := some (Evidentc.Realization.subject
          (Realization.site (Evidentc.Realization.Plan.chosen p)) (Code.print code)) }
      else k) claims
    let asked := AssurancePolicyTrial.Copy.Plan.policyRequirements pol p l b code
    match site ++ List.map (fun r => Refusal.unmetAssurance
        (Assurance.AllowingRequirement.toRequirement r)) (Assurance.checkAllowing claims asked) with
    | [] => Except.ok { code, policy := pol, adopted := AssurancePolicyTrial.Copy.adoptedBy claims asked }
    | refusals => Except.error refusals

/-- Copy of the strict entry `Plan.check`. -/
def check (req : Evidentc.Realization.Request) (claims : List Assurance.Claim)
    (available : List Site) (p : Evidentc.Realization.Plan m need)
    (l : Lowering conv (Evidentc.Realization.Plan.chosen p)) (b : Bounds need conv)
    (name : String) : Except (List Refusal) Code :=
  Except.map Generated.code (AssurancePolicyTrial.Copy.Plan.checkUnder
    (AssurancePolicyTrial.Copy.Request.strict req) claims available p l b name)

/-- Copy of `Offer.feasibleCandidate`. -/
def Offer.feasibleCandidate (req : Evidentc.Realization.Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (o : Evidentc.Realization.Offer m need conv) : Option Selection.Candidate :=
  Option.bind (Evidentc.Realization.Offer.toCandidate req b claims name o) fun c =>
    if List.contains available (Realization.site (Evidentc.Realization.Offer.chosen o)) then
      some { c with
        own := Selection.Candidate.own c ++ List.map Evidentc.Realization.Further.requirement
          (Evidentc.Realization.Request.further req) }
    else none

/-- Copy of `Offer.selectFrom`, with `Offer.feasibleCandidates` and `Offer.findFeasible` written
in place over the copy's `Offer.feasibleCandidate`. -/
def Offer.selectFrom (req : Evidentc.Realization.Request) (b : Bounds need conv)
    (claims : List Assurance.Claim) (available : List Site) (name : String)
    (q : Quality.Requirement) (decide : List Selection.Candidate → Selection.Decision)
    (offers : List (Evidentc.Realization.Offer m need conv)) :
    Except Selection.Decision (Evidentc.Realization.Offer m need conv × Option TieRule) :=
  match decide (List.filterMap
      (AssurancePolicyTrial.Copy.Offer.feasibleCandidate req b claims available name) offers) with
  | Selection.Decision.chosen n d =>
    match List.find? (fun o => Option.any (fun c => Selection.Candidate.name c == n)
        (AssurancePolicyTrial.Copy.Offer.feasibleCandidate req b claims available name o))
        offers with
    | some o => Except.ok (o, none)
    | none => Except.error (Selection.Decision.chosen n d)
  | Selection.Decision.tieBroken n names =>
    match List.find? (fun o => Option.any (fun c => Selection.Candidate.name c == n)
        (AssurancePolicyTrial.Copy.Offer.feasibleCandidate req b claims available name o))
        offers with
    | some o => Except.ok (o, some (Quality.Requirement.tie q))
    | none => Except.error (Selection.Decision.tieBroken n names)
  | d => Except.error d

/-- Copy of `Offer.selectUnder`. -/
def Offer.selectUnder (pol : Evidentc.Realization.Policy) (q : Quality.Requirement)
    (b : Bounds need conv) (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Evidentc.Realization.Offer m need conv)) :
    Except Selection.Decision (Evidentc.Realization.Offer.PolicySelected m need conv) :=
  let rw := fun (cs : List Selection.Candidate) => List.map (fun c =>
    match Selection.Candidate.own c with
    | r :: _ => { c with claims := List.map (fun k =>
        if Assurance.Claim.id k == Assurance.Requirement.claim r then
          { k with subject := some (Selection.Candidate.subject c) } else k)
        (Selection.Candidate.claims c) }
    | [] => c) cs
  Except.map (fun r =>
    { offer := Prod.fst r, policy := pol, tieRule := Prod.snd r,
      record := selectWithAllowingWith (AssurancePolicyTrial.Copy.Policy.allowOwn pol) [] q
        (rw <| List.filterMap (AssurancePolicyTrial.Copy.Offer.feasibleCandidate
          (AssurancePolicyTrial.Copy.Policy.request pol) b claims available name) offers) })
    (AssurancePolicyTrial.Copy.Offer.selectFrom (AssurancePolicyTrial.Copy.Policy.request pol) b
      claims available name q
      (fun cs => Selection.Record.decision (Selection.AllowingRecord.record
        (selectWithAllowingWith (AssurancePolicyTrial.Copy.Policy.allowOwn pol) [] q (rw cs))))
      offers)

/-- Copy of `Offer.generateUnder`. -/
def Offer.generateUnder (pol : Evidentc.Realization.Policy) (q : Quality.Requirement)
    (b : Bounds need conv) (claims : List Assurance.Claim) (available : List Site) (name : String)
    (offers : List (Evidentc.Realization.Offer m need conv)) :
    Except (Selection.Decision ⊕ List Refusal)
      (Evidentc.Realization.Offer.PolicySelected m need conv × Generated) :=
  match AssurancePolicyTrial.Copy.Offer.selectUnder pol q b claims available name offers with
  | Except.error d => Except.error (Sum.inl d)
  | Except.ok s =>
    match Evidentc.Realization.Offer.fit (Evidentc.Realization.Offer.PolicySelected.offer s) with
    | FitDecision.fits hf =>
      match AssurancePolicyTrial.Copy.Plan.checkUnder pol claims available
          ⟨Evidentc.Realization.Offer.chosen (Evidentc.Realization.Offer.PolicySelected.offer s), hf⟩
          (Evidentc.Realization.Offer.lowering (Evidentc.Realization.Offer.PolicySelected.offer s))
          b name with
      | Except.ok g => Except.ok (s, g)
      | Except.error rs => Except.error (Sum.inr rs)
    | FitDecision.unfit _ _ => Except.error (Sum.inr [])

end AssurancePolicyTrial.Copy

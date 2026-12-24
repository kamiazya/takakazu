import Evidentc.Realization.Evidence.Derive

/-!
# Evidence, a research prototype: `tested` that also asks how the comparison was built

`deriveClaims` gives `tested` to a result that corresponds (stage 4) with every planned input
run. It does not ask whether the program that ran kept the reference apart from the code under
test: a runner that linked both into one executable, where the linker may fold the two into one
machine code, or that compared the code with golden data made from its own output, derives
`tested` alike. The result file's `program_sha256` note names the executable that ran, and is
compared with nothing (`Evidentc.Realization.Evidence.Result`).

This module adds a **separate, stricter outcome** beside `outcome`, and leaves `outcome`,
`claimsFor` and `deriveClaims` as they are:

* **The issuer's build list** (`BuildList`): from the digest of a built executable (the value of
  a result's `program_sha256` note) to how that executable compares the code with the reference
  (`Comparison`). The list is the caller's, like the reviewed references; it is **not read from
  the result file**, whose note is only looked up in it.
* `Comparison.separate`: the reference and the code under test are in no common compilation
  unit and no common link, and call no common library. `Comparison.data source`: the code is
  compared with data, made by `source` (a Lean evaluation, an outside implementation, a GPU
  output), not from the code's own output. A third structure, one program holding both, has no
  value here: this prototype accepts none.
* **The strict outcome** (`strictOutcome`): the outcome of `outcome`, except that a result that
  ran is kept only when its `program_sha256` is listed as `separate`, or as `data` with a
  source that is not empty; otherwise `unknown`, with the reason. A reported failure stays a
  refutation, and an unreadable or non-corresponding file stays `unknown`, as before.
* `Derived.strictClaims builds d`: the claims of an accepted derivation `d` under the strict
  outcome, from the same keys, references and files.

Proved:

* `strictOutcome_tested`: a strict `tested` is the outcome of `outcome` itself, so its claims
  are those of `claimsFor`, for the same keys, references and file (`strictClaimsFor_tested`),
  and those of `Derived.claims` (`strictClaims_tested`): the strict outcome only removes
  `tested`, it never adds one;
* `strictOutcome_listed`: a strict `tested` has a result that reads and corresponds, with every
  planned input run, whose `program_sha256` is in the list with an accepted structure;
* `strictOutcome_not_proven`, `strictClaims_not_proven`: no strict path gives `proven`.

**Trusted, not solved.** The correspondence between an executable digest and how it was built
is the issuer's statement, as the reviewed references are: nothing here rebuilds the
executable, and a result file that copies a listed digest is not told apart from the runner's
(the trust boundary of `Derive` is unchanged). The claim text is that of `deriveClaims`; the
structure is not written into it, so a strict `tested` claim equals the claim `deriveClaims`
gives. Whether a `data` source names something other than the code's own output is not checked;
only that it is not empty.
-/

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## The build list -/

/-- **How a built executable compares the code with the reference**, as its issuer states it. -/
inductive Comparison where
  /-- The reference and the code are in no common compilation unit, link or library. -/
  | separate
  /-- The code is compared with data made by `source`, not from the code's own output. -/
  | data (source : String)
  deriving DecidableEq, Repr

/-- Whether a structure is accepted for `tested`: `separate`, or `data` with a source. -/
def Comparison.accepted : Comparison → Bool
  | .separate => true
  | .data source => source.any (!·.isWhitespace)

/-- **The issuer's build list**: from the digest of a built executable (a result's
`program_sha256` note) to how it compares. -/
abbrev BuildList := List (String × Comparison)

/-- Why a result that ran is not kept under the build list, or `none` when it is. -/
def buildRefusal (builds : BuildList) (r : Result) : Option String :=
  match r.notes.lookup "program_sha256" with
  | none => some "no program_sha256 note"
  | some d =>
    match builds.lookup d with
    | none => some s!"the program {d} is not in the issuer's build list"
    | some cmp =>
      if cmp.accepted then none
      else some s!"the program {d} is listed as data without a source"

/-! ## The strict outcome -/

variable {input : GenerationInput m need conv}

/-- **The strict outcome of the run `k` from its file**: `outcome`, except that a result that
ran is `unknown` unless its program is listed with an accepted structure. -/
def strictOutcome (builds : BuildList) (k : Keys input) (refs : References) (file : String) :
    Outcome :=
  match outcome k refs file with
  | .ran c =>
    match buildRefusal builds c.result with
    | none => .ran c
    | some why => .unknown s!"not compared apart: {why}"
  | o => o

/-- The strict claims of the run `k` from its file: one for each requirement it speaks to. -/
def strictClaimsFor (builds : BuildList) (k : Keys input) (refs : References) (file : String) :
    List Assurance.Claim :=
  k.asks.map (claimOf (strictOutcome builds k refs file) k.environment)

/-- **The strict claim sets** of an accepted derivation: its keys, references and files, under
the strict outcome. -/
def Derived.strictSets (builds : BuildList) (d : Derived input) :
    List (Keys input × List Assurance.Claim) :=
  (keysOf input d.environments).map fun k =>
    (k, strictClaimsFor builds k d.references (fileFor d.runs k))

/-- **The strict claims** of an accepted derivation, in the order of the runs asked. -/
def Derived.strictClaims (builds : BuildList) (d : Derived input) : List Assurance.Claim :=
  (d.strictSets builds).flatMap (·.2)

/-! ## Theorems -/

variable {builds : BuildList} {k : Keys input} {refs : References} {file : String}

/-- **A strict `tested` is the existing outcome**: when the strict outcome is `tested`, it is
the outcome of `outcome` for the same keys, references and file, which is `tested` too. -/
theorem strictOutcome_tested (h : (strictOutcome builds k refs file).status = .tested) :
    strictOutcome builds k refs file = outcome k refs file ∧
      (outcome k refs file).status = .tested := by
  unfold strictOutcome at h ⊢
  cases ho : outcome k refs file with
  | refuted p s => simp [ho, Outcome.status] at h
  | unknown w => simp [ho, Outcome.status] at h
  | ran c =>
    simp only [ho] at h ⊢
    cases hb : buildRefusal builds c.result with
    | none => simp only [hb] at h ⊢; exact ⟨by trivial, h⟩
    | some w => simp [hb, Outcome.status] at h

/-- **A strict `tested` claim is a `tested` claim of `claimsFor`**, for the same keys,
references and file. -/
theorem strictClaimsFor_tested {c : Assurance.Claim} (hc : c ∈ strictClaimsFor builds k refs file)
    (ht : c.status = .tested) : c ∈ claimsFor k refs file := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  have : (strictOutcome builds k refs file).status = .tested := ht
  rw [(strictOutcome_tested this).1]
  exact List.mem_map.2 ⟨r, hr, rfl⟩

/-- **A strict `tested` is listed**: the file reads and corresponds, every planned input ran,
and its `program_sha256` is in the build list with an accepted structure. -/
theorem strictOutcome_listed (h : (strictOutcome builds k refs file).status = .tested) :
    ∃ r ch, Result.read file = .ok r ∧ Correspond.check k refs r = .ok ch ∧
      r.planned ≤ r.samples ∧
      ∃ d cmp, r.notes.lookup "program_sha256" = some d ∧ builds.lookup d = some cmp ∧
        cmp.accepted = true := by
  unfold strictOutcome at h
  unfold outcome at h
  cases hr : Result.read file with
  | failed f s => simp [hr, Outcome.status] at h
  | unreadable w => simp [hr, Outcome.status] at h
  | ok r =>
    simp only [hr] at h
    cases hch : Correspond.check k refs r with
    | error ms => simp [hch, Outcome.status] at h
    | ok ch =>
      simp only [hch] at h
      have hres : ch.result = r := (Correspond.check_ok hch).2.2.2.2.2.2.2.2.2.2.2.2.1
      subst hres
      cases hb : buildRefusal builds ch.result with
      | some w => simp [hb, Outcome.status] at h
      | none =>
        simp only [hb, Outcome.status] at h
        refine ⟨ch.result, ch, rfl, hch, ?_, ?_⟩
        · by_cases hlt : ch.result.samples < ch.result.planned
          · simp [hlt] at h
          · omega
        · unfold buildRefusal at hb
          cases hd : ch.result.notes.lookup "program_sha256" with
          | none => simp [hd] at hb
          | some d =>
            simp only [hd] at hb
            cases hl : builds.lookup d with
            | none => simp [hl] at hb
            | some cmp =>
              simp only [hl] at hb
              cases ha : cmp.accepted with
              | true => exact ⟨d, cmp, rfl, hl, ha⟩
              | false => simp [ha] at hb

/-- **The strict outcome never gives `proven`.** -/
theorem strictOutcome_not_proven : (strictOutcome builds k refs file).status ≠ .proven :=
  (Outcome.status_ne_proven _).1

/-- **No strict claim is `proven`**, for every `Derived`. -/
theorem strictClaims_not_proven (d : Derived input) :
    ∀ c ∈ d.strictClaims builds, c.status ≠ .proven := by
  intro c hc
  simp only [Derived.strictClaims, Derived.strictSets, List.flatMap_map, List.mem_flatMap] at hc
  obtain ⟨k, -, hc⟩ := hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
  exact strictOutcome_not_proven

/-- **A strict `tested` claim of a derivation is one of its claims**: the strict derivation only
removes `tested`, from the same keys, references and files. -/
theorem strictClaims_tested (d : Derived input) {c : Assurance.Claim}
    (hc : c ∈ d.strictClaims builds) (ht : c.status = .tested) : c ∈ d.claims := by
  simp only [Derived.strictClaims, Derived.strictSets, List.flatMap_map, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  simp only [Derived.claims, Derived.sets, List.flatMap_map, List.mem_flatMap]
  exact ⟨k, hk, strictClaimsFor_tested hc ht⟩

end Evidentc.Realization.Evidence

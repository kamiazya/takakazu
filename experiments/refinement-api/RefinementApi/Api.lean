import IntegerPrng.Contract
import RefinedValues.U32

/-!
# A refined API derived from a contract and its evidence

The model is the xorshift32 step of `experiments/integer-prng` (`IntegerPrng.step`, an
operation list evaluated by `IntegerPrng.evalOps`), with the contract `IntegerPrng.stepContract`
(a nonzero state in, a nonzero state out) and the theorem `IntegerPrng.stepContract_sound` that
discharges it. A refined value is `RefinedValues.Refined` (Lean's `Subtype`) of
`experiments/refined-values`.

An API description is a list of entries (`Entry`). Each entry is one item of the target API, with
the refinement its signature claims:

* `raw`: the step on plain words, `u32 → u32`. It claims nothing.
* `const`: a constant of the refined type, built with the unchecked constructor. This is
  *proof-backed introduction*: it is justified when the predicate holds of the value.
* `checked`: a constructor from an untrusted word, `u32 → Option refined`. This is *boundary
  validation*: it is justified when it is the checked form of the identity on the predicate
  (`Conversions.IsChecked`), which the run-time check of `RefinedValues.Refined.check` is.
* `preserving`: the step on refined values, `refined → refined`, built with the unchecked
  constructor and no run-time check. This is *invariant preservation*: it is justified when the
  contract is sound for the step.

`Entry.Justified` is that meaning. `derive` builds a description from what a model author
supplies: a constant with a proof (`ConstRequest`) and a step with a contract and, if one exists,
a proof that the contract is sound for it (`StepRequest`, `Evidence`). The `preserving` entry is
emitted only from a proof.

* Soundness: every entry of every derived description is justified (`derive_justified`); in
  particular a derived `preserving` entry has a sound contract (`derive_preserving_sound`), and a
  step is given a `preserving` entry exactly when the request carries a proof
  (`derive_preserving_iff`).
* The control: `badOps`, the model with its last shift amount 5 replaced by 0, sends every state
  to 0 (`badStep_eq_zero`; `badStep_one` pins `1 ↦ 0`), so the contract is not sound for it
  (`badStep_not_sound`), no request for it carries a proof (`badStep_evidence`), and neither a
  derived description (`derive_badStep`) nor any justified description
  (`justified_no_badStep`) gives it a `preserving` entry.

What `Justified` amounts to, entry by entry: for `raw` it is `True`; for `checked` it is a
statement about Lean's `checkWord`, which holds for every predicate, and says nothing about a
target; for `const` it is that the predicate holds of the value; for `preserving` it is
`Contract.Sound`. `derive_justified` passes on the proofs that the requests carry and adds none.
`derive_preserving_iff` says when a `preserving` entry exists, and does not tie the operation
list or the contract of that entry to the request's.

`Justified` is a property of one entry, so it does not relate the entries of a list to each
other. A code generator calls the raw step by name from the refined step, which is right only
when both are the same operation list: `Consistent` is that test, every derived description
passes it (`derive_consistent`), and the list `mixed`, whose raw step is `badOps` and whose
refined step is the model, has every entry justified and fails it (`mixed_justified`,
`mixed_not_consistent`). The generator refuses a list that fails the test.

The evidence in a request is a Lean proof term, so a request that claims evidence it does not
have does not elaborate. The name of the theorem that a request carries next to the proof is a
label for the emitted comment; nothing here relates the label to the proof.

Searched before defining: `Evidentc.ContractTarget` maps a predicate to a Rust type name and a
WGSL condition and has no description of an API; `experiments/integer-prng` fills a fixed
template with those names for every operation list, with no evidence as an input;
`experiments/refined-values` has `Refined.check`, `Refined.map` and `Refined.sound_iff_lift`
(reused here) and no API description; `experiments/contract-vacuity` is about contracts that no
input satisfies. No existing description of a target API with refinements was found in Evidentc,
evident-std or the experiments.
-/

namespace RefinementApi

open Evident.Verification IntegerPrng RefinedValues

instance (p : StatePred) : DecidablePred p.holds := by
  cases p
  exact fun x => inferInstanceAs (Decidable (x ≠ 0))

/-- The word a checked constructor of `p` returns: the word itself where `p` holds, or none. -/
def checkWord (p : StatePred) (x : BitVec 32) : Option (BitVec 32) :=
  (Refined.check p.holds x).map Subtype.val

/-- One item of the target API, with the refinement that its signature claims. -/
inductive Entry where
  /-- The step on plain words. -/
  | raw (name : String) (ops : List Op)
  /-- A constant of the refined type of `p`, with the name of the theorem that justifies it. -/
  | const (name : String) (value : BitVec 32) (p : StatePred) (theoremName : String)
  /-- The constructor of the refined type of `p` that checks an untrusted word. -/
  | checked (name : String) (p : StatePred)
  /-- The step from the refined type of `c.requires` to that of `c.ensures`, with no run-time
  check, and the name of the theorem that justifies it. -/
  | preserving (name : String) (c : Contract) (ops : List Op) (theoremName : String)
  deriving Repr

/-- What an entry claims. -/
def Entry.Justified : Entry → Prop
  | .raw _ _ => True
  | .const _ v p _ => p.holds v
  | .checked _ p => Conversions.IsChecked p.holds id (checkWord p)
  | .preserving _ c ops _ => c.Sound (evalOps ops)

/-- Evidence of `P` supplied with a request: a proof with the name of its theorem, or none. -/
inductive Evidence (P : Prop) where
  | proven (theoremName : String) (h : P)
  | absent

/-- A constant with the proof that the predicate holds of it. -/
structure ConstRequest where
  name : String
  value : BitVec 32
  pred : StatePred
  theoremName : String
  holds : pred.holds value

/-- A step with its contract and the evidence that the contract is sound for it. -/
structure StepRequest where
  rawName : String
  checkedName : String
  name : String
  ops : List Op
  contract : Contract
  evidence : Evidence (contract.Sound (evalOps ops))

/-- The refined step of a request: emitted only from a proof. -/
def StepRequest.preserving (s : StepRequest) : List Entry :=
  match s.evidence with
  | .proven t _ => [.preserving s.name s.contract s.ops t]
  | .absent => []

/-- The API description derived from a constant and a step. -/
def derive (k : ConstRequest) (s : StepRequest) : List Entry :=
  [.raw s.rawName s.ops, .const k.name k.value k.pred k.theoremName,
    .checked s.checkedName s.contract.requires] ++ s.preserving

/-- **A checked constructor is always justified**: the run-time check of a predicate of the
contract language is the checked form of the identity on it
(`RefinedValues.Refined.check_isChecked`). -/
theorem checked_justified (name : String) (p : StatePred) : (Entry.checked name p).Justified :=
  Refined.check_isChecked

/-- **Soundness of the derivation**: every entry of a derived description is justified. -/
theorem derive_justified (k : ConstRequest) (s : StepRequest) :
    ∀ e ∈ derive k s, e.Justified := by
  intro e he
  simp only [derive, List.cons_append, List.nil_append, List.mem_cons] at he
  rcases he with rfl | rfl | rfl | he
  · trivial
  · exact k.holds
  · exact checked_justified _ _
  · unfold StepRequest.preserving at he
    split at he
    · next t h _ =>
      rw [List.mem_singleton] at he
      subst he
      exact h
    · cases he

/-- A `preserving` entry of a derived description has a sound contract. -/
theorem derive_preserving_sound (k : ConstRequest) (s : StepRequest) {n t : String}
    {c : Contract} {ops : List Op} (h : Entry.preserving n c ops t ∈ derive k s) :
    c.Sound (evalOps ops) :=
  derive_justified k s _ h

/-- **A step gets a refined signature exactly when its request carries a proof.** -/
theorem derive_preserving_iff (k : ConstRequest) (s : StepRequest) :
    (∃ n c ops t, Entry.preserving n c ops t ∈ derive k s) ↔
      ∃ t h, s.evidence = .proven t h := by
  simp only [derive, List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or]
  unfold StepRequest.preserving
  constructor
  · rintro ⟨n, c, ops, t, h⟩
    split at h
    · next t' h' he => exact ⟨t', h', he⟩
    · cases h
  · rintro ⟨t, h, he⟩
    rw [he]
    exact ⟨_, _, _, _, List.mem_singleton.2 rfl⟩

/-! ## Consistency of a description -/

/-- The operation lists of the raw steps of a description. -/
def rawOps : List Entry → List (List Op)
  | [] => []
  | .raw _ ops :: es => ops :: rawOps es
  | _ :: es => rawOps es

/-- The operation lists of the refined steps of a description. -/
def preservingOps : List Entry → List (List Op)
  | [] => []
  | .preserving _ _ ops _ :: es => ops :: preservingOps es
  | _ :: es => preservingOps es

/-- Every refined step of the description has the operation list of its one raw step. -/
def Consistent (es : List Entry) : Bool :=
  (preservingOps es).all fun ops => rawOps es == [ops]

/-- **Every derived description is consistent**: its refined step, if it has one, is the
operation list of its raw step. -/
theorem derive_consistent (k : ConstRequest) (s : StepRequest) : Consistent (derive k s) = true := by
  unfold derive StepRequest.preserving
  cases s.evidence <;> simp [Consistent, rawOps, preservingOps]

/-! ## The published API -/

/-- The seed `1` is not zero. -/
theorem seed_holds : StatePred.nonzero.holds 1 := by decide

/-- The constant of the published API. -/
def seedRequest : ConstRequest := ⟨"XORSHIFT32_SEED", 1, .nonzero, "RefinementApi.seed_holds", seed_holds⟩

/-- The step of the published API: the model and the contract of `experiments/integer-prng`, with
its theorem as the evidence. -/
def stepRequest : StepRequest :=
  ⟨"xorshift32_step", "xorshift32_state", "xorshift32_next", xorshift32, stepContract,
    .proven "IntegerPrng.stepContract_sound" stepContract_sound⟩

/-- The published API description. -/
def api : List Entry := derive seedRequest stepRequest

/-- The published description, entry by entry: the raw step, the constant, the checked
constructor and the refined step. -/
theorem api_eq : api =
    [.raw "xorshift32_step" xorshift32,
     .const "XORSHIFT32_SEED" 1 .nonzero "RefinementApi.seed_holds",
     .checked "xorshift32_state" .nonzero,
     .preserving "xorshift32_next" stepContract xorshift32 "IntegerPrng.stepContract_sound"] :=
  rfl

/-- Every entry of the published description is justified. -/
theorem api_justified : ∀ e ∈ api, e.Justified := derive_justified _ _

/-! ## The meaning of the entries on refined values -/

/-- The refined step: `IntegerPrng.step` lifted to nonzero states by its contract. -/
def next : Refined NonZero → Refined NonZero := Refined.map step stepContract_sound

/-- The representation of the refined step is the step: no run-time check. -/
theorem next_val (r : Refined NonZero) : (next r).val = step r.val := rfl

/-- The checked constructor rejects `0` and returns every other word unchanged. -/
theorem checkWord_nonzero (x : BitVec 32) :
    checkWord .nonzero x = if x = 0 then none else some x := by
  unfold checkWord
  split
  · next h =>
    rw [(Refined.check_eq_none_iff (P := StatePred.nonzero.holds) x).2 (fun hx => hx h)]
    rfl
  · next h => rw [Refined.check_complete (P := StatePred.nonzero.holds) h]; rfl

/-- The rejected input and an accepted one, as values. -/
theorem checkWord_examples :
    checkWord .nonzero 0 = none ∧ checkWord .nonzero 1 = some 1 ∧
      checkWord .nonzero 0xFFFFFFFF = some 0xFFFFFFFF := by
  decide

/-! ## The control: a step that does not preserve the refinement -/

/-- The model with its last shift amount `5` replaced by `0`. -/
def badOps : List Op := [.xorShl 13, .xorShr 17, .xorShl 0]

/-- The step of `badOps`. -/
def badStep (x : BitVec 32) : BitVec 32 := evalOps badOps x

/-- `x ^ (x << 0)` is `0`, so the changed step sends every state to `0`. -/
theorem badStep_eq_zero (x : BitVec 32) : badStep x = 0 := by
  show Op.eval (.xorShl 0) _ = 0
  simp [Op.eval]

/-- The counterexample: the nonzero state `1` goes to `0`, where the model gives `270369`. -/
theorem badStep_one : (1 : BitVec 32) ≠ 0 ∧ badStep 1 = 0 ∧ step 1 = 270369 := by
  decide

/-- **The contract is not sound for the changed step.** -/
theorem badStep_not_sound : ¬ stepContract.Sound badStep :=
  fun h => h 1 badStep_one.1 badStep_one.2.1

/-- A request for the changed step with the contract carries no proof. -/
theorem badStep_evidence (s : StepRequest) (ho : s.ops = badOps) (hc : s.contract = stepContract) :
    s.evidence = .absent := by
  obtain ⟨_, _, _, ops, c, e⟩ := s
  subst ho hc
  cases e with
  | proven t h => exact absurd h badStep_not_sound
  | absent => rfl

/-- **The changed step gets no refined signature**: the description derived from any request for
it is the raw step, the constant and the checked constructor. -/
theorem derive_badStep (k : ConstRequest) (s : StepRequest) (ho : s.ops = badOps)
    (hc : s.contract = stepContract) :
    derive k s = [.raw s.rawName s.ops, .const k.name k.value k.pred k.theoremName,
      .checked s.checkedName s.contract.requires] := by
  unfold derive StepRequest.preserving
  rw [badStep_evidence s ho hc]
  rfl

/-- No justified description, derived or not, gives the changed step a refined signature. -/
theorem justified_no_badStep (es : List Entry) (h : ∀ e ∈ es, e.Justified) (n t : String) :
    Entry.preserving n stepContract badOps t ∉ es :=
  fun hm => badStep_not_sound (h _ hm)

/-- The request for the changed step: the same names and contract, and no evidence. -/
def badRequest : StepRequest :=
  ⟨"xorshift32_step", "xorshift32_state", "xorshift32_next", badOps, stepContract, .absent⟩

/-- The description derived for the changed step, entry by entry. -/
theorem badApi_eq : derive seedRequest badRequest =
    [.raw "xorshift32_step" badOps,
     .const "XORSHIFT32_SEED" 1 .nonzero "RefinementApi.seed_holds",
     .checked "xorshift32_state" .nonzero] :=
  rfl

/-! ## Justified entries that do not fit together -/

/-- A description that `derive` does not produce: the raw step of `badOps` next to the refined
step of the model. -/
def mixed : List Entry :=
  [.raw "xorshift32_step" badOps,
   .const "XORSHIFT32_SEED" 1 .nonzero "RefinementApi.seed_holds",
   .checked "xorshift32_state" .nonzero,
   .preserving "xorshift32_next" stepContract xorshift32 "IntegerPrng.stepContract_sound"]

/-- Every entry of `mixed` is justified: justification is a property of one entry. -/
theorem mixed_justified : ∀ e ∈ mixed, e.Justified := by
  intro e he
  simp only [mixed, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · trivial
  · exact seed_holds
  · exact checked_justified _ _
  · exact stepContract_sound

/-- `mixed` is not consistent: its refined step is not the operation list of its raw step. -/
theorem mixed_not_consistent : Consistent mixed = false := by decide

end RefinementApi

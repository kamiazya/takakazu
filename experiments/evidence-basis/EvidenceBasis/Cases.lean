-- SPDX-License-Identifier: MIT OR Apache-2.0
import EvidenceBasis.Basis
import Evidentc.Realization.Examples

/-!
# The cases of the preregistration

One realization method, `M`: the Rust function that `Plan.code?` generates for the plan
`planSmall` (realization `direct`, `x * 7 / 10`, exact below `65536`) under the name `scale`.
Its evidence varies (E0 to E4 and two combinations) and is judged by `selectWith` under three
profiles. The kernel does not evaluate the printer (`Template.fill` is `partial`), so every
outcome that depends on a subject is evaluated by `#guard`; the statements that hold for every
code are the theorems of `EvidenceBasis.Basis` and the ones below.
-/

namespace EvidenceBasis.Cases

open Evidentc Evidentc.Realization Evidentc.Realization.Examples Evident.Computation
  Evident.Verification

/-! ## The generated functions -/

/-- The Rust function of a generation step, or an empty function when it was refused. -/
def codeOf : Except Refusal Code → Rust.U32FnDef
  | .ok (.rust f) => f
  | _ => { name := "", params := [], body := [], result := .lit 0 }

/-- The method's code: `direct`, generated under the name `scale`. -/
def directFn : Rust.U32FnDef := codeOf (Plan.code? planSmall directLowering "scale")

/-- The same realization generated under another name: a changed implementation. -/
def directFn2 : Rust.U32FnDef := codeOf (Plan.code? planSmall directLowering "scale2")

/-- Another realization, `split`, for the same need. -/
def splitFn : Rust.U32FnDef := codeOf (Plan.code? planSmallSplit splitLowering "scale")

theorem directFn_code : Plan.code? planSmall directLowering "scale" = .ok (.rust directFn) := rfl

theorem directFn2_code : Plan.code? planSmall directLowering "scale2" = .ok (.rust directFn2) :=
  rfl

theorem splitFn_code : Plan.code? planSmallSplit splitLowering "scale" = .ok (.rust splitFn) :=
  rfl

-- The texts, as the printer gives them.
#guard directFn.print == directRust
#guard splitFn.print == splitRust
#guard directFn2.print ==
  "pub fn scale2(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"
#guard directFn.print != directFn2.print

/-! ## Proofs about the generated functions, from `Fit.meets` -/

/-- **E4.** The generated function of `direct` returns the model's value on every word below
`65536`: `Lowering.meets`, that is `Fit.meets` of the plan, used as it is, through the frontend's
`Model.toRust_eval`. -/
theorem direct_spec : Spec scale directFn 0 65535 := by
  intro x _ hx
  obtain ⟨_, hc, hf⟩ := Plan.code?_checked directFn_code
  exact ⟨_, Frontend.Model.toRust_eval "scale" hc hf [x] rfl,
    Lowering.meets planSmall directLowering x (show x.toNat < 65536 by omega)⟩

/-- The same for the function generated under the name `scale2`. -/
theorem direct2_spec : Spec scale directFn2 0 65535 := by
  intro x _ hx
  obtain ⟨_, hc, hf⟩ := Plan.code?_checked directFn2_code
  exact ⟨_, Frontend.Model.toRust_eval "scale2" hc hf [x] rfl,
    Lowering.meets planSmall directLowering x (show x.toNat < 65536 by omega)⟩

/-- The same for the function of `split`. -/
theorem split_spec : Spec scale splitFn 0 65535 := by
  intro x _ hx
  obtain ⟨_, hc, hf⟩ := Plan.code?_checked splitFn_code
  exact ⟨_, Frontend.Model.toRust_eval "scale" hc hf [x] rfl,
    Lowering.meets planSmallSplit splitLowering x (show x.toNat < 65536 by omega)⟩

/-- **E3.** Under the registered assumption that every input is below `65536`, the function is
exact on every word. -/
theorem direct_spec_assuming :
    (∀ a ∈ [Assumed.inputsBelow65536], a.Holds) → Spec scale directFn 0 4294967295 :=
  fun h x _ _ =>
    direct_spec x (Nat.zero_le _)
      (Nat.le_of_lt_succ ((h _ (List.mem_singleton_self _) : ∀ y : BitVec 32, y.toNat < 65536) x))

/-- **What E3 states without its assumption is false**: at the largest word the product wraps,
and the function does not return the model's value. -/
theorem direct_not_spec_full : ¬ Spec scale directFn 0 4294967295 := by
  intro h
  obtain ⟨w, hw, hv⟩ := h 4294967295#32 (by decide) (by decide)
  have e : directFn.eval [4294967295#32] = some 429496728#32 := by decide
  rw [e] at hw
  cases hw
  exact absurd hv (by decide)

/-! ## The method, its evidence, the profiles -/

/-- The id of the realization's claim. -/
def id : String := direct.claim

/-- The method: the candidate's name, its code and its static count of divisions. It holds no
evidence. -/
def M : Method := { name := "direct", code := directFn, values := [(Example.divisions, 1)] }

/-- The other candidate of the two-candidate table, with three divisions. -/
def S : Method := { name := "split", code := splitFn, values := [(Example.divisions, 3)] }

/-- The changed implementation: the same name, another code. -/
def M2 : Method := { M with code := directFn2 }

/-- The subject that a run of the text of `direct` states, as written by the run. -/
def ranDirect : String := subject .rust directRust

#guard ranDirect == own directFn

/-- E1: five points of `[0, 65535]`. -/
def e1Record : Sampled :=
  { subject := ranDirect, lo := 0, hi := 65535, points := [0, 1, 9, 10, 65535], count := 5 }

/-- E2: every input of `[0, 65535]`. -/
def e2Record : Exhaustive := { subject := ranDirect, lo := 0, hi := 65535, count := 65536 }

def e1 : Basis scale directFn := .sampled e1Record
def e2 : Basis scale directFn := .exhaustive e2Record
def e3 : Basis scale directFn := .proofAssuming 0 4294967295 [.inputsBelow65536] direct_spec_assuming
def e4 : Basis scale directFn := .proof 0 65535 direct_spec

/-- The evidence variants, in the order of the table: E0, E1, E2, E3, E4, E2+E4, E1+E4. -/
def variants : List (List (Basis scale directFn)) :=
  [[], [e1], [e2], [e3], [e4], [e2, e4], [e1, e4]]

/-- The inputs from `lo` to `hi` of the parameter `x`. -/
def over (lo hi : Int) : Assurance.Domain := ⟨[("x", ⟨lo, hi⟩)]⟩

/-- The requirement of `Pp`. -/
def ppReq : Assurance.Requirement := { claim := id, required := .proven, domain := some (over 0 65535) }

/-- `Pp`: the realization's claim, proven over `[0, 65535]`, about each candidate's own code. -/
def Pp : Assurance.Profile := [ppReq]

/-- `Pt`: tested over `[0, 65535]`. -/
def Pt : Assurance.Profile := [{ claim := id, required := .tested, domain := some (over 0 65535) }]

/-- `Px`: tested at the input `10`. -/
def Px : Assurance.Profile := [{ claim := id, required := .tested, domain := some (over 10 10) }]

def profiles : List Assurance.Profile := [Pp, Pt, Px]

/-- The quality requirement: fewest divisions. -/
def q : Quality.Requirement := { hard := [], objectives := [Example.divisions] }

/-- The candidate of a method with bases for its own code, under the id `id`. -/
def cand (me : Method) (bs : List (Basis scale me.code)) : Selection.Candidate :=
  me.candidate id bs

/-- The name chosen, or `none`. -/
def chosenName : Selection.Decision → Option String
  | .chosen n _ => some n
  | _ => none

/-! ## P7: the table, `M` alone -/

/-- Whether `M` is chosen, for each variant (row) and profile `Pp`, `Pt`, `Px` (column). -/
def table : List (List Bool) :=
  variants.map fun bs => profiles.map fun p =>
    chosenName (selectWith p q [cand M bs]).decision == some "direct"

#guard table ==
  [[false, false, false],   -- E0
   [false, false, true],    -- E1, sampled
   [false, true, true],     -- E2, exhaustive
   [false, false, false],   -- E3, proof under an assumption
   [true, true, true],      -- E4, proof
   [false, true, true],     -- E2 + E4
   [true, true, true]]      -- E1 + E4

/-- With the other candidate `split`, proven over `[0, 65535]`: the name chosen. `direct` has
fewer divisions, so it is chosen whenever it is admitted; otherwise `split`, when it is. -/
def table2 : List (List (Option String)) :=
  variants.map fun bs => profiles.map fun p =>
    chosenName (selectWith p q
      [cand M bs, cand S [.proof 0 65535 split_spec]]).decision

#guard table2 ==
  [[some "split", some "split", some "split"],
   [some "split", some "split", some "direct"],
   [some "split", some "direct", some "direct"],
   [some "split", some "split", some "split"],
   [some "direct", some "direct", some "direct"],
   [some "split", some "direct", some "direct"],
   [some "direct", some "direct", some "direct"]]

/-! ## P1: the claims of measurements, and the record of E2 + E4 under `Pp` -/

#guard (e1.claims id).all (·.status == .tested) && (e1.claims id).length == 5
#guard (e2.claims id).all (·.status == .tested) && (e2.claims id).length == 1
#guard (e4.claims id).all (·.status == .proven)
#guard (e3.claims id).map (·.assumptions) == [["inputs_below_65536"]]

-- P4, the same-range reading: E2 and E4 are two records with one id, one subject and one
-- range, so the weaker decides and `Pp` is unmet.
#guard (selectWith Pp q [cand M [e2, e4]]).excluded ==
  [("direct", [.unmetAssurance [Selection.retarget (own directFn) ppReq]])]

/-! ## P2 and P3: allowed assumptions, by `checkAllowing` (`selectWith` allows none) -/

/-- The requirement of `Pp` as it is asked of `M`. -/
def asked : Assurance.Requirement := Selection.retarget (own directFn) ppReq

#guard Assurance.checkAllowing (e3.claims id) [allowing [] asked] != []
#guard Assurance.checkAllowing (e3.claims id) [allowing [.wrappingMulIsMod] asked] != []
#guard Assurance.checkAllowing (e3.claims id) [allowing [.inputsBelow65536] asked] == []
#guard Assurance.check (e3.claims id) [asked] != .met

/-- **Allowing does not strengthen.** E3 is a basis, its claim is `proven`, and the statement
it is a proof of is false without its assumption, which is false as well. -/
theorem e3_not_unconditional :
    e3.status = .proven ∧ ¬ Spec scale directFn 0 4294967295 ∧
      ¬ Assumed.inputsBelow65536.Holds :=
  ⟨rfl, direct_not_spec_full, Assumed.not_inputsBelow65536⟩

/-- E3 under `selectWith`: never chosen, under any profile that has a requirement. -/
theorem e3_not_chosen {p : Assurance.Profile} {q' : Quality.Requirement}
    {ks : List Selection.Candidate} (hk : cand M [e3] ∈ ks) {r : Assurance.Requirement}
    (hr : r ∈ p) :
    (∀ d, (selectWith p q' ks).decision ≠ .chosen M.name d) ∧
      ∀ names, (selectWith p q' ks).decision ≠ .tieBroken M.name names :=
  assuming_not_chosen hk (fun b hb => ⟨0, 4294967295, [.inputsBelow65536],
    direct_spec_assuming, by simp, List.mem_singleton.1 hb⟩) hr

-- The empty profile asks nothing: every candidate passes, E0 and E3 included.
#guard chosenName (selectWith [] q [cand M [e3]]).decision == some "direct"
#guard chosenName (selectWith [] q [cand M []]).decision == some "direct"

/-- The danger of a name alone: a claim that is not built from the registry, and whose
assumption `inputs_below_65536` stands for another proposition, is accepted when the
registered assumption of that name is allowed. The assurance model compares names. -/
def rawNamed : Assurance.Claim :=
  { id, status := .proven, evidence := "written by hand", scope := "", premises := [],
    assumptions := ["inputs_below_65536"], subject := some (own directFn),
    domain := some (over 0 4294967295) }

#guard Assurance.checkAllowing [rawNamed] [allowing [.inputsBelow65536] asked] == []

/-! ## P5: evidence for another implementation -/

/-- A record of a run of the text of `split`. -/
def splitRecord : Exhaustive :=
  { subject := subject .rust splitRust, lo := 0, hi := 65535, count := 65536 }

#guard ((Basis.exhaustive splitRecord : Basis scale directFn).claims id).isEmpty
#guard ((Basis.exhaustive splitRecord : Basis scale splitFn).claims id).length == 1
#guard chosenName (selectWith Pt q [cand M [.exhaustive splitRecord]]).decision == none

/-- NC5: a raw claim with `M`'s subject, written by hand. -/
def rawTested : Assurance.Claim :=
  { rawNamed with status := .tested, assumptions := [], domain := some (over 0 65535) }

-- NC5: it is accepted: the binding holds for claims that the adapter builds.
#guard chosenName (selectWith Pt q [{ cand M [] with claims := [rawTested] }]).decision ==
  some "direct"

/-! ## P6: a changed implementation -/

#guard ((Basis.exhaustive e2Record : Basis scale directFn2).claims id).isEmpty
#guard chosenName (selectWith Pt q [cand M2 [.exhaustive e2Record]]).decision == none
#guard chosenName (selectWith Pp q
  [{ cand M2 [] with claims := (cand M [e4]).claims }]).decision == none
#guard chosenName (selectWith Pt q
  [{ cand M2 [] with claims := (cand M [e2]).claims }]).decision == none

/-- NC6: a record of a run of the new text, and a proof about the new code, admit `M2`. -/
def e2Record2 : Exhaustive :=
  { subject := subject .rust "pub fn scale2(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}",
    lo := 0, hi := 65535, count := 65536 }

#guard e2Record2.subject == own directFn2
#guard chosenName (selectWith Pt q [cand M2 [.exhaustive e2Record2]]).decision ==
  some "direct"
#guard chosenName (selectWith Pp q [cand M2 [.proof 0 65535 direct2_spec]]).decision ==
  some "direct"

end EvidenceBasis.Cases

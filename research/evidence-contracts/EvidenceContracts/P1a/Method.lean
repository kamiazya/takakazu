import EvidenceContracts.Core

/-!
# P1-a: the verification method as an axis of its own

The method refines P0's `Kind`. P0's `Kind` is not changed: `Method.toKind` maps every method onto it.

- The method says how the evidence was obtained.
- The status (the product's `Assurance.Status`) is computed from the method and the outcome
  (`Method.status`). It is never written by hand in design S.
- A requirement's method part is a `MethodAsk`. `MethodAsk.closed` decides it by a finite
  computation over `Tag.all`.
- The reserved names `method:`, `param:` and `range:` are computed from the evidence and the use
  (`runTokens`, `rangeToken`), never written by the user (`userEnvOk`).

Pre-registration: `PREREG-P1.md` §1 with `PREREG-P1-AMEND.md` §1.
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

/-- How the evidence was obtained. -/
inductive Method where
  /-- A Lean theorem; the term is held in `Evid.sound`. -/
  | proof (thm : String)
  /-- `decide +kernel` over a finite set: a proof over that set only. -/
  | kernelEnumeration (thm : String)
  /-- A compiled or native enumeration. Never `proven`. -/
  | exhaustiveRun (evaluator : String)
  /-- Hand-picked points, one record per point. -/
  | examples
  /-- A stated distribution and number of draws. -/
  | sampled (dist : String) (count : Nat)
  /-- A stated generator and number of cases. -/
  | propertyBased (gen : String) (count : Nat)
  deriving DecidableEq, Repr

/-- The method without its parameters. `kernelEnumeration` has the tag of a proof. -/
inductive Tag where
  | proof
  | exhaustiveRun
  | examples
  | sampled
  | propertyBased
  deriving DecidableEq, Repr

def Tag.all : List Tag := [.proof, .exhaustiveRun, .examples, .sampled, .propertyBased]

theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by cases t <;> decide

def Tag.text : Tag → String
  | .proof => "proof"
  | .exhaustiveRun => "exhaustiveRun"
  | .examples => "examples"
  | .sampled => "sampled"
  | .propertyBased => "propertyBased"

/-- `Tag.le s t`: `t` is at least as strong as `s`. The order is
proof ≥ exhaustiveRun ≥ examples, exhaustiveRun ≥ sampled and exhaustiveRun ≥ propertyBased. -/
def Tag.le : Tag → Tag → Bool
  | _, .proof => true
  | .proof, _ => false
  | _, .exhaustiveRun => true
  | s, t => s == t

theorem Tag.le_refl (t : Tag) : Tag.le t t = true := by cases t <;> decide

theorem Tag.le_trans {s t u : Tag} (h1 : Tag.le s t = true) (h2 : Tag.le t u = true) :
    Tag.le s u = true := by
  revert h1 h2
  cases s <;> cases t <;> cases u <;> decide

/-- `sampled` and `propertyBased` are incomparable. -/
theorem Tag.sampled_propertyBased :
    Tag.le .sampled .propertyBased = false ∧ Tag.le .propertyBased .sampled = false := by decide

def Method.tag : Method → Tag
  | .proof _ | .kernelEnumeration _ => .proof
  | .exhaustiveRun _ => .exhaustiveRun
  | .examples => .examples
  | .sampled .. => .sampled
  | .propertyBased .. => .propertyBased

/-- P0's `Kind` of a method. No method maps to `.estimate`: an estimate is not a verification. -/
def Method.toKind : Method → Kind
  | .proof _ | .kernelEnumeration _ => .proof
  | .exhaustiveRun _ => .exhaustiveRun
  | .examples | .sampled .. | .propertyBased .. => .sampledRun

def Method.isRun : Method → Bool
  | .proof _ | .kernelEnumeration _ => false
  | _ => true

/-- The methods whose result holds for the range as written only, never for a narrower one. -/
def Method.exactRange : Method → Bool
  | .examples | .sampled .. | .propertyBased .. => true
  | _ => false

theorem Method.toKind_proof_iff (μ : Method) : μ.toKind = .proof ↔ μ.tag = .proof := by
  cases μ <;> simp [Method.toKind, Method.tag]

theorem Method.toKind_ne_estimate (μ : Method) : μ.toKind ≠ .estimate := by
  cases μ <;> simp [Method.toKind]

theorem Method.isRun_iff (μ : Method) : μ.isRun = true ↔ μ.tag ≠ .proof := by
  cases μ <;> simp [Method.isRun, Method.tag]

/-- What a check of the method observed. -/
inductive Outcome where
  | pass
  | counterexample (witness : List Int)
  deriving DecidableEq, Repr

/-- The status a record of method `μ` and outcome `o` has. It is computed: a proof-tag pass is
`proven`, a run's pass is `tested`, any counterexample is `refuted`. -/
def Method.status (μ : Method) : Outcome → Assurance.Status
  | .pass => cond μ.isRun .tested .proven
  | .counterexample _ => .refuted

/-- The computed status is `proven` only for a proof tag. -/
theorem Method.proven_kind (μ : Method) (o : Outcome) (h : μ.status o = .proven) :
    μ.toKind = .proof := by
  cases o with
  | counterexample w => simp [Method.status] at h
  | pass => cases μ <;> simp_all [Method.status, Method.isRun, Method.toKind]

/-! ## The method part of a requirement -/

structure ParamAsk where
  minCount : Nat := 0
  /-- Accepted distributions for `sampled`. Empty: none accepted. -/
  dists : List String := []
  /-- Accepted generators for `propertyBased`. Empty: none accepted. -/
  gens : List String := []

def ParamAsk.ok (p : ParamAsk) : Method → Bool
  | .sampled d n => decide (p.minCount ≤ n) && p.dists.contains d
  | .propertyBased g n => decide (p.minCount ≤ n) && p.gens.contains g
  | _ => true

structure MethodAsk where
  accept : Tag → Bool
  upward : Bool := true
  params : ParamAsk := {}

/-- The ask accepts `μ`: its tag is accepted, or (with `upward`) some accepted tag is below it; and
its parameters pass. -/
def MethodAsk.closed (a : MethodAsk) (μ : Method) : Bool :=
  (a.accept μ.tag || (a.upward && Tag.all.any fun t => a.accept t && Tag.le t μ.tag)) &&
    a.params.ok μ

/-- With `upward`, `closed` is monotone along `Tag.le` on the tag part. -/
theorem MethodAsk.closed_mono {a : MethodAsk} {μ ν : Method} (hu : a.upward = true)
    (hle : Tag.le μ.tag ν.tag = true) (hok : a.params.ok ν = true) (h : a.closed μ = true) :
    a.closed ν = true := by
  unfold MethodAsk.closed at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨?_, hok⟩
  rw [Bool.or_eq_true]
  right
  rw [hu, Bool.true_and, List.any_eq_true]
  rw [Bool.or_eq_true] at h
  rcases h.1 with hacc | hup
  · exact ⟨μ.tag, Tag.mem_all _, by simp [hacc, hle]⟩
  · rw [Bool.and_eq_true, List.any_eq_true] at hup
    obtain ⟨t, ht, htt⟩ := hup.2
    rw [Bool.and_eq_true] at htt
    exact ⟨t, ht, by simp [htt.1, Tag.le_trans htt.2 hle]⟩

/-! ## Tokens: computed, never written -/

def reserved (n : String) : Bool :=
  n.startsWith "method:" || n.startsWith "param:" || n.startsWith "range:"

/-- The tokens a run carries: `method:<tag>`, and `param:<dist>/<n>` or `param:<gen>/<n>`. -/
def runTokens : Method → List String
  | .exhaustiveRun _ => ["method:" ++ Tag.exhaustiveRun.text]
  | .examples => ["method:" ++ Tag.examples.text]
  | .sampled d n => ["method:" ++ Tag.sampled.text, "param:" ++ d ++ "/" ++ toString n]
  | .propertyBased g n => ["method:" ++ Tag.propertyBased.text, "param:" ++ g ++ "/" ++ toString n]
  | _ => []

theorem runTokens_of_proof {μ : Method} (h : μ.tag = .proof) :
    runTokens μ = [] ∧ μ.exactRange = false := by
  cases μ <;> simp_all [Method.tag, runTokens, Method.exactRange]

def insertByName (p : String × Assurance.Interval) :
    List (String × Assurance.Interval) → List (String × Assurance.Interval)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertByName p qs

def sortByName : List (String × Assurance.Interval) → List (String × Assurance.Interval)
  | [] => []
  | p :: ps => insertByName p (sortByName ps)

/-- The canonical key of a range: constraints sorted by variable name, bounds in decimal. -/
def rangeToken (params : List String) (range : List Assurance.Interval) : String :=
  "range:" ++ String.intercalate ";"
    ((sortByName (params.zip range)).map fun p =>
      p.1 ++ "=" ++ toString p.2.lo ++ ".." ++ toString p.2.hi)

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- A user's requirement names no reserved token. -/
def userEnvOk (r : EContract m I) : Bool := r.env.all fun n => !reserved n

end EvidenceContracts.P1

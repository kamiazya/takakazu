import EvidenceContracts.P1a.N
import EvidenceContracts.Controls

/-!
# P1-a fixtures: records of S and N built from P0's fixtures

- `mE` builds an S record: the claim is computed from the contract, the method and the outcome.
- `nE` builds an N record: the issuer writes the status.
- `rawR` builds plain data (`MRec`), for the mutants of an invariant.

The scale fixtures reuse P0's `ct`, handles and proofs (`Fixtures.lean`, `Controls.lean`). The
fixture of Q11b is RE's `e2a_kernel_points` data (`RealizationEvidence/F32.lean`).
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- The claim that records a contract under an id and a status. -/
def claimG (c : EContract m I) (id : String) (st : Assurance.Status) : Assurance.Claim :=
  { id, status := st, evidence := "", scope := "", premises := [], assumptions := c.env,
    subject := some c.handle.subject, domain := some (rangeOf c.params c.range) }

/-- An S record. -/
def mE (c : EContract m I) (μ : Method) (hwf : c.WF) (o : Outcome := .pass)
    (hs : μ.toKind = .proof → c.Holds := by exact fun h => absurd h (by decide))
    (hrun : μ.isRun = true → ∃ n ∈ c.env, n.startsWith "env:" = true := by decide +kernel)
    (hrt : μ.exactRange = true → rangeToken c.params c.range ∈ c.env := by decide +kernel)
    (hcx : ∀ w, o = .counterexample w →
      c.range = w.map fun v => (⟨v, v⟩ : Assurance.Interval) := by intro w h; cases h <;> rfl)
    (hpp : μ.tag = .proof → o = .pass := by decide) : MEvid m I where
  contract := c
  kind := μ.toKind
  claim := claimG c (idOf c μ.tag) (μ.status o)
  wf := hwf
  subject_eq := rfl
  domain_eq := rfl
  env_eq := rfl
  proven_kind := fun h => μ.proven_kind o h
  estimate_unknown := fun h => absurd h μ.toKind_ne_estimate
  sound := hs
  method := μ
  outcome := o
  kind_eq := rfl
  status_eq := rfl
  id_eq := rfl
  run_env := hrun
  range_tok := hrt
  cx_range := hcx
  proof_pass := hpp

/-- An N record: the status `st` is the issuer's. -/
def nE (c : EContract m I) (μ : Method) (st : Assurance.Status) (hwf : c.WF)
    (o : Outcome := .pass)
    (hpk : st = .proven → μ.toKind = .proof := by decide)
    (hs : μ.toKind = .proof → c.Holds := by exact fun h => absurd h (by decide))
    (htok : ∀ t : Tag, ("method:" ++ t.text) ∈ c.env ↔ (μ.isRun = true ∧ μ.tag = t) := by
      intro t; cases t <;> decide +kernel)
    (hpar : μ.isRun = true → ∀ n ∈ runTokens μ, n ∈ c.env := by decide +kernel)
    (hrt : μ.exactRange = true → rangeToken c.params c.range ∈ c.env := by decide +kernel)
    (hrun : μ.isRun = true → ∃ n ∈ c.env, n.startsWith "env:" = true := by decide +kernel) :
    NEvid m I where
  contract := c
  kind := μ.toKind
  claim := claimG c (cidR c.key) st
  wf := hwf
  subject_eq := rfl
  domain_eq := rfl
  env_eq := rfl
  proven_kind := hpk
  estimate_unknown := fun h => absurd h μ.toKind_ne_estimate
  sound := hs
  method := μ
  outcome := o
  kind_eq := rfl
  tok_iff := htok
  params_tok := hpar
  range_tok := hrt
  run_env := hrun
  id_eqN := rfl

/-- Plain data: an id, a status, a kind and a method written freely. -/
def rawR (c : EContract m I) (k : Kind) (id : String) (st : Assurance.Status) (μ : Method)
    (o : Outcome := .pass) : MRec m I :=
  ⟨c, k, claimG c id st, μ, o⟩

/-! ## Names and asks -/

def evalr : String := "lean-compiled"
def exh : Method := .exhaustiveRun evalr
def smp : Method := .sampled "uniform" 1000

/-- The user's environment: one named environment and the evaluator. -/
def uEnv : List String := ["env:a", toolCompiled]
/-- An exhaustive run's environment. -/
def envE : List String := ["env:a", toolCompiled, "method:exhaustiveRun"]
/-- The same in another environment (E7′). -/
def envEb : List String := ["env:b", toolCompiled, "method:exhaustiveRun"]
/-- A sampled run's environment over `[lo, hi]`. -/
def envS (lo hi : Int) : List String :=
  ["env:a", toolCompiled, "method:sampled", "param:uniform/1000", rangeToken ["x"] [⟨lo, hi⟩]]

/-- Exhaustive runs only, no closure. -/
def aExhOnly : MethodAsk := { accept := fun t => t == .exhaustiveRun, upward := false }
/-- At least an exhaustive run. -/
def aExh : MethodAsk := { accept := fun t => t == .exhaustiveRun }
/-- Sampled runs with the uniform distribution (and anything stronger). -/
def aSmp : MethodAsk := { accept := fun t => t == .sampled, params := { dists := ["uniform"] } }
/-- Sampled runs only, no closure. -/
def aSmpOnly : MethodAsk :=
  { accept := fun t => t == .sampled, upward := false, params := { dists := ["uniform"] } }

/-! ## Scale records -/

theorem env_head (lo hi : Int) : "env:a" ∈ envS lo hi := List.mem_cons_self ..

theorem envA_named : "env:a".startsWith "env:" = true := by decide +kernel

theorem range_last (lo hi : Int) : rangeToken ["x"] [⟨lo, hi⟩] ∈ envS lo hi := by simp [envS]

/-- An exhaustive pass of `fixed` on `[lo, hi]`; the environment's obligations are checked on the
closed list. -/
def exE (lo hi : Int) (env : List String := envE) (acc : Accuracy := .within 2)
    (ed : ErrorDef := .model)
    (hrun : ∃ n ∈ env, n.startsWith "env:" = true := by decide +kernel) : MEvid scale W :=
  mE (ct hFixed acc lo hi env (ed := ed)) exh wfW (hrun := fun _ => hrun)
    (hrt := fun h => absurd h (by decide))

/-- A sampled pass of `fixed`, `within 2` on `[lo, hi]`. -/
def smE (lo hi : Int) : MEvid scale W :=
  mE (ct hFixed (.within 2) lo hi (envS lo hi)) smp wfW
    (hrun := fun _ => ⟨"env:a", env_head lo hi, envA_named⟩) (hrt := fun _ => range_last lo hi)

/-- A sampled counterexample of `fixed`, `within 2`, at `p` (P0's KREF point is 93624). -/
def cxE (p : Int) : MEvid scale W :=
  mE (ct hFixed (.within 2) p p (envS p p)) smp wfW (o := .counterexample [p])
    (hrun := fun _ => ⟨"env:a", env_head p p, envA_named⟩) (hrt := fun _ => range_last p p)
    (hpp := fun h => absurd h (by decide))

/-- A proof of `fixed`, `within 2` on `[0, 65535]`. -/
def pfE : MEvid scale W :=
  mE (ct hFixed (.within 2) 0 65535) (.proof "fixed.realizes") wfW
    (hs := fun _ => fixed_holds (by decide))

/-- P0's R1 data as an S proof record: `split`, `within 2`, every word. -/
def r1E : MEvid scale W :=
  mE (ct hSplit (.within 2) 0 maxW) (.proof "split.realizes") wfW
    (hs := fun _ => split_holds _ rfl _ _)

/-- The ask over `[lo, hi]` of `fixed` with the user's environment. -/
def rq (lo hi : Int) (acc : Accuracy := .within 2) (env : List String := uEnv) :
    EContract scale W :=
  ct hFixed acc lo hi env

/-! ## N records over the same contracts -/

/-- An exhaustive record of `fixed` on `[lo, hi]` in N, with the issuer's status `st` and outcome. -/
def exN (lo hi : Int) (env : List String := envE) (st : Assurance.Status := .tested)
    (o : Outcome := .pass)
    (htok : ∀ t : Tag, ("method:" ++ t.text) ∈ env ↔ (exh.isRun = true ∧ exh.tag = t) := by
      intro t; cases t <;> decide +kernel)
    (hpar : ∀ n ∈ runTokens exh, n ∈ env := by decide +kernel)
    (hrun : ∃ n ∈ env, n.startsWith "env:" = true := by decide +kernel)
    (hst : st ≠ .proven := by decide) : NEvid scale W :=
  nE (ct hFixed (.within 2) lo hi env) exh st wfW (o := o) (hpk := fun h => absurd h hst)
    (htok := htok) (hpar := fun _ => hpar) (hrt := fun h => absurd h (by decide))
    (hrun := fun _ => hrun)

/-- A sampled record of `fixed`, `within 2` on `[0, 65535]` in N. -/
def smN : NEvid scale W := nE (ct hFixed (.within 2) 0 65535 (envS 0 65535)) smp .tested wfW

def pfN : NEvid scale W :=
  nE (ct hFixed (.within 2) 0 65535) (.proof "fixed.realizes") .proven wfW
    (hs := fun _ => fixed_holds (by decide))

/-! ## RE's `e2a_kernel_points` data, as a kernel enumeration -/

def hThird : Handle f32Interface := ⟨"third.mulThird", mulThird⟩

def cE2a : EContract thirdModel f32Interface :=
  ⟨hThird, f32Convention, "f32", .model, .within 1, ["x"],
    [⟨binadeLo, binadeLo + kernelCount - 1⟩], []⟩

theorem cE2a_wf : cE2a.WF := ⟨rfl, by simp [cE2a], fun _ => rfl⟩

theorem cE2a_holds : cE2a.Holds := by
  refine ⟨rfl, fun x hx => e2a_subset_realizes.2 x ?_⟩
  have h1 : ((binadeLo : Nat) : Int) ≤ (x.toNat : Int) := hx.1.1
  have h2 : (x.toNat : Int) ≤ ((binadeLo + kernelCount - 1 : Nat) : Int) := hx.1.2
  show binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount
  simp only [binadeLo, kernelCount] at h1 h2 ⊢
  omega

def e2aE : MEvid thirdModel f32Interface :=
  mE cE2a (.kernelEnumeration "e2a_kernel_points") cE2a_wf (hs := fun _ => cE2a_holds)

end EvidenceContracts.P1

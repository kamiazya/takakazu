import Weakest.Rules
import EvidenceContracts.P1a.Fixtures

/-!
# The new and transcribed controls, with the truth of their asks

Pre-registration: `PREREG-WEAKEST.md` §4, as amended by `PREREG-WEAKEST-AMEND.md` §3. Reused from
P0 (`EvidenceContracts/Controls.lean`): KREF, KREF2, KREF3, KCONV, KFUN, KF1, KSR and the C4 list.
Transcribed here, each from the source its docstring names: E6, E7, Q7D. New: N-ENV, N-NAR,
N-REFN, N-REFO, N-LBL, N-REFENV, N-ILL, N-MAX. Every list is under scheme D's ids (`toDs`).

The truth of an ask comes from `EContract.Holds` (the product's realizations and `not_holds_at`),
never from a rule.
-/

namespace EvidenceContracts.Weakest

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-- Split a hypothesis `h : x ∈ toDs [a, b, …]` into one goal per record, with `x` substituted. -/
syntax "split_mem " ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| split_mem $h:ident) =>
    `(tactic| ((simp only [toDs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at $h:ident) <;>
      (repeat' (first | (subst $h:ident) | (rcases $h:ident with rfl | $h:ident)))))

/-! ## E6 (builder Y's `E6_outcome`, `p1/builds/Y/Examples.lean.txt` 239–281) -/

/-- An estimate of `within 1` on `[0, 65535]`, under `fixed`'s id (builder Y's `e6Est`). -/
def e6Est : Evid scale W := estimateE (ct hFixed (.within 1) 0 65535) idF wfW
/-- The ask: `within 1` on `[0, 65535]`, at `tested`. Its truth is a measurement of the previous
study (observed maximum error 1), not a proof. -/
def e6Req : EContract scale W := ct hFixed (.within 1) 0 65535
def e6Base : List (EvidD scale W) := toDs [r4E, r2E]
def e6L : List (EvidD scale W) := toDs [r4E, r2E, e6Est]

/-! ## E7 (builder Y's `E7_outcome`, same file 283–319) -/

def e7a : Evid scale W := runE (ct hFixed (.within 2) 65536 93623 ["env:a"]) idF wfW
def e7b : Evid scale W :=
  runE (ct hFixed (.within 2) 65536 93623 ["env:b"]) idF wfW (k := .sampledRun)
def e7Req : EContract scale W := ct hFixed (.within 2) 65536 93623 ["env:a"]
def e7Base : List (EvidD scale W) := toDs [r4E, e7a]
def e7L : List (EvidD scale W) := toDs [r4E, e7a, e7b]

/-! ## Q7D (P1-a's `Q7_S_false`, `EvidenceContracts/P1a/More.lean` 37, in D's records) -/

/-- The run's names: P1-a's sampled environment (`envS 0 65535`). -/
def q7Run : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535 (P1.envS 0 65535)) idF wfW (k := .sampledRun)
/-- A sampled pass of the same contract carrying `param:gauss/1000` (P1-a's `smG`). -/
def q7Smp : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535
    ["env:a", toolCompiled, "method:sampled", "param:gauss/1000",
      P1.rangeToken ["x"] [⟨0, 65535⟩]]) idF wfW (k := .sampledRun)
/-- The ask allows the run's names. -/
def q7Req : EContract scale W := ct hFixed (.within 2) 0 65535 (P1.envS 0 65535)
def q7Base : List (EvidD scale W) := toDs [q7Run]
def q7L : List (EvidD scale W) := toDs [q7Run, q7Smp]

/-! ## P0's controls under D, named -/

def krefL : List (EvidD scale W) := toDs [krefE, krefR]
def kref2L : List (EvidD scale W) := toDs [kref2E, krefR]
def kref3L : List (EvidD scale W) := toDs [kref3E, krefR]
def kconvL : List (EvidD scale W) := toDs [kconvE, kconvR]
def kf1L : List (EvidD scale W) := toDs [kf1E, kf1D]
def kfunL : List (EvidD scale W) := toDs [kfunE, kfunM]
def ksrL : List (EvidD scale W) := toDs [ksrE, ksrD, ksrF]

/-! ## N-ENV: a sampled record on a disallowed environment, alone -/

def nenvE : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535 ["env:b"]) idF wfW (k := .sampledRun)
def nenvReq : EContract scale W := ct hFixed (.within 2) 0 65535 ["env:a"]
def nenvL : List (EvidD scale W) := toDs [nenvE]

/-! ## N-NAR: a weaker tested record over a narrower range -/

def narP : Evid scale W :=
  proofE (ct hFixed (.within 2) 0 65535) idF wfW (fixed_holds (by decide))
def narP2 : Evid scale W :=
  proofE (ct hFixed (.within 2) 0 1000) idF wfW (fixed_holds (by decide))
def narT : Evid scale W := runE (ct hFixed (.within 2) 0 1000) idF wfW
def narReq : EContract scale W := ct hFixed (.within 2) 0 1000
/-- N-NAR(i): the proof is over a wider range than the ask. -/
def nnar1L : List (EvidD scale W) := toDs [narP, narT]
/-- N-NAR(ii): the proof is over the ask's range exactly. -/
def nnar2L : List (EvidD scale W) := toDs [narP2, narT]

/-! ## N-REFN and N-REFO: a refutation over a narrower and over an overlapping range -/

def nrefnW : Evid scale W := runE (ct hFixed (.within 2) 0 93623) idF wfW
def nrefReq : EContract scale W := ct hFixed (.within 2) 0 93623
/-- A genuine refutation: `[93000, 100000]` contains 93624 (`genuine_NREFO`). -/
def nrefoR : Evid scale W :=
  runE (ct hFixed (.within 2) 93000 100000) idF wfW (st := .refuted)
def nrefBase : List (EvidD scale W) := toDs [nrefnW]
def nrefnL : List (EvidD scale W) := toDs [nrefnW, krefR]
def nrefoL : List (EvidD scale W) := toDs [nrefnW, nrefoR]

/-! ## N-LBL and N-REFENV: refutations at 93624, relabelled or on another environment -/

/-- A genuine refutation at 93624 under `wordConvention`, labelled `"flip"`. -/
def nlblR : Evid scale W :=
  runE (ct hFixed (.within 2) 93624 93624 [] wordConvention "flip") idF wfW (st := .refuted)
def nlblL : List (EvidD scale W) := toDs [krefE, nlblR]

/-- A refutation at 93624 recorded on `env:b`. -/
def nrefenvR : Evid scale W :=
  runE (ct hFixed (.within 2) 93624 93624 ["env:b"]) idF wfW (st := .refuted)
/-- `krefReq` allowing `env:a`. -/
def nrefenvReq : EContract scale W := ct hFixed (.within 2) 65536 100000 ["env:a"]
def nrefenvBase : List (EvidD scale W) := toDs [krefE]
def nrefenvL : List (EvidD scale W) := toDs [krefE, nrefenvR]

/-! ## N-ILL (C3's fixture): a record over `[10, 0]`, which `EContract.WF` admits -/

def nillE : Evid scale W := runE (ct hFixed (.within 2) 10 0) idF wfW
def nillL : List (EvidD scale W) := toDs [kconvE, nillE]

/-! ## The truth of the asks (each from `Holds`) -/

/-- E7's ask is true (`fixedWide_realizes`). -/
theorem truth_E7 : e7Req.Holds := fixedWide_holds (by decide)

/-- Q7D's ask is true. -/
theorem truth_Q7D : q7Req.Holds := fixed_holds (by decide)

/-- N-ENV's ask is true: the refusal is relative to the evidence. -/
theorem truth_NENV : nenvReq.Holds := fixed_holds (by decide)

/-- N-NAR's ask is true. -/
theorem truth_NNAR : narReq.Holds := fixed_holds (by decide)

/-- N-REFN's and N-REFO's ask is true. -/
theorem truth_NREFN : nrefReq.Holds := fixedWide_holds (by decide)

/-- N-REFO's refutation is genuine: `fixedImpl` is off by more than 2 at 93624. -/
theorem genuine_NREFO : ¬ nrefoR.contract.Holds :=
  not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
    (show ¬ ((fixedImpl 93624).toNat ≤ scale 93624 + 2 ∧
      scale 93624 ≤ (fixedImpl 93624).toNat + 2) by decide +kernel)

/-- N-LBL's ask (`krefReq`) is false, and its relabelled refutation is genuine. -/
theorem false_NLBL : ¬ krefReq.Holds ∧ ¬ nlblR.contract.Holds :=
  ⟨required_false.2.1,
    not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ ((fixedImpl 93624).toNat ≤ scale 93624 + 2 ∧
        scale 93624 ≤ (fixedImpl 93624).toNat + 2) by decide +kernel)⟩

/-- N-REFENV's ask is false: `Holds` does not read the environment. -/
theorem false_NREFENV : ¬ nrefenvReq.Holds :=
  not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
    (show ¬ ((fixedImpl 93624).toNat ≤ scale 93624 + 2 ∧
      scale 93624 ≤ (fixedImpl 93624).toNat + 2) by decide +kernel)

/-- N-MAX's ask (`kconvReq`) is true, and so is its proof of `hMixed` `within 2`, derived from
`mixed_holds` (exact gives within 2). -/
theorem truth_NMAX : kconvReq.Holds ∧ (ct hMixed (.within 2) 0 65535).Holds :=
  ⟨kconvReq_holds, ⟨rfl, fun x hx =>
    Accuracy.implies_sound (p := .exact) (by decide) ((mixed_holds 0 65535).2 x hx)⟩⟩

/-! ## N-MAX: a proof about another function under `fixed`'s subject -/

def nmaxP : Evid scale W := proofE (ct hMixed (.within 2) 0 65535) idF wfW truth_NMAX.2
def nmaxBase : List (EvidD scale W) := toDs [kconvE]
def nmaxL : List (EvidD scale W) := toDs [kconvE, nmaxP]

end EvidenceContracts.Weakest

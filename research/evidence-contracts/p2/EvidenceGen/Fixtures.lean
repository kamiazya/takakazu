import EvidenceGen.Routes

/-!
# Fixtures of P2

All research, all for the product's `scale` on the plain word interface. Reused: P0's evidence
(`r5Evs`, `fixedV2`, `directV2`), links (`t2Link`), asks (`askFull`) and implementations
(`implFixedC`, `implMixedC`); the product's lowerings (`fixedLowering`, `directLowering`,
`splitLowering`), needs and bounds. New: tier T3 (`needT3`, `boundsT3`, the tested record `kT3`,
false at 93624, and its contract `rT3`), the evidence list `evsT3R`, the M1-only implementation
`implDF` with its record `kDF`, the link over `y`, and the embedding evidence `eApprox`.

An admission is a proof by `admit_of`: `rfl` for the handle and the convention rows (functions),
`decide +kernel` for the Boolean part.
-/

namespace EvidenceGen

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open RealizationEvidence EvidenceContracts Evidentc.Realization.Examples

/-! ## C′ plans for `fixedImpl` -/

/-- Tier T1 (`[0, 65535]`, within 2, WGSL) on `r5Evs`, at proven (P0's R5). -/
def t1Link : LinkE needApprox wordConvention implFixedC r5Evs where
  convName := "word"
  params := ["x"]
  bounds := boundsApprox
  level := .proven
  admit := R5_C.1

def pT1 : TPlan needApprox wordConvention implFixedC r5Evs :=
  ⟨t1Link, rfl, ImplLowering.ofProduct fixedLowering⟩

/-- Tier T2 (`[65536, 93623]`) on `r5Evs`, tested (P0's `t2Link`). -/
def pT2 : TPlan needT2 wordConvention implFixedC r5Evs :=
  ⟨t2Link, rfl, ImplLowering.ofProduct fixedLowering⟩

/-- Tier T3: `[65536, 93624]`, within 2, WGSL. `fixedImpl` is wrong at 93624. -/
def needT3 : Need Site Nat where
  interface := wordInterface
  space := fun a => 65536 ≤ a ∧ a ≤ 93624
  accuracy := .within 2
  sites := fun s => s == .wgsl

def boundsT3 : Bounds needT3 wordConvention where
  intervals := [⟨65536, 93624⟩]
  inside := fun x (h : 65536 ≤ x.toNat ∧ x.toNat ≤ 93624) => within_word x ⟨by omega, by omega⟩

/-- A tested record over T3, with no refutation beside it: false (an issuer's error, which a
tested record allows). -/
def kT3 : Evid scale W := runE (ct hFixed (.within 2) 65536 93624) idF wfW
def rT3 : EContract scale W := ct hFixed (.within 2) 65536 93624

def t3Link : LinkE needT3 wordConvention implFixedC [kT3] where
  convName := "word"
  params := ["x"]
  bounds := boundsT3
  level := .tested
  admit := admit_of (e := kT3) (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def pT3 : TPlan needT3 wordConvention implFixedC [kT3] :=
  ⟨t3Link, rfl, ImplLowering.ofProduct fixedLowering⟩

/-- `kT3` beside P0's refutation at 93624. -/
def evsT3R : List (Evid scale W) := [kT3, krefR]

/-! ## The link over `y` -/

def cY : EContract scale W :=
  ⟨hFixed, wordConvention, "word", .model, .within 2, ["y"], [⟨65536, 93623⟩], []⟩

def kY : Evid scale W := runE cY idF ⟨rfl, by decide, fun _ => rfl⟩

def yLink : LinkE needT2 wordConvention implFixedC [kY] where
  convName := "word"
  params := ["y"]
  bounds := boundsT2
  level := .tested
  admit := admit_of (e := kY) (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def pY : TPlan needT2 wordConvention implFixedC [kY] :=
  ⟨yLink, rfl, ImplLowering.ofProduct fixedLowering⟩

/-! ## The embedding of the product's `planApprox` -/

def cApprox : Assurance.Claim :=
  { id := "scale.fixed.realizes", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [], subject := some fixedSubject, domain := some (rangeOf ["x"] [⟨0, 65535⟩]) }

def eApprox : Evid scale W :=
  evidOfRealization fixed fixedSubject wordConvention "word" ["x"] [⟨0, 65535⟩] cApprox
    ⟨rfl, by decide, fun _ => rfl⟩
    (fun x hx => show x.toNat < 65536 by have := within_hi (x := x) hx; omega) rfl rfl rfl

def embLink : LinkE needApprox wordConvention implFixedC [eApprox] where
  convName := "word"
  params := ["x"]
  bounds := boundsApprox
  level := .proven
  admit := admit_of (e := eApprox) (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

def pEmb : TPlan needApprox wordConvention implFixedC [eApprox] :=
  ⟨embLink, rfl, ImplLowering.ofProduct fixedLowering⟩

/-! ## The M1-only fixture: direct's text with fixed's function, at Rust -/

def hDF : Handle W := ⟨directSubject, fixedImpl⟩
def implDF : Impl' W := ⟨"df", directSubject, .rust, fixedImpl⟩
def kDF : Evid scale W := runE (ct hDF .exact 0 65535) "scale.df" wfW

def dfLink : LinkE needSmall wordConvention implDF [kDF] where
  convName := "word"
  params := ["x"]
  bounds := boundsSmall
  level := .tested
  admit := admit_of (e := kDF) (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-! ## S2 plans -/

def askT1 : SelAsk Nat := ⟨needApprox, wordConvention, boundsApprox, ["x"], []⟩
def sT1 : SPlan scale askT1 := ⟨⟨fixedV2, rfl⟩, .wgsl, rfl, ImplLowering.ofProduct fixedLowering⟩

def vT3 : Valued2 scale W := ⟨"fixedT3", hFixed, wordConvention, [kT3], tied_one rfl rfl⟩
def askT3 : SelAsk Nat := ⟨needT3, wordConvention, boundsT3, ["x"], []⟩
def sT3 : SPlan scale askT3 := ⟨⟨vT3, rfl⟩, .wgsl, rfl, ImplLowering.ofProduct fixedLowering⟩

/-- The K8 regression through the S2 route: `direct` (proven exact on `[0, 613566756]`) for the
full-word ask. -/
def sK8 : SPlan scale askFull := ⟨⟨directV2, rfl⟩, .rust, rfl, ImplLowering.ofProduct directLowering⟩

end EvidenceGen

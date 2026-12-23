import Lean

/-!
# Research: the axiom gate trusts the source and its metaprograms

A control for the limit stated in `OfferAxiomGate.lean`. Research prototype, run by hand only
(no `check.sh` or CI job runs this directory):

    lake env lean tests/research/offer-gate/KernelBypass.lean

A metaprogram adds the false theorem `fake65 : 6 = 5` with `debug.skipKernelTC` set, so the
kernel never checks its proof. `Lean.collectAxioms`, which the gate reads, then reports no
axiom for it, nor for an offer-like value built on it: the gate would accept both. Nothing here
detects it. The remedy is to replay the environment with the kernel, for example with the
toolchain's `lean4checker` (LeanChecker).
-/

open Lean Elab Command

namespace OfferGate.Bypass

/-- A value with a proof field, as an offer's entry has. -/
structure Offer where
  n : Nat
  proof : PLift (n = 5)

/-- Add `fake65 : 6 = 5` with the proof `Eq.refl 5`, skipping the kernel's type check. -/
elab "#add_false_thm" : command => do
  liftCoreM do
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 6) (mkNatLit 5)
    let v := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 5)
    let tv : TheoremVal :=
      { name := `OfferGate.Bypass.fake65, levelParams := [], type := ty, value := v,
        all := [`OfferGate.Bypass.fake65] }
    withOptions (fun o => debug.skipKernelTC.set o true) do
      addDecl (Declaration.thmDecl tv)

#add_false_thm

def offerFake : Offer := ⟨6, ⟨fake65⟩⟩

theorem six_eq_five : (6 : Nat) = 5 := fake65

/-- info: 'OfferGate.Bypass.offerFake' does not depend on any axioms -/
#guard_msgs in
#print axioms offerFake

/-- info: 'OfferGate.Bypass.six_eq_five' does not depend on any axioms -/
#guard_msgs in
#print axioms six_eq_five

end OfferGate.Bypass

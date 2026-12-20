-- N5 (PREREGISTRATION.md, Negative controls): the term of `pD_rust_meets` at the exact
-- statement. `pD`'s need asks `within 2`, so this must fail to elaborate; `check.sh` elaborates
-- it alone and requires a type mismatch. This file is not part of the package.
import PlanCheck
open PlanCheck Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples (scale directLowering)

theorem pD_rust_exact {claims : List Assurance.Claim} {available : List Site} {name : String}
    {f : Rust.U32FnDef} (h : Plan.toRust? Rp claims available pD directLowering bT name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x hx

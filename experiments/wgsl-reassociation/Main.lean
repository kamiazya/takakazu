import WgslReassociation
import Evidentc

/-!
Generator. `exposure` prints, one JSON object per line, each function of
`WgslReassociation.examined`: its experiment, name, WGSL text (`F32FnDef.print`), `fnExposed`,
`fnExposedInlined` and the maximal chains (`fnChains`, `fnChainsInlined`) as `"+3"`, `"*2"`.
`manifest` prints the claims, and per function an `exposed` marker.

Usage: `lake exe generate (exposure | manifest)`.
-/

open Evidentc Evidentc.Wgsl WgslReassociation

def chainText (cs : List (BinOp × Nat)) : String :=
  "[" ++ ", ".intercalate (cs.map fun (o, n) => Json.str (s!"{o.token}{n}")) ++ "]"

def exposureLine (p : String × F32FnDef) : String :=
  Json.inlineObject [("experiment", Json.str p.1), ("function", Json.str p.2.name),
    ("exposed", toString (fnExposed p.2)), ("exposed_inlined", toString (fnExposedInlined p.2)),
    ("chains", chainText (fnChains p.2)),
    ("chains_inlined_distinct", chainText (fnChainsInlined p.2)),
    ("wgsl", (Json.str p.2.print).replace "\n" "\\n")]

def claims : List Claim := [
  ⟨"admits_tree", .proven, "WgslReassociation.admits_of_evalF32, WgslReassociation.fnAdmits_of_evalF32, for Admits as now defined, with the case neg added on 2026-12-07, after the pre-registration (README.md, Departures, Expr.neg). Within the pre-registered cap of H1 (250 lines) under the narrow reading of the counting convention, which the maintainer decided on 2026-12-07, after the results had been seen: 227 lines (Admits.lean 222, with the root module's own 5 lines); under the broad reading used before (every module imported, the root module's imports included) 737 lines before the Expr.neg fix and 751 after it, and the claim was recorded unknown (README.md, Counting reading decided after the results)",
    "for every binary32 interface ops, the value Evidentc.Wgsl.Expr.evalF32 (F32FnDef.evalF32) gives is admitted by WgslReassociation.Admits (FnAdmits), the relation that lets each chain of + or * be evaluated in any order and grouping (associativity and commutativity), through parentheses, not through let, - or /"⟩,
  ⟨"admits_unexposed_unique", .proven, "WgslReassociation.admits_iff_evalF32, WgslReassociation.fnAdmits_iff_evalF32 (H2, under the premise Comm ops); WgslReassociation.rne_comm, WgslReassociation.rne_admits_iff, WgslReassociation.rne_fnAdmits_iff (H3, the premise for Evidentc.Binary32.rne). Within the pre-registered caps of H2 (300 lines) and H3 (120 lines) under the narrow reading of the counting convention, which the maintainer decided on 2026-12-07, after the results had been seen: H2 184 lines (Exposure.lean 179, with the root module's own 5 lines), H3 60 lines (Comm.lean 55, with the root module's own 5 lines); under the broad reading used before (every module imported, the root module's imports included) 737 lines each before the Expr.neg fix and 751 after it, and the claim was recorded unknown (README.md, Counting reading decided after the results)",
    "if ops.add and ops.mul are commutative (shown for Evidentc.Binary32.rne by WgslReassociation.rne_comm, H3) and an expression (a function) has no chain of three or more terms of + or * (exposed, fnExposed), the only value Admits gives is the tree's. Only this direction: an exposed expression may still have one value"⟩,
  ⟨"controls", .unknown, "WgslReassociation.c1 to c8 (decide +kernel) exist and are checked, but the work passed the pre-registered cap of 200 lines for this hypothesis (256 lines when found; 261 at this revision under the narrow reading of the counting convention, which the maintainer decided on 2026-12-07, after the results had been seen: Controls.lean 193, Search.lean 63, with the root module's own 5 lines; under the broad reading used before, every module imported, the root module's imports included, 800 lines before the Expr.neg fix and 814 after it), so by the stopping rule the hypothesis is recorded unknown under either reading (README.md, Counting reading decided after the results)",
    "C1 ((r*r)*r)*k and C2 (l + a*k1) + b*k2 have two different admitted values on inputs found by lake exe search; C3, C4 not exposed; C5 (a + b) - a admits only the tree's value, so the lavapipe rewrite to b is outside Admits; C6 (a + b) + c admits 1 and 1 + 2^-23; C7 (x * 1.0) * 1.0 is exposed but has one value on 8 inputs; C8 a let is a barrier for fnExposed, not for fnExposedInlined"⟩,
  ⟨"exposure_application", .tested, "Within the pre-registered cap of H5 (250 lines) under the narrow reading of the counting convention, which the maintainer decided on 2026-12-07, after the results had been seen: 174 lines (Application.lean 97, Main.lean 72, with the root module's own 5 lines); under the broad reading used before (every module imported, the root module's imports included: every module except Search.lean) 809 lines before the Expr.neg fix and 823 after it, and the claim was recorded unknown (README.md, Counting reading decided after the results). check.sh with Lean 4.19.0 on x86_64-unknown-linux-gnu: lake exe generate exposure and check_exposure.py (python3 -I), which parses the printed WGSL text only, agree on 12 of 12 functions in both readings; 5 exposed, 6 with the lets inlined; the oracle's controls: 6 of 6 as expected, and the mutated oracle disagrees on C4",
    "the 12 listed functions (two-sum 3, posterize-f32 3, f32-transcendentals 4, dimensioned-quantities 1, the shared library's exp program 1): the exposed ones and their chains are those in records/exposure.json; not the functions of experiments that require mathlib, nor the f32 WGSL of heat-grid, scalar-params and storage-lowering, which print no Evidentc.Wgsl.F32FnDef"⟩,
  ⟨"wgsl_reassociation_scope", .assumed, "WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026, § 15.7.5, as paraphrased in Evidentc.Wgsl; no verbatim text in the repository",
    "every value Admits gives, over an ops that WGSL allows, is a value WGSL allows: reassociation and commutation of + and *. WGSL also allows more (fusion, rewrites through - and /, the rounding latitude, perhaps regrouping across let, constant folding in AbstractFloat), which Admits does not cover"⟩,
  ⟨"reassociation_bound", .unknown, "not attempted (PREREGISTRATION.md, section 7)",
    "no bound on the distance between an admitted value and the tree's value"⟩]

def places : String → Option (Report.Target × Report.Layer)
  | "admits_tree" | "admits_unexposed_unique" | "controls" => some (.wesl, .lowering)
  | "exposure_application" => some (.wesl, .printing)
  | "wgsl_reassociation_scope" | "reassociation_bound" => some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a relational semantics of the WGSL f32 AST that admits reassociation and commutation of + and *, and an exposure check of generated functions"),
    ("functions", Json.arrayLines 1 (examined.map fun p => Json.inlineObject
      [("experiment", Json.str p.1), ("function", Json.str p.2.name),
        ("exposed", toString (fnExposed p.2))])),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["exposure"] => for p in examined do IO.println (exposureLine p)
                    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | ["controls"] =>
    -- The printed text of the controls C1, C2, C4, C6 (expressions) and C8 (a function).
    let c4a : Expr := .bin .mul (.paren (.bin .add (.var "a") (.var "b")))
      (.paren (.bin .add (.var "c") (.var "d")))
    let c4b : Expr := .bin .sub (.paren (.bin .sub (.var "a") (.var "b"))) (.var "c")
    for (n, e) in [("C1", e1), ("C2", e2), ("C4a", c4a), ("C4b", c4b), ("C6", e6)] do
      IO.println (Json.inlineObject [("control", Json.str n), ("expr", Json.str e.print),
        ("exposed", toString (exposed e))])
    IO.println (Json.inlineObject [("control", Json.str "C8"),
      ("wgsl", (Json.str f8.print).replace "\n" "\\n"), ("exposed", toString (fnExposed f8)),
      ("exposed_inlined", toString (fnExposedInlined f8))])
    pure 0
  | _ => IO.eprintln "usage: generate (exposure | manifest | controls)"; pure 2

import PlanCheck

/-!
# The emitter

`lake env lean --run Main.lean pD|pS|pF|pDexact|pSexact` prints the text that the check of
that plan gives (`Plan.toRust?` for the four Rust plans, `Plan.toWgsl?` for `pF`), with the
request `Rp`, the claims `K` and the sites `A`, under the name `"scale"`. It prints nothing and
exits with 1 when the check refuses.

`lake env lean --run Main.lean literal direct|split|fixed` prints the literal `L_direct`,
`L_split` or `L_fixed` of the fixture, so that `check.sh` can compare the source's literal
itself with the SHA-256 that PREREGISTRATION.md pins.
-/

open PlanCheck Evidentc.Realization
open Evidentc.Realization.Examples (directLowering splitLowering fixedLowering)

def productText : String → Option (Except (List Refusal) String)
  | "pD" => some ((Plan.toRust? Rp K A pD directLowering bT "scale").map (·.print))
  | "pS" => some ((Plan.toRust? Rp K A pS splitLowering bT "scale").map (·.print))
  | "pF" => some ((Plan.toWgsl? Rp K A pF fixedLowering bT "scale").map (·.print))
  | "pDexact" => some ((Plan.toRust? Rp K A pDexact directLowering bExact "scale").map (·.print))
  | "pSexact" => some ((Plan.toRust? Rp K A pSexact splitLowering bExact "scale").map (·.print))
  | _ => none

def literalText : String → Option String
  | "direct" => some L_direct
  | "split" => some L_split
  | "fixed" => some L_fixed
  | _ => none

def usage : IO UInt32 := do
  IO.eprintln "usage: Main.lean pD|pS|pF|pDexact|pSexact | Main.lean literal direct|split|fixed"
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["literal", which] =>
    match literalText which with
    | some t => IO.println t; return 0
    | none => usage
  | [which] =>
    match productText which with
    | some (.ok t) => IO.println t; return 0
    | some (.error _) => IO.eprintln s!"the check refused {which}"; return 1
    | none => usage
  | _ => usage

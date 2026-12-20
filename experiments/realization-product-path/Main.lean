import ProductPath

/-!
# The emitter

`lake exe generate direct|split|fixed` prints the text that the product path gives: the
selection under `Q1`, `Q4` and `Q2` respectively, the lookup of the chosen name, the check
with `Rp` and the claims `K`, and the printer. It prints nothing and exits with 1 when the
path gives no text.
-/

open ProductPath

def textOf : String → Option String
  | "direct" => rustPath Q1
  | "split" => rustPath Q4
  | "fixed" => wgslPath Q2
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | [which] =>
    match textOf which with
    | some t => IO.println t; return 0
    | none => IO.eprintln s!"no text for {which}"; return 1
  | _ => IO.eprintln "usage: generate direct|split|fixed"; return 2

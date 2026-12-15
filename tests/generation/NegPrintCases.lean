import F32NegPrint

/-! `lake exe neg-print-cases rust`: the Rust functions `c0`, `c1`, ... of
`F32NegPrint.cases`, as the shared printer prints them; `wgsl`: the WGSL functions; `forms`:
one line per function and language, `rust|wgsl <tab> name <tab> the canonical form of the AST
it was printed from`. -/

open Evidentc Evidentc.Ir F32NegPrint

def indexed : List (String × FExpr) :=
  (List.range cases.length).zip cases |>.map fun (i, e) => (s!"c{i}", e)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] =>
    -- Every function has the same four parameters, which most results do not all read.
    IO.println "#![allow(unused_variables)]"
    for (n, e) in indexed do IO.println ((prog e).toRust n).print
    pure 0
  | ["wgsl"] =>
    for (n, e) in indexed do IO.println ((prog e).toWgsl n).print
    pure 0
  | ["forms"] =>
    for (n, e) in indexed do
      IO.println s!"rust\t{n}\t{rustForm ((prog e).toRust n).result}"
      IO.println s!"wgsl\t{n}\t{wgslForm ((prog e).toWgsl n).result}"
    pure 0
  | _ => IO.eprintln "usage: neg-print-cases (rust | wgsl | forms)"; pure 2

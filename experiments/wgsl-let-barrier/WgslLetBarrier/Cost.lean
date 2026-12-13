import WgslLetBarrier.Functions

/-!
# H4: the split adds `let`s and no operation

PREREGISTRATION.md, section 4 (H4). For each of the sixteen functions, kernel-decided: the
lowered WGSL of the let-split version has the same number of `+`, `-`, `*`, `/`, `sqrt`,
`trunc`, `floor`, `select`, conversions, negations and other (`u32`) binary operations as the
original's, counted over the `let`s and the result, and as many more `let` declarations as the
split binds. Time is not measured: these counts are the stated proxy.
-/

namespace WgslLetBarrier

open Evidentc Evidentc.Wgsl

/-- The kind of operation of a node, `""` for a variable, a literal or parentheses. -/
def label : Expr → String
  | .bin op _ _ => match op with
    | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | _ => "u32 binary"
  | .neg _ => "neg" | .sqrt _ => "sqrt" | .trunc _ => "trunc" | .floor _ => "floor"
  | .f32Of _ | .u32Of _ | .bitcastF32 _ => "conversion" | .select .. => "select"
  | _ => ""

/-- The number of nodes of `e` of the kind `l`. -/
def nodes (l : String) (e : Expr) : Nat :=
  (if label e == l then 1 else 0) + match e with
    | .paren a | .neg a | .f32Of a | .sqrt a | .trunc a | .floor a | .u32Of a | .bitcastF32 a =>
      nodes l a
    | .bin _ a b => nodes l a + nodes l b
    | .select _ a b t f => nodes l a + nodes l b + nodes l t + nodes l f
    | _ => 0

def kinds : List String :=
  ["+", "-", "*", "/", "sqrt", "trunc", "floor", "select", "conversion", "neg", "u32 binary"]

/-- The counts of each kind, over the `let` initializers and the result. -/
def fnCounts (f : F32FnDef) : List Nat :=
  kinds.map fun l => ((f.lets.map (·.2)) ++ [f.result]).foldl (fun n e => n + nodes l e) 0

/-- H4: the same counts, and as many more `let`s as the split binds, on the sixteen. -/
theorem counts_kept : sixteen.all (fun q =>
    fnCounts (q.2.letSplit.1.toWgsl q.1) == fnCounts (q.2.toWgsl q.1) &&
      (q.2.letSplit.1.toWgsl q.1).lets.length == (q.2.toWgsl q.1).lets.length + q.2.letSplit.2)
    = true := by
  decide +kernel

/-- The number of `let`s bound: F1 4, F2 1, F3 2, F4 1, then the twelve of `examined`. -/
theorem lets_bound : sixteen.map (·.2.letSplit.2) = [4, 1, 2, 1, 0, 0, 2, 0, 0, 0, 2, 2, 2, 4, 0, 0] := by
  decide +kernel

end WgslLetBarrier

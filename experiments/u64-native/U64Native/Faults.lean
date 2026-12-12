import U64Native.Target

/-!
# Two more faults of the native printer, for the negative controls

A printer of its own beside `U64Native.Rust.FnDef.printWith` (which is not changed): it prints
a native function as `FnDef.print` does, with one of two faults that the compiled vectors of
`check.sh` must catch.

* `swapParams`: the two 32-bit words of each parameter exchanged on entry, each parameter `x`
  read as `x.rotate_left(32)` (a shadowing `let` at the start of the body);
* `splitShifts`: each `a >> k` and `a << k` printed as the shifts of the two 32-bit halves of
  `a` taken apart and joined again, so the bits that the shift moves between the two words
  are dropped.
-/

namespace U64Native.Rust

open Evidentc.Template (fill)

inductive Fault2 where
  | swapParams
  | splitShifts
  deriving DecidableEq

/-- `a op k` on the two halves of `a` apart, joined again. -/
def splitShift (op a : String) (k : Nat) : String :=
  let hi := s!"(((({a}) >> 32u32) as u32) {op} {k}u32)"
  let lo := s!"((({a}) as u32) {op} {k}u32)"
  s!"((({hi} as u64) << 32u32) | ({lo} as u64))"

/-- `Expr.printWith .none`, with each shift printed by `splitShift`. -/
def Expr.printSplit : Expr → String
  | .var n => n
  | .lit v => s!"{v.toNat}u64"
  | .xor a b => s!"{operand a a.printSplit} ^ {operand b b.printSplit}"
  | .shr a k => splitShift ">>" a.printSplit k
  | .shl a k => splitShift "<<" a.printSplit k
  | .add a b => s!"{operand a a.printSplit}.wrapping_add({b.printSplit})"
  | .mul a b => s!"{operand a a.printSplit}.wrapping_mul({b.printSplit})"

def FnDef.printFault (fault : Fault2) (f : FnDef) : String :=
  let pe : Expr → String := if fault = .splitShifts then Expr.printSplit else Expr.printWith .none
  let rot := if fault = .swapParams then f.params.map fun p => s!"    let {p} = {p}.rotate_left(32);\n"
    else []
  fill fnTemplate [("fn_name", f.name),
    ("params", ", ".intercalate (f.params.map fun p => fill paramTemplate [("name", p)])),
    ("len", toString f.results.length),
    ("body", String.join (rot ++ f.lets.map fun (n, e) =>
      fill letTemplate [("name", n), ("init", pe e)])),
    ("results", ", ".intercalate (f.results.map pe))]

end U64Native.Rust

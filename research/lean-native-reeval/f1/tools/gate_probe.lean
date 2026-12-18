-- F1 review probe, copied unchanged from ../f1-review/probe/Gate.lean (the independent reviewer's).
-- C' on R-06 opqlit, R-09 lit and R-08: axioms, emitted Rust, and the compiled Lean spec.
import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
open Evidentc Evidentc.Frontend
namespace G
opaque secretOpaqueNat : Nat
def opqlit (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 secretOpaqueNat
set_option warn.sorry false in
def lit (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 sorry
def impl (x : BitVec 32) : BitVec 32 := x * 3
@[implemented_by impl] def spec8 (x : BitVec 32) : BitVec 32 := x + x
cprime_frontend Opq from opqlit
cprime_frontend Lit from lit
cprime_frontend R8 from spec8
#print axioms Opq.denote_eq
#print axioms Lit.denote_eq
#print axioms R8.denote_eq
def emit (m : Model) : String :=
  match m.toChecked with
  | .ok p => match p.toRust? "f" with | .ok f => f.print | .error e => "lower error: " ++ e
  | .error e => "check error: " ++ e
#eval emit Opq
#eval emit R8
#eval spec8 5
#eval emit Lit
end G

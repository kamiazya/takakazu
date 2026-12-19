import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-05 (expect: reject). A coercion to a type with no realization (`Int → Float`).
-- Lean core has no coercion `Int → Float`, so a local one is declared; elaboration inserts it.
-- Variant `inner`: the coercion inside a body whose parameters and result are BitVec 32.
namespace F1.R05
section
local instance : Coe Int Float := ⟨Float.ofInt⟩
def spec (x : Int) : Float := x
def inner (x : BitVec 32) : BitVec 32 := x + (Float.toUInt32 (x.toInt : Float)).toBitVec
cprime_frontend R05 from spec
#f1_report R05
cprime_frontend R05inner from inner
#f1_report R05inner
end
end F1.R05

import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 H1.3 test of the edit "Cp-op": the new operation is accepted, and an old item still is.
namespace F1.H13
def selEq (x y t f : BitVec 32) : BitVec 32 := if x = y then t else f
cprime_frontend SelEq from selEq
#f1_report SelEq
def old (x y : BitVec 32) : BitVec 32 := let t := x + y; t ^^^ y
cprime_frontend Old from old
#f1_report Old
end F1.H13

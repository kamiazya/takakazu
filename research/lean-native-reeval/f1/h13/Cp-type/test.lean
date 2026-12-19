import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 H1.3 test of the edit "Cp-type": the new type is accepted, and an old item still is.
namespace F1.H13
def addI (x y : Int32) : Int32 := x + y
cprime_frontend AddI from addI
#f1_report AddI
def old (x y : BitVec 32) : BitVec 32 := let t := x + y; t ^^^ y
cprime_frontend Old from old
#f1_report Old
end F1.H13

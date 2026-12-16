import CK6.Entries

/-! C with K6 (scratch): the conditional and `UInt32` `+`. -/
namespace CK6Test
open Evidentc Evidentc.Frontend

def cond (x : BitVec 32) : BitVec 32 := if x < 5 then x else 0
hybrid_frontend condH from cond
#check condH.denote_eq
example : condH.toChecked = .ok
    { params := ["x"], body := [], result := .select .lt (.var "x") (.lit 5) (.var "x") (.lit 0) } := rfl
def addU (a b : UInt32) : UInt32 := a + b
hybrid_frontend addUH from addU
#check addUH.denote_eq
example : addUH.toChecked = .ok
    { params := ["a", "b"], body := [], result := .add (.var "a") (.var "b") } := rfl
-- M1 inputs still go through
def sub2 (a b : BitVec 32) : BitVec 32 := a - b
hybrid_frontend sub2H from sub2
example : sub2H.toChecked = .ok
    { params := ["a", "b"], body := [], result := .sub (.var "a") (.var "b") } := rfl
def masked (x y : BitVec 32) : BitVec 32 := x <<< (y &&& 31)
hybrid_frontend maskedH from masked
example : maskedH.toChecked = .ok
    { params := ["x", "y"], body := [], result := .shlBy (.var "x") (.and (.var "y") (.lit 31)) } := rfl
end CK6Test

import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-01 (expect: accept). BitVec 32 arithmetic and bitwise operations of the current
-- frontend (`Evidentc.Frontend.Term`): xor, and, or, not, add, sub, mul, div, rem, shl k, shr k,
-- rotl k (k a constant Nat), shlBy, shrBy.
-- Variant `subset` (added for diagnosis, not pre-registered): the same without the three
-- operations by a constant Nat.
namespace F1.A01
def spec (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z - (x ^^^ y)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  let c := (b <<< 3) ^^^ (b >>> 5) ^^^ b.rotateLeft 7
  (c <<< (x &&& 31)) + (c >>> (y &&& 31))
def subset (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z - (x ^^^ y)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  (b <<< (x &&& 31)) + (b >>> (y &&& 31))
cprime_frontend A01 from spec
#f1_report A01
cprime_frontend A01subset from subset
#f1_report A01subset
end F1.A01

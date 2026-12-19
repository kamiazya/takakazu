-- F1 corpus A-08 (expect: accept). Structural recursion over `Nat` with a fixed bound.
namespace F1.A08
def iterAdd : Nat → BitVec 32 → BitVec 32
  | 0, x => x
  | n + 1, x => iterAdd n (x + x)
def spec (x : BitVec 32) : BitVec 32 := iterAdd 3 x
-- @frontend A08 spec
end F1.A08

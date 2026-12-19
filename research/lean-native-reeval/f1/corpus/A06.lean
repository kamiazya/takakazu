-- F1 corpus A-06 (expect: accept). A non-recursive auxiliary definition that is called.
namespace F1.A06
def aux (x : BitVec 32) : BitVec 32 := x ^^^ 0x5555
def spec (x y : BitVec 32) : BitVec 32 := aux x + y
-- @frontend A06 spec
end F1.A06

-- F1 corpus A-05 (expect: accept). A `@[reducible]` alias of a supported operation.
namespace F1.A05
@[reducible] def bvAdd (x y : BitVec 32) : BitVec 32 := x + y
def spec (x y : BitVec 32) : BitVec 32 := bvAdd x y ^^^ y
-- @frontend A05 spec
end F1.A05

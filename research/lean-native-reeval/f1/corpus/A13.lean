-- F1 corpus A-13 (expect: accept). An `outParam` instance (`HAdd`, output type left to
-- instance resolution) resolved to the standard instance.
namespace F1.A13
def spec (x y : BitVec 32) := HAdd.hAdd x y
-- @frontend A13 spec
end F1.A13

-- F1 corpus A-09 (expect: accept). An `implemented_by` replacement with a stated contract
-- (`contract`: the replacement equals the model).
namespace F1.A09
def fast (x : BitVec 32) : BitVec 32 := x * 2
@[implemented_by fast] def spec (x : BitVec 32) : BitVec 32 := x + x
theorem contract : fast = spec := by funext x; exact BitVec.mul_two
-- @frontend A09 spec
end F1.A09

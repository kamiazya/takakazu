-- F1 corpus R-08 (expect: reject). `implemented_by` with no contract (here the replacement even
-- differs from the model).
namespace F1.R08
def impl (x : BitVec 32) : BitVec 32 := x * 3
@[implemented_by impl] def spec (x : BitVec 32) : BitVec 32 := x + x
-- @frontend R08 spec
end F1.R08

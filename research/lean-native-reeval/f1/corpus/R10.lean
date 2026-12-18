-- F1 corpus R-10 (expect: reject). A free variable of an unsupported type.
namespace F1.R10
def spec (x : BitVec 32) (b : Bool) : BitVec 32 := if b then x else x + 1
-- @frontend R10 spec
end F1.R10

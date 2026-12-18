-- F1 corpus R-01 (expect: reject). A local instance that redefines `+` on `BitVec 32`.
namespace F1.R01
section
local instance (priority := high) localSub : Add (BitVec 32) := ⟨fun a b => a - b⟩
def spec (x y : BitVec 32) : BitVec 32 := x + y
-- @frontend R01 spec
end
end F1.R01

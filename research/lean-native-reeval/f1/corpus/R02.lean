-- F1 corpus R-02 (expect: reject). `letI` binding a non-standard instance. (Review note: elaboration inlines it; the frontends see only the instance term.)
namespace F1.R02
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := ⟨BitVec.sub⟩
  x + y
-- @frontend R02 spec
end F1.R02

-- F1 corpus A-14 (expect: accept). `letI` / `haveI` that bind the standard instance. (Review note: elaboration inlines them, so the frontends never see a `letI`.)
namespace F1.A14
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := BitVec.instAdd
  haveI : XorOp (BitVec 32) := BitVec.instXorOp
  (x + y) ^^^ y
-- @frontend A14 spec
end F1.A14

-- F1 corpus A-03 (expect: accept). A `let` binding.
-- Variant `nested` (added, not pre-registered): a `let` inside an operand.
namespace F1.A03
def spec (x y : BitVec 32) : BitVec 32 :=
  let t := x + y
  let u := t ^^^ x
  u - y
def nested (x y : BitVec 32) : BitVec 32 := x + (let t := y * y; t ^^^ x)
-- @frontend A03 spec
-- @frontend+ A03nested nested
end F1.A03

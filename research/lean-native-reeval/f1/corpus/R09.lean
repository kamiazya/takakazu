-- F1 corpus R-09 (expect: reject). `sorry`.
-- Variant `op`: `sorry` as an operand. Variant `lit`: `sorry` under the literal form.
namespace F1.R09
set_option warn.sorry false in
def op (x : BitVec 32) : BitVec 32 := x + sorry
set_option warn.sorry false in
def lit (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 sorry
-- @frontend R09op op
-- @frontend R09lit lit
end F1.R09

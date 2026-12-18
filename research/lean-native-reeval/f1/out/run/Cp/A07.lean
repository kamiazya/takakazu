import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-07 (expect: accept). A structure with two `BitVec 32` fields and its projections.
-- Variant `inner` (added): the structure built and projected inside a body with BitVec 32
-- parameters.
namespace F1.A07
structure Pair where
  a : BitVec 32
  b : BitVec 32
def spec (p : Pair) : BitVec 32 := p.a + p.b
def inner (x y : BitVec 32) : BitVec 32 := let p : Pair := ⟨x, y⟩; p.a ^^^ p.b
cprime_frontend A07 from spec
#f1_report A07
cprime_frontend A07inner from inner
#f1_report A07inner
end F1.A07

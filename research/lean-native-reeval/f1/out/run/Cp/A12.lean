import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus A-12 (expect: accept). `mdata` around a supported node. A type ascription leaves no
-- `mdata` in Lean v4.36.0 (checked in scratch/probe runs, out/elab-forms.log), so `no_index`,
-- which does, is used; the ascription is kept as a second variant.
namespace F1.A12
def spec (x y : BitVec 32) : BitVec 32 := no_index (x + y) ^^^ y
def ascribed (x y : BitVec 32) : BitVec 32 := ((x + y : BitVec 32)) ^^^ y
cprime_frontend A12 from spec
#f1_report A12
cprime_frontend A12ascribed from ascribed
#f1_report A12ascribed
end F1.A12

import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-06 (expect: reject). An `opaque` / `axiom` constant in the body.
-- Variant `opq`: an opaque function applied to a parameter.
-- Variant `ax`: an axiom of type Nat under the literal form `BitVec.ofNat 32 _`.
-- Variant `opqlit` (added after the first run, diagnostic only; see REPORT.md): an opaque Nat
-- (compiled to its default value) under the same literal form.
namespace F1.R06
opaque secret : BitVec 32 → BitVec 32
axiom secretNat : Nat
opaque secretOpaqueNat : Nat
def opq (x : BitVec 32) : BitVec 32 := secret x + x
noncomputable def ax (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 secretNat
cprime_frontend R06opq from opq
#f1_report R06opq
cprime_frontend R06ax from ax
#f1_report R06ax
def opqlit (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 secretOpaqueNat
cprime_frontend R06opqlit from opqlit
#f1_report R06opqlit
end F1.R06

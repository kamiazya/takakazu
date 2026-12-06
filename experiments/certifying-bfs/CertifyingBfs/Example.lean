import CertifyingBfs.Bfs
import CertifyingBfs.Soundness

/-!
# A small example, evaluated at build time

The graph of 5 vertices with the edges `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`, `3 → 3` (a
self-loop), `1 → 3` again (a repeated edge) and `4 → 0`, from the source `0`: vertices 0 to 3
are reachable at distances 0, 1, 1, 2, and vertex 4 is not.
-/

namespace CertifyingBfs.Example

def g : Graph := ⟨5, [(0, 1), (0, 2), (1, 3), (2, 3), (3, 3), (1, 3), (4, 0)]⟩

/-- The certificate, written out (the BFS gives the same, below). -/
def cert : Cert :=
  { dist := #[some 0, some 1, some 1, some 2, none]
    parent := #[none, some 0, some 0, some 1, none]
    digest := bindingDigest g 0 }

/-- The structure of the certificate (conditions 1 to 6) is accepted, decided by the kernel. -/
theorem cert_core : checkCore g 0 cert = true := by decide

/-- `dist[3]` shifted to 3. -/
def shifted : Cert :=
  { cert with dist := #[some 0, some 1, some 1, some 3, none] }

/-- Vertex 4 claimed reachable through `0 → 4`, which is not an edge. -/
def unreachableClaimed : Cert :=
  { cert with dist := #[some 0, some 1, some 1, some 2, some 1],
              parent := #[none, some 0, some 0, some 1, some 0] }

/-- The shifted certificate is rejected, decided by the kernel. -/
theorem shifted_rejected : checkCore g 0 shifted = false := by decide

/-- The certificate that claims vertex 4 reachable is rejected, decided by the kernel. -/
theorem unreachable_claimed_rejected : checkCore g 0 unreachableClaimed = false := by decide

-- The digest and the full checker are evaluated by the compiled code at build time. The
-- digest is the one that Python's hashlib gives for the same bytes (check_vectors.py prints it,
-- and check.sh compares it with this value and with the Rust digest).
#guard bindingDigest g 0 = "ba6d2e0bcebd7fb54cf5fcce023ff360a97dbb77208acd1c72398d048af1ac2c"
#guard check g 0 cert
#guard bfs g 0 = some cert
#guard check g 1 cert = false
#guard check ⟨5, g.edges ++ [(3, 3)]⟩ 0 cert = false
#guard bfs ⟨0, []⟩ 0 = none

/-- From the soundness theorems: vertex 4 is not reachable from 0. -/
theorem four_unreachable (h : check g 0 cert = true) : ¬ Reachable g 0 4 :=
  (check_none_iff h 4).mp rfl

end CertifyingBfs.Example

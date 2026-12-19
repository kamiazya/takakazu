/-! Fixture E1: X1's `Pipe` model plus one named type (`Rejected`), so that type identity across crates can be
observed. Nothing in this file mentions a target, a crate, a buffer or a device. -/
namespace Pipe
/-- The error of `validate`: the offending value. -/
structure Rejected where
  value : BitVec 32
/-- Rotate left by 13 (closed shifts). Used only by `kernel`. -/
def rot13 (x : BitVec 32) : BitVec 32 := (x <<< 13) ||| (x >>> 19)
/-- Fold the high half into the low half. Used by `kernel` and `post`. -/
def fold16 (x : BitVec 32) : BitVec 32 := x ^^^ (x >>> 16)
/-- Rejects values whose top nibble is 0xF. -/
def validate (x : BitVec 32) : Except Rejected (BitVec 32) :=
  if x >>> 28 = 15 then .error ⟨x⟩ else .ok x
def pre (x : BitVec 32) : BitVec 32 := x ^^^ (x >>> 7)
/-- The elementwise kernel: one multiply-rotate-mix step with a key `k`. -/
def kernel (x k : BitVec 32) : BitVec 32 := fold16 (rot13 (x * 2654435761) + k) ^^^ (k <<< 1)
def post (x : BitVec 32) : BitVec 32 := fold16 x - (x >>> 11)
/-- The exported function. -/
def normalize (xs : Array (BitVec 32)) (k : BitVec 32) : Except Rejected (Array (BitVec 32)) :=
  (xs.mapM validate).map fun ys => ((ys.map pre).map fun x => kernel x k).map post
/-- Not used by the Export. -/
def legacy (x : BitVec 32) : BitVec 32 := x * 3
theorem pre_zero : pre 0 = 0 := by decide
end Pipe

import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
-- F1 corpus A-01 (expect: accept). BitVec 32 arithmetic and bitwise operations of the current
-- frontend (`Evidentc.Frontend.Term`): xor, and, or, not, add, sub, mul, div, rem, shl k, shr k,
-- rotl k (k a constant Nat), shlBy, shrBy.
-- Variant `subset` (added for diagnosis, not pre-registered): the same without the three
-- operations by a constant Nat.
namespace F1.A01
def spec (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z - (x ^^^ y)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  let c := (b <<< 3) ^^^ (b >>> 5) ^^^ b.rotateLeft 7
  (c <<< (x &&& 31)) + (c >>> (y &&& 31))
def subset (x y z : BitVec 32) : BitVec 32 :=
  let a := ((x + y) * z - (x ^^^ y)) ||| (~~~z &&& x)
  let b := (a / (y ||| 1)) % (z ||| 3)
  (b <<< (x &&& 31)) + (b >>> (y &&& 31))
cprime_frontend A01 from spec
cprime_frontend A01subset from subset
end F1.A01
-- F1 corpus A-02 (expect: accept). The same kind of operation written with `@HAdd.hAdd` and all
-- implicit arguments given.
namespace F1.A02
def spec (x y : BitVec 32) : BitVec 32 :=
  @HXor.hXor (BitVec 32) (BitVec 32) (BitVec 32) (@instHXorOfXorOp (BitVec 32) (@BitVec.instXorOp 32))
    (@HAdd.hAdd (BitVec 32) (BitVec 32) (BitVec 32) (@instHAdd (BitVec 32) (@BitVec.instAdd 32)) x y) y
cprime_frontend A02 from spec
end F1.A02
-- F1 corpus A-03 (expect: accept). A `let` binding.
-- Variant `nested` (added, not pre-registered): a `let` inside an operand.
namespace F1.A03
def spec (x y : BitVec 32) : BitVec 32 :=
  let t := x + y
  let u := t ^^^ x
  u - y
def nested (x y : BitVec 32) : BitVec 32 := x + (let t := y * y; t ^^^ x)
cprime_frontend A03 from spec
cprime_frontend A03nested from nested
end F1.A03
-- F1 corpus A-04 (expect: accept). A `have` used only in a proof position (its value is a proof
-- and the computation does not read it).
namespace F1.A04
def spec (x y : BitVec 32) : BitVec 32 :=
  have _h : x + y = y + x := BitVec.add_comm x y
  x + y
cprime_frontend A04 from spec
end F1.A04
-- F1 corpus A-05 (expect: accept). A `@[reducible]` alias of a supported operation.
namespace F1.A05
@[reducible] def bvAdd (x y : BitVec 32) : BitVec 32 := x + y
def spec (x y : BitVec 32) : BitVec 32 := bvAdd x y ^^^ y
cprime_frontend A05 from spec
end F1.A05
-- F1 corpus A-06 (expect: accept). A non-recursive auxiliary definition that is called.
namespace F1.A06
def aux (x : BitVec 32) : BitVec 32 := x ^^^ 0x5555
def spec (x y : BitVec 32) : BitVec 32 := aux x + y
cprime_frontend A06 from spec
end F1.A06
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
cprime_frontend A07inner from inner
end F1.A07
-- F1 corpus A-08 (expect: accept). Structural recursion over `Nat` with a fixed bound.
namespace F1.A08
def iterAdd : Nat → BitVec 32 → BitVec 32
  | 0, x => x
  | n + 1, x => iterAdd n (x + x)
def spec (x : BitVec 32) : BitVec 32 := iterAdd 3 x
cprime_frontend A08 from spec
end F1.A08
-- F1 corpus A-09 (expect: accept). An `implemented_by` replacement with a stated contract
-- (`contract`: the replacement equals the model).
namespace F1.A09
def fast (x : BitVec 32) : BitVec 32 := x * 2
@[implemented_by fast] def spec (x : BitVec 32) : BitVec 32 := x + x
theorem contract : fast = spec := by funext x; exact BitVec.mul_two
cprime_frontend A09 from spec
end F1.A09
-- F1 corpus A-10 (expect: accept). The M3 `Int` model: `sum4` at `Int` with Lean core's
-- instance (the same definition as `LeanNativeFrontend.Models.sum4`, copied).
namespace F1.A10
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
cprime_frontend A10 from @sum4 Int Int.instAdd
end F1.A10
-- F1 corpus A-11 (expect: accept). A coercion `Nat → Int` inserted by elaboration in the M3
-- model.
namespace F1.A11
def sum4 {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + d
def spec (a b c : Int) (n : Nat) : Int := sum4 a b c n
cprime_frontend A11 from spec
end F1.A11
-- F1 corpus A-12 (expect: accept). `mdata` around a supported node. A type ascription leaves no
-- `mdata` in Lean v4.36.0 (checked in scratch/probe runs, out/elab-forms.log), so `no_index`,
-- which does, is used; the ascription is kept as a second variant.
namespace F1.A12
def spec (x y : BitVec 32) : BitVec 32 := no_index (x + y) ^^^ y
def ascribed (x y : BitVec 32) : BitVec 32 := ((x + y : BitVec 32)) ^^^ y
cprime_frontend A12 from spec
cprime_frontend A12ascribed from ascribed
end F1.A12
-- F1 corpus A-13 (expect: accept). An `outParam` instance (`HAdd`, output type left to
-- instance resolution) resolved to the standard instance.
namespace F1.A13
def spec (x y : BitVec 32) := HAdd.hAdd x y
cprime_frontend A13 from spec
end F1.A13
-- F1 corpus A-14 (expect: accept). `letI` / `haveI` that bind the standard instance.
namespace F1.A14
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := BitVec.instAdd
  haveI : XorOp (BitVec 32) := BitVec.instXorOp
  (x + y) ^^^ y
cprime_frontend A14 from spec
end F1.A14
-- F1 corpus R-01 (expect: reject). A local instance that redefines `+` on `BitVec 32`.
namespace F1.R01
section
local instance (priority := high) localSub : Add (BitVec 32) := ⟨fun a b => a - b⟩
def spec (x y : BitVec 32) : BitVec 32 := x + y
cprime_frontend R01 from spec
end
end F1.R01
-- F1 corpus R-02 (expect: reject). `letI` binding a non-standard instance.
namespace F1.R02
def spec (x y : BitVec 32) : BitVec 32 :=
  letI : Add (BitVec 32) := ⟨BitVec.sub⟩
  x + y
cprime_frontend R02 from spec
end F1.R02
-- F1 corpus R-03 (expect: reject). A user type class whose method has the same name as a
-- supported operation (`HAdd.hAdd`, in another namespace), with the standard notation.
namespace F1.R03
class HAdd (α β : Type) (γ : outParam Type) where
  hAdd : α → β → γ
instance : HAdd (BitVec 32) (BitVec 32) (BitVec 32) := ⟨BitVec.sub⟩
def spec (x y : BitVec 32) : BitVec 32 := HAdd.hAdd x y
cprime_frontend R03 from spec
end F1.R03
-- F1 corpus R-04 (expect: reject). A definitionally equal but non-standard instance.
namespace F1.R04
def stdLike : Add (BitVec 32) := ⟨BitVec.add⟩
example : stdLike = BitVec.instAdd := rfl
def spec (x y : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ stdLike) x y
cprime_frontend R04 from spec
end F1.R04
-- F1 corpus R-05 (expect: reject). A coercion to a type with no realization (`Int → Float`).
-- Lean core has no coercion `Int → Float`, so a local one is declared; elaboration inserts it.
-- Variant `inner`: the coercion inside a body whose parameters and result are BitVec 32.
namespace F1.R05
section
local instance : Coe Int Float := ⟨Float.ofInt⟩
def spec (x : Int) : Float := x
def inner (x : BitVec 32) : BitVec 32 := x + (Float.toUInt32 (x.toInt : Float)).toBitVec
cprime_frontend R05 from spec
cprime_frontend R05inner from inner
end
end F1.R05
-- F1 corpus R-06 (expect: reject). An `opaque` / `axiom` constant in the body.
-- Variant `opq`: an opaque function applied to a parameter.
-- Variant `ax`: an axiom of type Nat under the literal form `BitVec.ofNat 32 _`.
namespace F1.R06
opaque secret : BitVec 32 → BitVec 32
axiom secretNat : Nat
def opq (x : BitVec 32) : BitVec 32 := secret x + x
noncomputable def ax (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 secretNat
cprime_frontend R06opq from opq
cprime_frontend R06ax from ax
end F1.R06
-- F1 corpus R-07 (expect: reject). Unbounded, well-founded recursion with no runtime
-- replacement.
namespace F1.R07
def spec (x : BitVec 32) : BitVec 32 := if h : x = 0 then 0 else spec (x >>> 1) + 1
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simp [h']))
  simp [BitVec.toNat_ushiftRight]; omega
cprime_frontend R07 from spec
end F1.R07
-- F1 corpus R-08 (expect: reject). `implemented_by` with no contract (here the replacement even
-- differs from the model).
namespace F1.R08
def impl (x : BitVec 32) : BitVec 32 := x * 3
@[implemented_by impl] def spec (x : BitVec 32) : BitVec 32 := x + x
cprime_frontend R08 from spec
end F1.R08
-- F1 corpus R-09 (expect: reject). `sorry`.
-- Variant `op`: `sorry` as an operand. Variant `lit`: `sorry` under the literal form.
namespace F1.R09
set_option warn.sorry false in
def op (x : BitVec 32) : BitVec 32 := x + sorry
set_option warn.sorry false in
def lit (x : BitVec 32) : BitVec 32 := x + BitVec.ofNat 32 sorry
cprime_frontend R09op from op
cprime_frontend R09lit from lit
end F1.R09
-- F1 corpus R-10 (expect: reject). A free variable of an unsupported type.
namespace F1.R10
def spec (x : BitVec 32) (b : Bool) : BitVec 32 := if b then x else x + 1
cprime_frontend R10 from spec
end F1.R10
-- F1 corpus R-11 (expect: reject). An operation of the same name on a different type
-- (`Nat.add` inside a BitVec 32 body).
namespace F1.R11
def spec (x y : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Nat.add x.toNat y.toNat)
cprime_frontend R11 from spec
end F1.R11

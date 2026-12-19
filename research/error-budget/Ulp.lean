/-!
# ULP errors do not add: a toy binary format, enumerated

A format with a 3-bit significand (`m ∈ [4, 8)` for normals), exponents `-4 .. 1`, subnormals
below `1/4`, largest finite value `14`. Values are integers in units of `2^-12`, so every sum,
difference and product of this study is exact before rounding. Signed; no NaN, no infinities:
an exact magnitude above `maxFin` is reported as overflow by `inRange` and excluded where
stated.

`ulp x` is the spacing of the format at the exact value `x` (the binade of `x`; the subnormal
spacing below `1/2`). "Within `n` ULP" is always measured at the exact value of the step.

Limits. Every figure here is about this toy format and does not carry over to binary32 (other
significand width, exponent range and subnormal range). Signed zero is not modelled (`0` has one
encoding). Overflow is not modelled as `±∞`: `rn` does not saturate and can return a value above
`maxFin` (for example `rn 61440 = 65536`, i.e. `15 ↦ 16` by ties-to-even, which is not a value of the format);
every enumeration excludes such cases through `inRange`. NaN is not modelled.
-/

namespace ToyUlp

def maxFin : Int := 57344          -- 14 = 7 * 2^1
def inRange (x : Int) : Bool := x.natAbs ≤ maxFin.natAbs

/-- Spacing at the exact value `x` (units of `2^-12`). -/
def ulp (x : Int) : Int :=
  let a := x.natAbs
  if a < 2048 then 256        -- below 1/2: binade [1/4,1/2) and the subnormals share 1/16
  else if a < 4096 then 512
  else if a < 8192 then 1024
  else if a < 16384 then 2048
  else if a < 32768 then 4096
  else 8192

/-- Round to nearest, ties to even, at the spacing of the exact value. -/
def rn (x : Int) : Int :=
  let u := (ulp x).toNat
  let a := x.natAbs
  let q := a / u
  let r := a % u
  let q' := if 2 * r < u then q else if 2 * r > u then q + 1 else (if q % 2 = 0 then q else q + 1)
  let m : Int := (q' * u : Nat)
  if x < 0 then -m else m

/-- `x` is a value of the format. -/
def repr (x : Int) : Bool := inRange x && x % ulp x == 0

/-- Within `n` ULP of the exact value `x`. -/
def withinUlp (n : Nat) (r x : Int) : Bool := (r - x).natAbs ≤ n * (ulp x).natAbs

/-- Positive values of the format: 3 subnormals and 24 normals. -/
def posVals : List Int := (List.range 225).map (fun k : Nat => (k : Int) * 256) |>.filter
  (fun x => 0 < x && repr x)

#guard posVals.length = 27
#guard posVals.all repr
-- `maxFin` is the largest value of the format on the grid below `2^16`, and the next spacing
-- step above it is out of range; `rn` itself does not saturate.
#guard (((List.range 300).map (fun k : Nat => (k : Int) * 256)).filter repr).getLast? == some maxFin
#guard maxFin % ulp maxFin == 0 && !repr (maxFin + ulp maxFin) && rn 61440 == 65536
  && !repr (rn 61440)
-- Ties go to the even multiple (`rn` is round-to-nearest-even), on both sides of zero and at
-- the two binade boundaries `1/2` and `4`.
#guard rn 18432 == 16384 && rn (-18432) == -16384 && rn 1920 == 2048 && rn 2304 == 2048
  && rn 2816 == 3072 && rn 20480 == 20480 && rn 22528 == 24576
-- `rn` returns a value of the format and is within 1/2 ULP, on every in-range exact value hit
-- below (sums, differences, products of format values); checked over a grid here.
#guard ((List.range 3585).map (fun k : Nat => (k : Int) * 16)).all
  (fun x => repr (rn x) && 2 * (rn x - x).natAbs ≤ (ulp x).natAbs)

/-! ## Counterexample 1: cancellation (kernel-checked) -/

/-- `fl(fl(4 + 1/2) - 4)`: the first step rounds the tie `4.5` to `4` (within 1/2 ULP), the
second step is exact, and the result `0` is 4 ULP from the exact `1/2`. Two steps, each within
1/2 ULP of its own exact result, end 4 ULP from the exact result. -/
theorem cancel_4ulp :
    let a : Int := 16384; let b : Int := 2048; let c : Int := 16384
    rn (a + b) = 16384 ∧ withinUlp 0 (rn (a + b)) (a + b) = false ∧ 2 * (rn (a + b) - (a + b)).natAbs ≤ (ulp (a + b)).natAbs
    ∧ rn (rn (a + b) - c) = rn (a + b) - c
    ∧ withinUlp 3 (rn (rn (a + b) - c)) (a + b - c) = false
    ∧ withinUlp 4 (rn (rn (a + b) - c)) (a + b - c) = true := by decide

/-! ## Exhaustive enumeration over positive format values -/

/-- Errors in units of `1/8` ULP of the exact result, to compare without division. -/
def eighths (r x : Int) : Nat := (8 * (r - x).natAbs + (ulp x).natAbs - 1) / (ulp x).natAbs

def triples : List (Int × Int × Int) :=
  posVals.flatMap fun a => posVals.flatMap fun b => posVals.map fun c => (a, b, c)

/-- Max error, in eighths of a ULP of the exact result, of `fl(fl(a+b)-c)` under RN. -/
def maxAddSub : Nat := triples.foldl (fun acc (a, b, c) =>
  if inRange (a + b) then max acc (eighths (rn (rn (a + b) - c)) (a + b - c)) else acc) 0

/-- Exact product in units of `2^-12`. -/
def mulE (a b : Int) : Int := a * b / 4096

/-- `x` is in the normal range of the format (magnitude at least `1/4`). -/
def normal (x : Int) : Bool := 1024 ≤ x.natAbs

/-- The conditions of an enumerated case of `fl(fl(a*b)*c)`: no overflow of any exact or
rounded value, and, when `onlyNormal`, every exact and intermediate value in the normal range. -/
def okMul (onlyNormal : Bool) (p r1 exact : Int) (c : Int) : Bool :=
  inRange p && inRange r1 && inRange exact && inRange (mulE r1 c) &&
  (!onlyNormal || (normal p && normal r1 && normal exact && normal (mulE r1 c)))

/-- Max error, in eighths of a ULP of the exact result, of `fl(fl(a*b)*c)` under RN. -/
def maxMulMul (onlyNormal : Bool) : Nat := triples.foldl (fun acc (a, b, c) =>
  let p := mulE a b
  let exact := (a * b * c) / (4096 * 4096)
  if okMul onlyNormal p (rn p) exact c then
    max acc (eighths (rn (mulE (rn p) c)) exact) else acc) 0

-- Every product of this study is an exact integer in units of `2^-12`.
#guard triples.all fun (a, b, c) =>
  (a * b) % 4096 == 0 && (rn (mulE a b) * c) % 4096 == 0 && (a * b * c) % (4096 * 4096) == 0

/-- Values of the format within 1 ULP of `x` (every choice a "within 1 ULP" step may make). -/
def within1 (x : Int) : List Int :=
  ((List.range 225).map (fun k : Nat => (k : Int) * 256)).filter
    (fun r => repr r && withinUlp 1 r x)

/-- Max error over every choice of two steps each within 1 ULP of its own exact result. -/
def maxMulMulAny (onlyNormal : Bool) : Nat := triples.foldl (fun acc (a, b, c) =>
  let p := mulE a b
  let exact := (a * b * c) / (4096 * 4096)
  (within1 p).foldl (fun acc r1 =>
    if okMul onlyNormal p r1 exact c then
      (within1 (mulE r1 c)).foldl (fun acc r2 => max acc (eighths r2 exact)) acc
    else acc) acc) 0

/-- Witnesses, all normal, of two steps each within 1 ULP ending above 2 ULP:
`(a, b, c, first rounded value, second rounded value)`. -/
def anyWitnesses : List (Int × Int × Int × Int × Int) := triples.flatMap fun (a, b, c) =>
  let p := mulE a b
  let exact := (a * b * c) / (4096 * 4096)
  (within1 p).flatMap fun r1 =>
    if okMul true p r1 exact c then
      ((within1 (mulE r1 c)).filter (fun r2 => eighths r2 exact > 16)).map
        fun r2 => (a, b, c, r1, r2)
    else []

#eval anyWitnesses.take 3

-- Pinned results of the enumeration (tests over the whole finite domain, not kernel proofs).
-- In eighths of a ULP of the exact result:
--   cancellation `fl(fl(a+b)-c)`, RN: 56 (7 ULP);
--   `fl(fl(a*b)*c)`, RN, subnormal intermediates allowed: 56 (7 ULP);
--   `fl(fl(a*b)*c)`, RN, everything normal: 7 (7/8 ULP, within 1/2 + 1/2 in this format);
--   `fl(fl(a*b)*c)`, any choice within 1 ULP, subnormals allowed: 121; all normal: 24 (3 ULP).
#guard (maxAddSub, maxMulMul false, maxMulMul true, maxMulMulAny false, maxMulMulAny true)
  == (56, 56, 7, 121, 24)

/-- **Binade boundary, kernel-checked, with a non-faithful first step**: `x = 1/4` (exact,
normal) times `c = 7/4`. The first step returns `5/16`, within 1 ULP of `1/4`, although `1/4`
is itself a value of the format: a faithful rounding would return `1/4` unchanged, so this step
is "within 1 ULP" and not faithful. `binade_faithful` is the witness with faithful steps; the exact second product `35/64` lies in the binade
above `1/2`, whose ULP is `1/8`, and the second step returns `5/8`, within 1 ULP of it. The exact
result `7/16` lies below `1/2`, with ULP `1/16`: the error `3/16` is 3 ULP, not 2. Every value
is normal and in range, and nothing cancels. -/
theorem binade_3ulp :
    let x : Int := 1024; let c : Int := 7168
    let r1 : Int := 1280; let r2 : Int := 2560
    (repr x && repr c && repr r1 && repr r2 && normal (x * c / 4096)
      && withinUlp 1 r1 x && withinUlp 1 r2 (mulE r1 c)
      && !withinUlp 2 r2 (mulE x c) && withinUlp 3 r2 (mulE x c)) = true := by decide

/-- The two format neighbours of `x` (round down and round up at the spacing of `x`); one value
when `x` is in the format. A faithful step returns one of them. -/
def faithful (x : Int) : List Int :=
  let u := ulp x
  let lo := (x / u) * u     -- `Int.div` rounds toward minus infinity for positive `u`
  if lo == x then [x] else [lo, lo + u]

/-- Max error over every choice of two faithful steps (subset of `maxMulMulAny`). -/
def maxMulMulFaithful (onlyNormal : Bool) : Nat := triples.foldl (fun acc (a, b, c) =>
  let p := mulE a b
  let exact := (a * b * c) / (4096 * 4096)
  (faithful p).foldl (fun acc r1 =>
    if okMul onlyNormal p r1 exact c then
      (faithful (mulE r1 c)).foldl (fun acc r2 => max acc (eighths r2 exact)) acc
    else acc) acc) 0

-- Faithful steps are within 1 ULP, and RN is one of the faithful choices, on the grid.
#guard ((List.range 3585).map (fun k : Nat => (k : Int) * 16)).all
  (fun x => (faithful x).all (fun r => repr r && withinUlp 1 r x) && (faithful x).contains (rn x))
-- Pinned (test over the whole finite domain): faithful steps, every product normal: 19/8 ULP.
#guard maxMulMulFaithful true == 19

/-- What `okMul`'s `inRange (mulE r1 c)` condition excludes: cases whose exact result and first
step are in range while the second exact product is above `maxFin`. A real format overflows
there (to `±∞`, or saturates); this model's `rn` does not, so the pinned maxima above happen to
be the same with or without these cases. The condition is kept so that every enumerated step
stays inside the format, and this count pins that it excludes something. -/
def excludedBySecondRange : Nat := triples.foldl (fun acc (a, b, c) =>
  let p := mulE a b
  let exact := (a * b * c) / (4096 * 4096)
  acc + ((within1 p).filter (fun r1 => inRange p && inRange r1 && inRange exact
    && !okMul false p r1 exact c)).length) 0

#guard excludedBySecondRange == 228

/-- **Binade boundary with faithful steps, kernel-checked**: `a = 3/16`, `b = 3/2`, `c = 7/4`.
`a * b = 9/32` is not in the format; the faithful first step returns its upper neighbour `5/16`.
`5/16 * 7/4 = 35/64` lies in the binade above `1/2` (ULP `1/8`); the faithful second step returns
`5/8`. The exact `63/128` lies below `1/2` (ULP `1/16`): the error `17/128` is 17/8 ULP, above
`1 + 1`. Every product is normal and in range; the input `a` itself is subnormal. -/
theorem binade_faithful :
    let a : Int := 768; let b : Int := 6144; let c : Int := 7168
    let r1 : Int := 1280; let r2 : Int := 2560
    (repr a && repr b && repr c && mulE a b == 1152 && !repr 1152
      && (faithful (mulE a b)).contains r1 && mulE r1 c == 2240 && (faithful 2240).contains r2
      && a * b * c / (4096 * 4096) == 2016 && okMul true (mulE a b) r1 2016 c
      && eighths r2 2016 == 17 && !withinUlp 2 r2 2016) = true := by decide

/-! ## Converting absolute bounds to ULP bounds -/

/-- On the normal range the spacing is between `ab x / 8` and `ab x / 4`. -/
theorem ulp_normal (x : Int) (h : 1024 ≤ x.natAbs) (h2 : x.natAbs < 65536) :
    x.natAbs < 8 * ulp x ∧ 4 * ulp x ≤ x.natAbs := by
  unfold ulp; simp only; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem ulp_pos (x : Int) : 256 ≤ ulp x := by
  unfold ulp; simp only; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- **Absolute to ULP**: an absolute error `e` is within `n` ULP at every exact value with
magnitude at least `L` (normal range) provided `8 * e ≤ n * L`. -/
theorem abs_to_ulp {x r : Int} {e n L : Nat} (hL : L ≤ x.natAbs) (h1 : 1024 ≤ x.natAbs)
    (h2 : x.natAbs < 65536) (he : (r - x).natAbs ≤ e) (hb : 8 * e ≤ n * L) :
    (r - x).natAbs ≤ n * (ulp x).natAbs := by
  have := ulp_normal x h1 h2
  have hu : x.natAbs < 8 * (ulp x).natAbs := by omega
  have : n * L ≤ n * (8 * (ulp x).natAbs) := Nat.mul_le_mul_left n (by omega)
  have : n * (8 * (ulp x).natAbs) = 8 * (n * (ulp x).natAbs) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n 8, Nat.mul_assoc]
  omega

/-- **ULP to absolute**: within `n` ULP at an exact value of magnitude at most `H` (normal range)
is within `n * H / 4` absolutely. -/
theorem ulp_to_abs {x r : Int} {n H : Nat} (hH : x.natAbs ≤ H) (h1 : 1024 ≤ x.natAbs)
    (h2 : x.natAbs < 65536) (hw : (r - x).natAbs ≤ n * (ulp x).natAbs) :
    4 * (r - x).natAbs ≤ n * H := by
  have := ulp_normal x h1 h2
  have : 4 * (ulp x).natAbs ≤ H := by omega
  have := Nat.mul_le_mul_left n this
  have : n * (4 * (ulp x).natAbs) = 4 * (n * (ulp x).natAbs) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n 4, Nat.mul_assoc]
  omega

/-- The same absolute error is a different number of ULP at different magnitudes, so without a
magnitude lower bound an absolute budget has no single ULP translation: `1/2` is 4 ULP at the
exact value `1/2` and 1/4 ULP at `8`. -/
theorem same_abs_different_ulp :
    withinUlp 3 (2048 + 2048) 2048 = false ∧
    withinUlp 4 (2048 + 2048) 2048 = true ∧
    4 * 2048 ≤ (ulp 32768).natAbs := by decide

end ToyUlp

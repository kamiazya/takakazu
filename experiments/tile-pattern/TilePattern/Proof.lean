import TilePattern.Masked

/-!
# The programs realize the models on every input

`programMasked_eval` proves that `programMasked` returns `referenceMasked` on every nine words,
and `program_eval` that `program` returns `reference` on every eight words. `programMasked_allOnes`
derives that, with the mask all ones and at most 32 channels, the masked program returns what
`program` returns, and `programMasked_unselected` that a byte of a channel the mask does not
select is returned unchanged.

The proofs run each program symbolically. One iteration of the loop is computed by the
definitions of the IR's semantics (`iterMasked`, `iterPlain`, by `rfl`): it ors into `acc` the
new byte `nvW` (or `nbW`) shifted by `(j << 3) & 24`, words of `BitVec 32` written as the
program writes them. The words are then related to the natural numbers of the models one
operation at a time (`BitVec.toNat_add`, `BitVec.toNat_udiv`, `BitVec.toNat_umod`,
`Nat.and_two_pow_sub_one_eq_mod`, `Nat.testBit_eq_decide_div_mod_eq`,
`Nat.two_pow_add_eq_or_of_lt`, all from Lean core) and `omega`. No proof here uses `bv_decide` or `native_decide`.
-/

namespace TilePattern

open Evidentc

/-! ## The words the programs compute -/

/-- `if d == 0 { 1 } else { d }`. -/
def nzW (d : BitVec 32) : BitVec 32 := if d == 0 then 1 else d

/-- The pattern cell `k` of the byte at offset `(w << 2) + j`. -/
def cellW (w channels width scale j : BitVec 32) : BitVec 32 :=
  ((w <<< 2) + j) / nzW channels % nzW width / nzW scale % 8 +
    ((w <<< 2) + j) / nzW channels / nzW width / nzW scale % 8 * 8

/-- The pattern bit of cell `k`, `0` or `1`. -/
def patBitW (g0 g1 k : BitVec 32) : BitVec 32 :=
  ((if k.ult 32 then g0 else g1) >>> ((~~~k) &&& 31).toNat) &&& 1

/-- Byte `j` of `word`. -/
def byteW (word j : BitVec 32) : BitVec 32 := (word >>> ((j <<< 3) &&& 24).toNat) &&& 0xFF

/-- The byte `v` raised by `a` (saturating at 255) where `bit` is not `0`, lowered (saturating
at 0) elsewhere. -/
def satW (bit v a : BitVec 32) : BitVec 32 :=
  if bit == 0 then (if v.ult a then 0 else v - a) else (if (v + a).ult 256 then v + a else 255)

/-- The new byte `j` of `program`. -/
def nbW (g0 g1 w channels width scale a word j : BitVec 32) : BitVec 32 :=
  satW (patBitW g0 g1 (cellW w channels width scale j)) (byteW word j) a

/-- The channel of the byte at offset `(w << 2) + j`. -/
def chanW (w channels j : BitVec 32) : BitVec 32 := ((w <<< 2) + j) % nzW channels

/-- The mask bit of channel `c`, `0` or `1`, as `maskBit` computes it. -/
def maskW (mask c : BitVec 32) : BitVec 32 :=
  if c.ult 32 then (mask >>> (c &&& 31).toNat) &&& 1 else 0

/-- The new byte `j` of `programMasked`. -/
def nvW (g0 g1 w channels mask width scale a word j : BitVec 32) : BitVec 32 :=
  if maskW mask (chanW w channels j) == 0 then byteW word j
  else nbW g0 g1 w channels width scale a word j

/-! ## One iteration of each loop -/

/-- The environment of `programMasked` in its loop, outside the body. -/
def envMasked (acc a g0 g1 w channels mask width scale amp word : BitVec 32) : Ir.Env :=
  [("acc", true, acc), ("a", true, a), ("g0", false, g0), ("g1", false, g1), ("w", false, w),
   ("channels", false, channels), ("mask", false, mask), ("width", false, width),
   ("scale", false, scale), ("amp", false, amp), ("word", false, word)]

/-- The environment of `program` in its loop, outside the body. -/
def envPlain (acc a g0 g1 w channels width scale amp word : BitVec 32) : Ir.Env :=
  [("acc", true, acc), ("a", true, a), ("g0", false, g0), ("g1", false, g1), ("w", false, w),
   ("channels", false, channels), ("width", false, width), ("scale", false, scale),
   ("amp", false, amp), ("word", false, word)]

/-- The loop body of `program`. -/
def plainBody : List Ir.Stmt := match program.body with
  | [_, _, .loop _ _ body] => body
  | _ => []

theorem iterMasked (acc a g0 g1 w channels mask width scale amp word : BitVec 32) (k : Nat) :
    Ir.loopIter "j" (byteStmts ++ maskedStmts maskBit) k
      (envMasked acc a g0 g1 w channels mask width scale amp word) =
    some (envMasked (acc ||| nvW g0 g1 w channels mask width scale a word (BitVec.ofNat 32 k) <<<
      ((BitVec.ofNat 32 k <<< 3) &&& 24).toNat) a g0 g1 w channels mask width scale amp word) :=
  rfl

theorem iterPlain (acc a g0 g1 w channels width scale amp word : BitVec 32) (k : Nat) :
    Ir.loopIter "j" plainBody k (envPlain acc a g0 g1 w channels width scale amp word) =
    some (envPlain (acc ||| nbW g0 g1 w channels width scale a word (BitVec.ofNat 32 k) <<<
      ((BitVec.ofNat 32 k <<< 3) &&& 24).toNat) a g0 g1 w channels width scale amp word) :=
  rfl

/-- The accumulator after `n` iterations: the new bytes `byte 0` to `byte (n - 1)` ored in at
their positions. -/
def accW (byte : BitVec 32 → BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => accW byte n ||| byte (BitVec.ofNat 32 n) <<< ((BitVec.ofNat 32 n <<< 3) &&& 24).toNat

theorem loopMasked (a g0 g1 w channels mask width scale amp word : BitVec 32) (n : Nat) :
    forRange (Ir.loopIter "j" (byteStmts ++ maskedStmts maskBit)) n
      (envMasked 0 a g0 g1 w channels mask width scale amp word) =
    some (envMasked (accW (nvW g0 g1 w channels mask width scale a word) n) a g0 g1 w channels
      mask width scale amp word) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forRange_succ, ih, Option.bind_some, iterMasked]; rfl

theorem loopPlain (a g0 g1 w channels width scale amp word : BitVec 32) (n : Nat) :
    forRange (Ir.loopIter "j" plainBody) n (envPlain 0 a g0 g1 w channels width scale amp word) =
    some (envPlain (accW (nbW g0 g1 w channels width scale a word) n) a g0 g1 w channels width
      scale amp word) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forRange_succ, ih, Option.bind_some, iterPlain]; rfl

/-! ## From words to natural numbers -/

theorem guard_pos (d : Nat) : 0 < guard d := by unfold guard; split <;> omega

theorem nzW_toNat (d : BitVec 32) : (nzW d).toNat = guard d.toNat := by
  unfold nzW guard
  by_cases h : d.toNat = 0
  · have : d = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; rfl
  · have hd : (d == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq]; simpa using h
    rw [hd, if_neg h]
    rfl

theorem offset_toNat (w : BitVec 32) (j : Nat) :
    ((w <<< 2) + BitVec.ofNat 32 j).toNat = (4 * w.toNat + j) % 2 ^ 32 := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The cell `k` of the model, from the offset `b`. -/
def cellOf (b channels width scale : Nat) : Nat :=
  b / guard channels % guard width / guard scale % 8 +
    8 * (b / guard channels / guard width / guard scale % 8)

theorem cellW_toNat (w channels width scale : BitVec 32) (j : Nat) :
    (cellW w channels width scale (BitVec.ofNat 32 j)).toNat =
      cellOf ((4 * w.toNat + j) % 2 ^ 32) channels.toNat width.toNat scale.toNat := by
  have hb := offset_toNat w j
  unfold cellW cellOf
  generalize (w <<< 2) + BitVec.ofNat 32 j = b at *
  have h8 : (8 : BitVec 32).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv, nzW_toNat,
    hb, h8, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem cellOf_lt (b channels width scale : Nat) : cellOf b channels width scale < 64 := by
  unfold cellOf; omega

theorem notAmount_toNat (k : BitVec 32) (hk : k.toNat < 64) :
    ((~~~k) &&& 31).toNat = if k.toNat < 32 then 31 - k.toNat else 63 - k.toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_not]
  have : (31 : BitVec 32).toNat = 2 ^ 5 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  split <;> omega

/-- Bit `n` of `g`, as the word `(g >> n) & 1`, is `0` exactly when the bit is clear. -/
theorem bitW_eq_zero (g : BitVec 32) (n : Nat) :
    ((g >>> n) &&& 1) = 0 ↔ g.toNat.testBit n = false := by
  rw [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have : (1 : BitVec 32).toNat = 1 := rfl
  rw [this, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp
  omega

/-- The same, as the comparison `== 0` that `select` makes. -/
theorem bitW_beq (g : BitVec 32) (n : Nat) : ((g >>> n) &&& 1 == 0) = !g.toNat.testBit n := by
  cases hb : g.toNat.testBit n
  · exact beq_iff_eq.mpr ((bitW_eq_zero g n).mpr hb)
  · exact beq_eq_false_iff_ne.mpr (fun e => by rw [(bitW_eq_zero g n).mp e] at hb; cases hb)

theorem patBitW_eq (g0 g1 k : BitVec 32) (hk : k.toNat < 64) :
    (patBitW g0 g1 k == 0) = !patternBit g0.toNat g1.toNat k.toNat := by
  unfold patBitW patternBit
  rw [notAmount_toNat k hk]
  by_cases h : k.toNat < 32
  · have hu : k.ult 32 = true := by rw [BitVec.ult_eq_decide]; simpa using h
    rw [if_pos h, if_pos h, hu, if_pos rfl]
    exact bitW_beq _ _
  · have hu : k.ult 32 = false := by rw [BitVec.ult_eq_decide]; simpa using h
    rw [if_neg h, if_neg h, hu, if_neg Bool.false_ne_true]
    exact bitW_beq _ _

theorem byteAmount_toNat (j : Nat) (hj : j < 4) :
    ((BitVec.ofNat 32 j <<< 3) &&& 24).toNat = 8 * j := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem byteW_toNat (word : BitVec 32) (j : Nat) (hj : j < 4) :
    (byteW word (BitVec.ofNat 32 j)).toNat = word.toNat / 2 ^ (8 * j) % 256 := by
  unfold byteW
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, byteAmount_toNat j hj]
  have : (0xFF : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem amp_toNat (amp : BitVec 32) : (amp &&& 0xFF).toNat = amp.toNat % 256 := by
  rw [BitVec.toNat_and]
  have : (0xFF : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem satW_toNat (bit v a : BitVec 32) (hv : v.toNat < 256) (ha : a.toNat < 256) :
    (satW bit v a).toNat =
      if bit == 0 then v.toNat - a.toNat else min (v.toNat + a.toNat) 255 := by
  unfold satW
  have hs : (v + a).toNat = v.toNat + a.toNat := by rw [BitVec.toNat_add]; omega
  cases bit == 0
  · simp only [Bool.false_eq_true, if_false, BitVec.ult_eq_decide, hs]
    have h256 : (256 : BitVec 32).toNat = 256 := rfl
    rw [h256]
    by_cases h : v.toNat + a.toNat < 256
    · simp [h, hs]; omega
    · simp [h]; omega
  · simp only [if_true, BitVec.ult_eq_decide]
    by_cases h : v.toNat < a.toNat
    · simp [h]; omega
    · simp [h, BitVec.toNat_sub]; omega

theorem nbW_toNat (g0 g1 w channels width scale amp word : BitVec 32) (j : Nat) (hj : j < 4) :
    (nbW g0 g1 w channels width scale (amp &&& 0xFF) word (BitVec.ofNat 32 j)).toNat =
      tileByte g0.toNat g1.toNat w.toNat channels.toNat width.toNat scale.toNat amp.toNat
        word.toNat j := by
  have hv := byteW_toNat word j hj
  have ha := amp_toNat amp
  unfold nbW
  rw [satW_toNat _ _ _ (by rw [hv]; omega) (by rw [ha]; omega),
    patBitW_eq _ _ _ (by rw [cellW_toNat]; exact cellOf_lt ..), cellW_toNat, hv, ha]
  unfold tileByte
  try simp only
  rw [cellOf]
  split <;> split <;> simp_all

theorem chanW_toNat (w channels : BitVec 32) (j : Nat) :
    (chanW w channels (BitVec.ofNat 32 j)).toNat = (4 * w.toNat + j) % 2 ^ 32 % guard channels.toNat := by
  unfold chanW
  rw [BitVec.toNat_umod, offset_toNat, nzW_toNat]

theorem maskW_eq (mask c : BitVec 32) : (maskW mask c == 0) = !channelOn mask.toNat c.toNat := by
  unfold maskW channelOn
  by_cases h : c.toNat < 32
  · have hu : c.ult 32 = true := by rw [BitVec.ult_eq_decide]; simpa using h
    have h31 : (c &&& 31).toNat = c.toNat := by
      rw [BitVec.toNat_and]
      have : (31 : BitVec 32).toNat = 2 ^ 5 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hu, if_pos rfl, h31, bitW_beq]
    simp [h]
  · have hu : c.ult 32 = false := by rw [BitVec.ult_eq_decide]; simpa using h
    rw [hu]
    simp [h]

theorem nvW_toNat (g0 g1 w channels mask width scale amp word : BitVec 32) (j : Nat)
    (hj : j < 4) :
    (nvW g0 g1 w channels mask width scale (amp &&& 0xFF) word (BitVec.ofNat 32 j)).toNat =
      tileByteMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat width.toNat scale.toNat
        amp.toNat word.toNat j := by
  unfold nvW tileByteMasked
  rw [maskW_eq, chanW_toNat]
  cases channelOn mask.toNat ((4 * w.toNat + j) % 2 ^ 32 % guard channels.toNat)
  · simp only [Bool.not_false, if_true, if_false, Bool.false_eq_true]
    exact byteW_toNat word j hj
  · simp only [Bool.not_true, if_true, if_false, Bool.false_eq_true]
    exact nbW_toNat g0 g1 w channels width scale amp word j hj

theorem tileByte_lt (g0 g1 w channels width scale amp word j : Nat) :
    tileByte g0 g1 w channels width scale amp word j < 256 := by
  unfold tileByte
  simp only
  split <;> omega

theorem tileByteMasked_lt (g0 g1 w channels mask width scale amp word j : Nat) :
    tileByteMasked g0 g1 w channels mask width scale amp word j < 256 := by
  unfold tileByteMasked
  split
  · exact tileByte_lt ..
  · omega

/-! ## The accumulator -/

/-- The sum of the first `n` bytes of `t` at their positions. -/
def partialSum (t : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + t j * 2 ^ (8 * j)) 0

theorem partialSum_succ (t : Nat → Nat) (n : Nat) :
    partialSum t (n + 1) = partialSum t n + t n * 2 ^ (8 * n) := by
  simp only [partialSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem partialSum_lt (t : Nat → Nat) (ht : ∀ j, t j < 256) (n : Nat) :
    partialSum t n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum_succ, Nat.mul_succ, Nat.pow_add]
    have h1 : t n * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (ht n))
    have : 2 ^ 8 = 256 := rfl
    omega

theorem accW_toNat (byte : BitVec 32 → BitVec 32) (t : Nat → Nat) (ht : ∀ j, t j < 256)
    (hb : ∀ j, j < 4 → (byte (BitVec.ofNat 32 j)).toNat = t j) (n : Nat) (hn : n ≤ 4) :
    (accW byte n).toNat = partialSum t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 4 := by omega
    rw [accW, partialSum_succ, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      byteAmount_toNat n hn', hb n hn', ih (by omega)]
    have hp := partialSum_lt t ht n
    have hlt : t n * 2 ^ (8 * n) < 2 ^ 32 := by
      have h1 : t n * 2 ^ (8 * n) < 256 * 2 ^ (8 * n) :=
        Nat.mul_lt_mul_of_pos_right (ht n) (Nat.two_pow_pos _)
      have h2 : 256 * 2 ^ (8 * n) ≤ 2 ^ 32 := by
        rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hp,
      Nat.add_comm, Nat.mul_comm]

/-! ## The programs -/

/-- `programMasked` returns `referenceMasked` on every nine words. -/
theorem programMasked_eval (g0 g1 w channels mask width scale amp word : BitVec 32) :
    programMasked.eval [g0, g1, w, channels, mask, width, scale, amp, word] =
      some (BitVec.ofNat 32 (referenceMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat
        width.toNat scale.toNat amp.toNat word.toNat)) := by
  have hp : programMasked.params.Nodup ∧
      [g0, g1, w, channels, mask, width, scale, amp, word].length = programMasked.params.length :=
    ⟨by decide, rfl⟩
  have hexec : Ir.execStmts (Ir.paramEnv programMasked.params
      [g0, g1, w, channels, mask, width, scale, amp, word]) programMasked.body =
      some (envMasked (accW (nvW g0 g1 w channels mask width scale (amp &&& 0xFF) word) 4)
        (amp &&& 0xFF) g0 g1 w channels mask width scale amp word) := by
    have hd : Ir.execStmts (Ir.paramEnv programMasked.params [g0, g1, w, channels, mask, width, scale, amp, word])
        [.decl "a" (.and (.var "amp") (.lit 0xFF)), .decl "acc" (.lit 0)] =
        some (envMasked 0 (amp &&& 0xFF) g0 g1 w channels mask width scale amp word) := rfl
    have hb : programMasked.body = [.decl "a" (.and (.var "amp") (.lit 0xFF)), .decl "acc" (.lit 0)] ++
        [.loop "j" 4 (byteStmts ++ maskedStmts maskBit)] := rfl
    rw [hb, Ir.execStmts_append, hd, Option.bind_some]
    simp only [Ir.execStmts]
    rw [Ir.Stmt.exec_loop, loopMasked]
    rfl
  rw [Ir.Program.eval, if_pos hp, hexec]
  show some (accW _ 4) = _
  apply congrArg some
  apply BitVec.eq_of_toNat_eq
  let t := tileByteMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat width.toNat
    scale.toNat amp.toNat word.toNat
  have ht : ∀ j, t j < 256 := fun j => tileByteMasked_lt ..
  rw [accW_toNat _ t ht (fun j hj => nvW_toNat g0 g1 w channels mask width scale amp word j hj) 4
    (by decide), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (partialSum_lt t ht 4)).symm

/-- `program` returns `reference` on every eight words. -/
theorem program_eval (g0 g1 w channels width scale amp word : BitVec 32) :
    program.eval [g0, g1, w, channels, width, scale, amp, word] =
      some (BitVec.ofNat 32 (reference g0.toNat g1.toNat w.toNat channels.toNat width.toNat
        scale.toNat amp.toNat word.toNat)) := by
  have hp : program.params.Nodup ∧
      [g0, g1, w, channels, width, scale, amp, word].length = program.params.length :=
    ⟨by decide, rfl⟩
  have hexec : Ir.execStmts (Ir.paramEnv program.params
      [g0, g1, w, channels, width, scale, amp, word]) program.body =
      some (envPlain (accW (nbW g0 g1 w channels width scale (amp &&& 0xFF) word) 4)
        (amp &&& 0xFF) g0 g1 w channels width scale amp word) := by
    have hd : Ir.execStmts (Ir.paramEnv program.params [g0, g1, w, channels, width, scale, amp, word])
        [.decl "a" (.and (.var "amp") (.lit 0xFF)), .decl "acc" (.lit 0)] =
        some (envPlain 0 (amp &&& 0xFF) g0 g1 w channels width scale amp word) := rfl
    have hb : program.body = [.decl "a" (.and (.var "amp") (.lit 0xFF)), .decl "acc" (.lit 0)] ++
        [.loop "j" 4 plainBody] := rfl
    rw [hb, Ir.execStmts_append, hd, Option.bind_some]
    simp only [Ir.execStmts]
    rw [Ir.Stmt.exec_loop, loopPlain]
    rfl
  rw [Ir.Program.eval, if_pos hp, hexec]
  show some (accW _ 4) = _
  apply congrArg some
  apply BitVec.eq_of_toNat_eq
  let t := tileByte g0.toNat g1.toNat w.toNat channels.toNat width.toNat scale.toNat amp.toNat
    word.toNat
  have ht : ∀ j, t j < 256 := fun j => tileByte_lt ..
  rw [accW_toNat _ t ht (fun j hj => nbW_toNat g0 g1 w channels width scale amp word j hj) 4
    (by decide), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (partialSum_lt t ht 4)).symm

/-! ## The mask all ones, and the channels it does not select -/

/-- With the mask all ones and at most 32 channels, every channel is selected, so the masked
model is the model of `tile_pattern_word`. -/
theorem referenceMasked_allOnes (g0 g1 w channels width scale amp word : Nat)
    (h : channels ≤ 32) :
    referenceMasked g0 g1 w channels (2 ^ 32 - 1) width scale amp word =
      reference g0 g1 w channels width scale amp word := by
  have hb : ∀ j, tileByteMasked g0 g1 w channels (2 ^ 32 - 1) width scale amp word j =
      tileByte g0 g1 w channels width scale amp word j := by
    intro j
    have hg : guard channels ≤ 32 := by unfold guard; split <;> omega
    have hc : (4 * w + j) % 2 ^ 32 % guard channels < 32 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (guard_pos channels)) hg
    unfold tileByteMasked channelOn
    rw [Nat.testBit_two_pow_sub_one]
    simp [hc]
  unfold referenceMasked reference
  simp only [hb]

/-- With the mask all ones and at most 32 channels, the masked program returns what `program`
returns. -/
theorem programMasked_allOnes (g0 g1 w channels width scale amp word : BitVec 32)
    (h : channels.toNat ≤ 32) :
    programMasked.eval [g0, g1, w, channels, 0xFFFFFFFF, width, scale, amp, word] =
      program.eval [g0, g1, w, channels, width, scale, amp, word] := by
  rw [programMasked_eval, program_eval]
  have : (0xFFFFFFFF : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  rw [this, referenceMasked_allOnes _ _ _ _ _ _ _ _ h]

/-- Byte `j` of the masked reference is the new byte `j`. -/
theorem referenceMasked_byte (g0 g1 w channels mask width scale amp word j : Nat) (hj : j < 4) :
    referenceMasked g0 g1 w channels mask width scale amp word / 2 ^ (8 * j) % 256 =
      tileByteMasked g0 g1 w channels mask width scale amp word j := by
  have h0 := tileByteMasked_lt g0 g1 w channels mask width scale amp word 0
  have h1 := tileByteMasked_lt g0 g1 w channels mask width scale amp word 1
  have h2 := tileByteMasked_lt g0 g1 w channels mask width scale amp word 2
  have h3 := tileByteMasked_lt g0 g1 w channels mask width scale amp word 3
  have hr : referenceMasked g0 g1 w channels mask width scale amp word =
      tileByteMasked g0 g1 w channels mask width scale amp word 0 +
      tileByteMasked g0 g1 w channels mask width scale amp word 1 * 256 +
      tileByteMasked g0 g1 w channels mask width scale amp word 2 * 65536 +
      tileByteMasked g0 g1 w channels mask width scale amp word 3 * 16777216 := by
    show partialSum _ 4 = _
    simp only [partialSum_succ]
    show 0 + _ * 1 + _ * 256 + _ * 65536 + _ * 16777216 = _
    omega
  rw [hr]
  match j, hj with
  | 0, _ => show (_ : Nat) / 1 % 256 = _; omega
  | 1, _ => show (_ : Nat) / 256 % 256 = _; omega
  | 2, _ => show (_ : Nat) / 65536 % 256 = _; omega
  | 3, _ => show (_ : Nat) / 16777216 % 256 = _; omega

/-- A byte of a channel that the mask does not select (a channel of 32 or more, or a clear bit)
is left unchanged by the masked model. -/
theorem referenceMasked_unselected (g0 g1 w channels mask width scale amp word j : Nat)
    (hj : j < 4) (h : channelOn mask ((4 * w + j) % 2 ^ 32 % guard channels) = false) :
    referenceMasked g0 g1 w channels mask width scale amp word / 2 ^ (8 * j) % 256 =
      word / 2 ^ (8 * j) % 256 := by
  rw [referenceMasked_byte _ _ _ _ _ _ _ _ _ _ hj]
  unfold tileByteMasked
  rw [h]
  rfl

/-- The masked program returns a word whose byte `j` is byte `j` of `word` wherever the mask
does not select the channel of that byte. -/
theorem programMasked_unselected (g0 g1 w channels mask width scale amp word : BitVec 32)
    (j : Nat) (hj : j < 4)
    (h : channelOn mask.toNat ((4 * w.toNat + j) % 2 ^ 32 % guard channels.toNat) = false) :
    ∃ r, programMasked.eval [g0, g1, w, channels, mask, width, scale, amp, word] = some r ∧
      r.toNat / 2 ^ (8 * j) % 256 = word.toNat / 2 ^ (8 * j) % 256 := by
  refine ⟨_, programMasked_eval .., ?_⟩
  have hlt : referenceMasked g0.toNat g1.toNat w.toNat channels.toNat mask.toNat width.toNat
      scale.toNat amp.toNat word.toNat < 2 ^ 32 :=
    partialSum_lt _ (fun j => tileByteMasked_lt ..) 4
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact referenceMasked_unselected _ _ _ _ _ _ _ _ _ _ hj h

end TilePattern

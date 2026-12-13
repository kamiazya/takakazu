import TilePattern.Pixel

/-!
# A reference host loop, and the word host it equals

The pixel function computes one pixel; a host calls it for every pixel of an image. This file
states that host as a model and proves it equal to a host of the masked word function, so that
what is left to assume about a real host is that it runs this loop.

An image is a list of bytes, `channels` bytes per pixel and `width` pixels per row, row after
row; a byte is read modulo 256, and a byte past the end of the list is read as `0`.

`hostPixel` visits the rows `y = 0..height-1` in order and, in each row, the pixels
`x = 0..width-1` in order, each once. For the pixel at `(x, y)` it packs the first
`min(channels, 4)` bytes into a word, little-endian, with the lanes past the pixel's last channel
`0` (`packPixel`); calls the pixel model with `x` and `y`; and writes back the pixel: lane `c` of
the result for a channel `c < 4`, and the byte as it was for a channel `c ≥ 4` (`writePixel`).

`hostWord` packs the image into words of four bytes, little-endian, a byte past the end of the
list read as `0`; calls the masked word model on every word `w` with its index; unpacks every result into four
bytes; and keeps the first `width · height · channels` of them. Both hosts return exactly that many
bytes: bytes of the input past them are not returned.

`hostPixel_eq_hostWord`: the two hosts return the same image on every image with
`width · height · channels ≤ 2^32`, when `channels ≤ 4` or `mask < 16`. The proof is the bridge of `TilePattern/Pixel.lean`
(`maskedByte_eq_pixelLane`, `maskedByte_highChannel`) applied at every offset, with the offset
of a byte split into its row, column and channel by the shape of the loops
(`getElem?_flatMap_uniform`).
-/

namespace TilePattern

/-! ## Bytes and words -/

/-- The byte at offset `b` of `img`, modulo 256; `0` past the end. -/
def byteAt (img : List Nat) (b : Nat) : Nat := img.getD b 0 % 256

theorem byteAt_lt (img : List Nat) (b : Nat) : byteAt img b < 256 := Nat.mod_lt _ (by decide)

/-- Byte `j < 4` of the word of four bytes `t 0 .. t 3` is `t j`. -/
theorem partialSum_byte (t : Nat → Nat) (ht : ∀ j, j < 4 → t j < 256) (j : Nat) (hj : j < 4) :
    partialSum t 4 / 2 ^ (8 * j) % 256 = t j := by
  have h0 := ht 0 (by decide)
  have h1 := ht 1 (by decide)
  have h2 := ht 2 (by decide)
  have h3 := ht 3 (by decide)
  have hr : partialSum t 4 = t 0 + t 1 * 256 + t 2 * 65536 + t 3 * 16777216 := by
    simp only [partialSum_succ]
    show 0 + _ * 1 + _ * 256 + _ * 65536 + _ * 16777216 = _
    omega
  rw [hr]
  match j, hj with
  | 0, _ => show (_ : Nat) / 1 % 256 = _; omega
  | 1, _ => show (_ : Nat) / 256 % 256 = _; omega
  | 2, _ => show (_ : Nat) / 65536 % 256 = _; omega
  | 3, _ => show (_ : Nat) / 16777216 % 256 = _; omega

/-! ## The pixel host -/

/-- The pixel at `(x, y)` packed into a word, little-endian: its first `min(channels, 4)` bytes,
and `0` in the lanes past its last channel. -/
def packPixel (img : List Nat) (channels width x y : Nat) : Nat :=
  partialSum (fun j => if j < channels then byteAt img ((y * width + x) * channels + j) else 0) 4

/-- Byte `c` of the pixel at `(x, y)` as the host writes it back: lane `c` of the pixel model
for `c < 4`, and the byte as it was otherwise. -/
def pixelByte (g0 g1 channels mask width scale amp : Nat) (img : List Nat) (y x c : Nat) : Nat :=
  if c < 4 then
    referencePixel g0 g1 x y mask scale amp (packPixel img channels width x y) / 2 ^ (8 * c) % 256
  else byteAt img ((y * width + x) * channels + c)

/-- The bytes of the pixel at `(x, y)` as the host writes them back. -/
def writePixel (g0 g1 channels mask width scale amp : Nat) (img : List Nat) (y x : Nat) :
    List Nat :=
  (List.range channels).map (pixelByte g0 g1 channels mask width scale amp img y x)

/-- The reference host loop: every row in order, every pixel of the row in order, each once. -/
def hostPixel (g0 g1 channels mask width height scale amp : Nat) (img : List Nat) : List Nat :=
  (List.range height).flatMap fun y =>
    (List.range width).flatMap fun x => writePixel g0 g1 channels mask width scale amp img y x

/-! ## The word host -/

/-- Word `w` of the image: the bytes `4w .. 4w + 3`, little-endian, `0` past the end. -/
def wordAt (img : List Nat) (w : Nat) : Nat := partialSum (fun i => byteAt img (4 * w + i)) 4

/-- The four bytes of a word, little-endian. -/
def unpack (word : Nat) : List Nat := (List.range 4).map fun i => word / 2 ^ (8 * i) % 256

/-- The word host: the masked word model on every word of the padded image, the results
unpacked, and the padding dropped. -/
def hostWord (g0 g1 channels mask width height scale amp : Nat) (img : List Nat) : List Nat :=
  let len := width * height * channels
  ((List.range ((len + 3) / 4)).flatMap fun w =>
    unpack (referenceMasked g0 g1 w channels mask width scale amp (wordAt img w))).take len

/-! ## Indexing a loop of blocks of one length -/

/-- Element `i` of the concatenation of blocks of length `k` is element `i % k` of block
`i / k`. -/
theorem getElem?_flatMap_uniform {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) (i : Nat) :
    (l.flatMap f)[i]? = l[i / k]?.bind fun a => (f a)[i % k]? := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hnil : ∀ a, f a = [] := fun a => List.eq_nil_of_length_eq_zero (hf a)
    simp [hnil]
    induction l <;> simp_all
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by rw [hf]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi]
      simp
    · have hk : k ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (by rw [hf]; exact hk), hf, ih]
      rw [Nat.div_eq_sub_div hk0 hk, Nat.mod_eq_sub_mod hk]
      simp

theorem length_writePixel (g0 g1 channels mask width scale amp : Nat) (img : List Nat)
    (y x : Nat) : (writePixel g0 g1 channels mask width scale amp img y x).length = channels := by
  simp [writePixel]

/-- A concatenation of blocks of length `k` has length `l.length * k`. -/
theorem length_flatMap_uniform {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_row (g0 g1 channels mask width scale amp : Nat) (img : List Nat) (y : Nat) :
    ((List.range width).flatMap fun x =>
      writePixel g0 g1 channels mask width scale amp img y x).length = channels * width := by
  rw [length_flatMap_uniform _ _ channels (length_writePixel _ _ _ _ _ _ _ _ _), List.length_range,
    Nat.mul_comm]

theorem length_hostPixel (g0 g1 channels mask width height scale amp : Nat) (img : List Nat) :
    (hostPixel g0 g1 channels mask width height scale amp img).length =
      width * height * channels := by
  unfold hostPixel
  rw [length_flatMap_uniform _ _ (channels * width) (length_row _ _ _ _ _ _ _ _),
    List.length_range, Nat.mul_comm width height, Nat.mul_assoc, Nat.mul_comm width channels]

/-- Byte `n` of the pixel host's image. -/
theorem hostPixel_getElem? (g0 g1 channels mask width height scale amp : Nat) (img : List Nat)
    (hc : 0 < channels) (hw : 0 < width) (n : Nat) :
    (hostPixel g0 g1 channels mask width height scale amp img)[n]? =
      if n < width * height * channels then
        some (pixelByte g0 g1 channels mask width scale amp img (n / channels / width)
          (n / channels % width) (n % channels))
      else none := by
  have hcw : 0 < channels * width := Nat.mul_pos hc hw
  unfold hostPixel
  rw [getElem?_flatMap_uniform _ _ (channels * width) (length_row _ _ _ _ _ _ _ _)]
  by_cases hn : n < width * height * channels
  · rw [if_pos hn]
    have hy : n / (channels * width) < height := by
      apply (Nat.div_lt_iff_lt_mul hcw).mpr
      rw [Nat.mul_comm width height, Nat.mul_assoc, Nat.mul_comm width channels] at hn
      exact hn
    have hr : n % (channels * width) < channels * width := Nat.mod_lt _ hcw
    rw [List.getElem?_range hy, Option.some_bind,
      getElem?_flatMap_uniform _ _ channels (length_writePixel _ _ _ _ _ _ _ _ _)]
    have hx : n % (channels * width) / channels < width := by
      rw [Nat.mod_mul_right_div_self]; exact Nat.mod_lt _ hw
    rw [List.getElem?_range hx, Option.some_bind]
    unfold writePixel
    rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hc), Option.map_some',
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul]
  · rw [if_neg hn]
    have hy : ¬ n / (channels * width) < height := by
      intro h
      apply hn
      have := (Nat.div_lt_iff_lt_mul hcw).mp h
      rw [Nat.mul_comm width height, Nat.mul_assoc, Nat.mul_comm width channels]
      exact this
    rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    rfl

/-- Byte `n` of the word host's image. -/
theorem hostWord_getElem? (g0 g1 channels mask width height scale amp : Nat) (img : List Nat)
    (n : Nat) :
    (hostWord g0 g1 channels mask width height scale amp img)[n]? =
      if n < width * height * channels then
        some (referenceMasked g0 g1 (n / 4) channels mask width scale amp (wordAt img (n / 4)) /
          2 ^ (8 * (n % 4)) % 256)
      else none := by
  unfold hostWord
  simp only []
  rw [List.getElem?_take]
  by_cases hn : n < width * height * channels
  · rw [if_pos hn, if_pos hn,
      getElem?_flatMap_uniform _ _ 4 (fun _ => by simp [unpack])]
    have hw : n / 4 < (width * height * channels + 3) / 4 := by
      generalize width * height * channels = L at hn ⊢; omega
    rw [List.getElem?_range hw, Option.some_bind]
    unfold unpack
    rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide)), Option.map_some']
  · rw [if_neg hn, if_neg hn]

/-- The byte at offset `b = (y · width + x) · channels + c` is the same in both hosts. -/
theorem pixelByte_eq_masked (g0 g1 channels mask width scale amp : Nat) (img : List Nat)
    (x y c : Nat) (hx : x < width) (hc : c < channels)
    (hb : (y * width + x) * channels + c < 2 ^ 32) (hm : channels ≤ 4 ∨ mask < 16) :
    pixelByte g0 g1 channels mask width scale amp img y x c =
      referenceMasked g0 g1 (((y * width + x) * channels + c) / 4) channels mask width scale amp
        (wordAt img (((y * width + x) * channels + c) / 4)) /
        2 ^ (8 * (((y * width + x) * channels + c) % 4)) % 256 := by
  have hword : ∀ b, wordAt img (b / 4) / 2 ^ (8 * (b % 4)) % 256 = byteAt img b := by
    intro b
    unfold wordAt
    rw [partialSum_byte _ (fun j _ => byteAt_lt img _) _ (Nat.mod_lt _ (by decide))]
    congr 1
    omega
  unfold pixelByte
  by_cases hc4 : c < 4
  · rw [if_pos hc4]
    have hpack : packPixel img channels width x y / 2 ^ (8 * c) % 256 =
        byteAt img ((y * width + x) * channels + c) := by
      unfold packPixel
      rw [partialSum_byte _ (fun j _ => by split <;> first | exact byteAt_lt img _ | decide) _ hc4,
        if_pos hc]
    exact (maskedByte_eq_pixelLane g0 g1 channels mask width scale amp x y c _ _ hx hc hc4 hb
      ((hword _).trans hpack.symm)).symm
  · rw [if_neg hc4]
    have hm16 : mask < 16 := by
      rcases hm with h | h
      · omega
      · exact h
    rw [maskedByte_highChannel g0 g1 channels mask width scale amp x y c _ hm16 hx hc
      (by omega) hb, hword]

/-- The reference host loop and the word host return the same image, byte for byte, on every
image with `width · height · channels ≤ 2^32`, when `channels ≤ 4` or `mask < 16`. -/
theorem hostPixel_eq_hostWord (g0 g1 channels mask width height scale amp : Nat)
    (img : List Nat) (hlen : width * height * channels ≤ 2 ^ 32)
    (hm : channels ≤ 4 ∨ mask < 16) :
    hostPixel g0 g1 channels mask width height scale amp img =
      hostWord g0 g1 channels mask width height scale amp img := by
  apply List.ext_getElem?
  intro n
  rw [hostWord_getElem?]
  by_cases hd : channels = 0 ∨ width = 0
  · have hz : width * height * channels = 0 := by
      rcases hd with h | h <;> simp [h]
    rw [hz, if_neg (Nat.not_lt_zero n),
      List.getElem?_eq_none (by rw [length_hostPixel, hz]; exact Nat.zero_le n)]
  have hc : 0 < channels := by omega
  have hw : 0 < width := by omega
  rw [hostPixel_getElem? _ _ _ _ _ _ _ _ _ hc hw]
  by_cases hn : n < width * height * channels
  · rw [if_pos hn, if_pos hn]
    have h1 : n / channels / width * width + n / channels % width = n / channels := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hb : (n / channels / width * width + n / channels % width) * channels + n % channels =
        n := by
      rw [h1, Nat.mul_comm]; exact Nat.div_add_mod n channels
    have h := pixelByte_eq_masked g0 g1 channels mask width scale amp img (n / channels % width)
      (n / channels / width) (n % channels) (Nat.mod_lt _ hw) (Nat.mod_lt _ hc)
      (by rw [hb]; exact Nat.lt_of_lt_of_le hn hlen) hm
    rw [hb] at h
    rw [h]
  · rw [if_neg hn, if_neg hn]

end TilePattern

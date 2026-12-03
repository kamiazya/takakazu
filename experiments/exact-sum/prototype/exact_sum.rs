//! An exact, order-independent sum of f32 values: a hand-written prototype of the accumulator
//! of the Lean model ExactSum (experiments/exact-sum). Not generated from the model and not
//! proven; checked against the model's test vectors and the host's f32 arithmetic by
//! vectors_cpu.rs.
//!
//! Every finite f32 value is an integer multiple of 2^-149. The accumulator holds the exact sum
//! of the finite inputs in units of 2^-149 as ten u32 words, least significant first, in
//! two's complement modulo 2^320, and five flags (bit 0 a NaN, bit 1 +inf, bit 2 -inf, bit 3
//! an input, bit 4 an input that is not -0). For at most 2^42 inputs in total the words hold
//! the exact sum (ExactSum.capacity). Merging two accumulators adds the words with a carry
//! chain and ors the flags, which is associative and commutative, so any order and any
//! partition of the inputs gives the same words (ExactSum.Tree.reduceBounded_perm, about the
//! model). `round` rounds once to nearest, ties to even, with the policy for NaN, infinities
//! and the sign of zero of ExactSum.reproSum.

/// The number of u32 words.
pub const LIMBS: usize = 10;
/// The number of inputs for which the words are proven to hold the exact sum in the model.
pub const CAPACITY: u64 = 1 << 42;

const NAN_FLAG: u32 = 1;
const POS_INF_FLAG: u32 = 2;
const NEG_INF_FLAG: u32 = 4;
const SEEN_FLAG: u32 = 8;
const NON_NEG_ZERO_FLAG: u32 = 16;

/// The words and the flags of an exact sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Acc {
    pub words: [u32; LIMBS],
    pub flags: u32,
}

impl Default for Acc {
    fn default() -> Self {
        Acc::ZERO
    }
}

/// Adds `v` into the words from word `i` up, with a carry to the end (the carry out of the
/// last word is dropped: the words are modulo 2^320).
fn add_at(words: &mut [u32; LIMBS], i: usize, v: u32) {
    let mut carry = v as u64;
    let mut k = i;
    while carry != 0 && k < LIMBS {
        let t = words[k] as u64 + carry;
        words[k] = t as u32;
        carry = t >> 32;
        k += 1;
    }
}

/// Subtracts `v` from the words from word `i` up, with a borrow to the end.
fn sub_at(words: &mut [u32; LIMBS], i: usize, v: u32) {
    let mut borrow = v;
    let mut k = i;
    while borrow != 0 && k < LIMBS {
        let (t, under) = words[k].overflowing_sub(borrow);
        words[k] = t;
        borrow = under as u32;
        k += 1;
    }
}

/// Bit `k` of the words.
fn bit(words: &[u32; LIMBS], k: usize) -> bool {
    (words[k / 32] >> (k % 32)) & 1 == 1
}

/// Whether any of the bits 0 to k - 1 of the words is set.
fn any_below(words: &[u32; LIMBS], k: usize) -> bool {
    let full = k / 32;
    let part = k % 32;
    words[..full].iter().any(|&w| w != 0) || (part != 0 && words[full] & ((1u32 << part) - 1) != 0)
}

/// The 32 bits of the words from bit `k` up (zeros above the top).
fn bits_from(words: &[u32; LIMBS], k: usize) -> u32 {
    let i = k / 32;
    let b = k % 32;
    let lo = words[i] >> b;
    let hi = if b != 0 && i + 1 < LIMBS { words[i + 1] << (32 - b) } else { 0 };
    lo | hi
}

impl Acc {
    /// The accumulator of no input.
    pub const ZERO: Acc = Acc { words: [0; LIMBS], flags: 0 };

    /// Adds one input.
    pub fn push(&mut self, x: f32) {
        let bits = x.to_bits();
        let sign = bits >> 31;
        let e = (bits >> 23) & 0xFF;
        let t = bits & 0x7F_FFFF;
        self.flags |= SEEN_FLAG;
        if bits != 0x8000_0000 {
            self.flags |= NON_NEG_ZERO_FLAG;
        }
        if e == 0xFF {
            self.flags |= if t != 0 {
                NAN_FLAG
            } else if sign == 1 {
                NEG_INF_FLAG
            } else {
                POS_INF_FLAG
            };
            return;
        }
        // The value is m * 2^shift units of 2^-149, m < 2^24, shift <= 253.
        let (m, shift) = if e == 0 { (t, 0) } else { (t | 0x80_0000, (e - 1) as usize) };
        let i = shift / 32;
        let b = shift % 32;
        let lo = m << b;
        let hi = if b == 0 { 0 } else { m >> (32 - b) };
        if sign == 0 {
            add_at(&mut self.words, i, lo);
            add_at(&mut self.words, i + 1, hi);
        } else {
            sub_at(&mut self.words, i, lo);
            sub_at(&mut self.words, i + 1, hi);
        }
    }

    /// Adds every input of a slice, in order.
    pub fn extend_from_slice(&mut self, xs: &[f32]) {
        for &x in xs {
            self.push(x);
        }
    }

    /// Adds the inputs of another accumulator: the words with a carry chain, the flags or-ed.
    pub fn merge(&mut self, other: &Acc) {
        let mut carry = 0u64;
        for k in 0..LIMBS {
            let t = self.words[k] as u64 + other.words[k] as u64 + carry;
            self.words[k] = t as u32;
            carry = t >> 32;
        }
        self.flags |= other.flags;
    }

    /// Rounds the exact sum once to f32, to nearest, ties to even, with the policy for NaN,
    /// infinities and the sign of zero. Requires at most CAPACITY inputs in total.
    pub fn round(&self) -> f32 {
        let f = self.flags;
        if f & NAN_FLAG != 0 || (f & POS_INF_FLAG != 0 && f & NEG_INF_FLAG != 0) {
            return f32::from_bits(0x7FC0_0000);
        }
        if f & POS_INF_FLAG != 0 {
            return f32::from_bits(0x7F80_0000);
        }
        if f & NEG_INF_FLAG != 0 {
            return f32::from_bits(0xFF80_0000);
        }
        let negative = self.words[LIMBS - 1] >> 31 == 1;
        let mut mag = self.words;
        if negative {
            // Two's complement negation: invert and add one.
            for w in mag.iter_mut() {
                *w = !*w;
            }
            add_at(&mut mag, 0, 1);
        }
        let top = match mag.iter().rposition(|&w| w != 0) {
            None => {
                let neg_zero = f & SEEN_FLAG != 0 && f & NON_NEG_ZERO_FLAG == 0;
                return f32::from_bits(if neg_zero { 0x8000_0000 } else { 0 });
            }
            Some(i) => i,
        };
        // log2 of the magnitude, and the number of bits below the 24-bit significand.
        let log2 = 32 * top + 31 - mag[top].leading_zeros() as usize;
        let s = log2.saturating_sub(23);
        let m0 = bits_from(&mag, s) & 0xFF_FFFF;
        let round_bit = s != 0 && bit(&mag, s - 1);
        let sticky = s > 1 && any_below(&mag, s - 1);
        let m = if round_bit && (sticky || m0 & 1 == 1) { m0 + 1 } else { m0 };
        // s <= 296, so s * 2^23 + m fits in a u32.
        let magnitude = ((s as u32) << 23).wrapping_add(m).min(0x7F80_0000);
        f32::from_bits(((negative as u32) << 31) | magnitude)
    }
}

/// The exact sum of a slice, rounded once (ExactSum.reproSum in the model).
pub fn exact_sum(xs: &[f32]) -> f32 {
    let mut acc = Acc::ZERO;
    acc.extend_from_slice(xs);
    acc.round()
}

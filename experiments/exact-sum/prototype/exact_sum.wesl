// An exact, order-independent sum of f32 values on a GPU: a hand-written prototype of the
// accumulator of the Lean model ExactSum (experiments/exact-sum), and the same algorithm as
// prototype/exact_sum.rs. Not generated from the model and not proven; tested (see the
// experiment's README). Plain WGSL: no WESL-only syntax.
//
// Inputs are f32 bit patterns in `input`. The accumulator holds the exact sum of the finite
// inputs in units of 2^-149 as ten u32 words, least significant first, two's complement modulo
// 2^320, and five flags (bit 0 a NaN, bit 1 +inf, bit 2 -inf, bit 3 an input, bit 4 an input
// that is not -0); for at most 2^42 inputs the words hold the exact sum. Merging two
// accumulators adds the words with a carry chain and ors the flags, so any partition of the
// inputs over invocations and workgroups gives the same words.
//
// Two passes. `partial_sums`: workgroup g accumulates inputs [g * per_group, (g + 1) *
// per_group), each invocation a strided subset, then merges the 64 accumulators as a tree in
// workgroup memory and writes 11 words (10 words, flags) to partials[11 g ..]. `finish`: one
// invocation merges the `groups` partial accumulators and writes 12 words to `result`: the
// words, the flags, and the sum rounded once to f32 (to nearest, ties to even) with the policy
// for NaN, infinities and the sign of zero.

struct Params {
  n: u32,
  per_group: u32,
  groups: u32,
  pad: u32,
}

struct Acc {
  w: array<u32, 10>,
  flags: u32,
}

@group(0) @binding(0) var<storage, read> input: array<u32>;
@group(0) @binding(1) var<storage, read_write> partials: array<u32>;
@group(0) @binding(2) var<storage, read_write> result: array<u32>;
@group(0) @binding(3) var<uniform> params: Params;

const LIMBS: u32 = 10u;
const WG: u32 = 64u;

var<workgroup> tile: array<Acc, 64>;

fn acc_zero() -> Acc {
  return Acc(array<u32, 10>(0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u), 0u);
}

// Adds v into the words from word i up, with a carry to the end.
fn add_at(a: ptr<function, Acc>, i: u32, v: u32) {
  var carry = v;
  var k = i;
  loop {
    if carry == 0u || k >= LIMBS {
      break;
    }
    let t = (*a).w[k] + carry;
    carry = select(0u, 1u, t < carry);
    (*a).w[k] = t;
    k = k + 1u;
  }
}

// Subtracts v from the words from word i up, with a borrow to the end.
fn sub_at(a: ptr<function, Acc>, i: u32, v: u32) {
  var borrow = v;
  var k = i;
  loop {
    if borrow == 0u || k >= LIMBS {
      break;
    }
    let old = (*a).w[k];
    (*a).w[k] = old - borrow;
    borrow = select(0u, 1u, old < borrow);
    k = k + 1u;
  }
}

fn push(a: ptr<function, Acc>, bits: u32) {
  let sign = bits >> 31u;
  let e = (bits >> 23u) & 0xFFu;
  let t = bits & 0x7FFFFFu;
  (*a).flags = (*a).flags | 8u;
  if bits != 0x80000000u {
    (*a).flags = (*a).flags | 16u;
  }
  if e == 0xFFu {
    if t != 0u {
      (*a).flags = (*a).flags | 1u;
    } else if sign == 1u {
      (*a).flags = (*a).flags | 4u;
    } else {
      (*a).flags = (*a).flags | 2u;
    }
    return;
  }
  // The value is m * 2^shift units of 2^-149, m < 2^24, shift <= 253.
  var m = t;
  var shift = 0u;
  if e != 0u {
    m = t | 0x800000u;
    shift = e - 1u;
  }
  let i = shift / 32u;
  let b = shift % 32u;
  let lo = m << b;
  var hi = 0u;
  if b != 0u {
    hi = m >> (32u - b);
  }
  if sign == 0u {
    add_at(a, i, lo);
    add_at(a, i + 1u, hi);
  } else {
    sub_at(a, i, lo);
    sub_at(a, i + 1u, hi);
  }
}

// The accumulator of the inputs of a and of b.
fn merge(a: Acc, b: Acc) -> Acc {
  var r = a;
  var x = b;
  var carry = 0u;
  for (var k = 0u; k < LIMBS; k = k + 1u) {
    let s = r.w[k] + x.w[k];
    let c1 = select(0u, 1u, s < x.w[k]);
    let t = s + carry;
    let c2 = select(0u, 1u, t < carry);
    r.w[k] = t;
    carry = c1 + c2;
  }
  r.flags = r.flags | x.flags;
  return r;
}

// Bit k of the words.
fn bit_at(a: ptr<function, Acc>, k: u32) -> bool {
  return (((*a).w[k / 32u] >> (k % 32u)) & 1u) == 1u;
}

// Whether any of the bits 0 to k - 1 of the words is set.
fn any_below(a: ptr<function, Acc>, k: u32) -> bool {
  let full = k / 32u;
  let part = k % 32u;
  var any = false;
  for (var j = 0u; j < full; j = j + 1u) {
    any = any || (*a).w[j] != 0u;
  }
  if part != 0u {
    any = any || ((*a).w[full] & ((1u << part) - 1u)) != 0u;
  }
  return any;
}

// The 32 bits of the words from bit k up.
fn bits_from(a: ptr<function, Acc>, k: u32) -> u32 {
  let i = k / 32u;
  let b = k % 32u;
  var r = (*a).w[i] >> b;
  if b != 0u && i + 1u < LIMBS {
    r = r | ((*a).w[i + 1u] << (32u - b));
  }
  return r;
}

// The sum rounded once to f32 bits.
fn round_acc(acc: Acc) -> u32 {
  let f = acc.flags;
  if (f & 1u) != 0u || ((f & 2u) != 0u && (f & 4u) != 0u) {
    return 0x7FC00000u;
  }
  if (f & 2u) != 0u {
    return 0x7F800000u;
  }
  if (f & 4u) != 0u {
    return 0xFF800000u;
  }
  var mag = acc;
  let negative = (acc.w[LIMBS - 1u] >> 31u) == 1u;
  if negative {
    for (var k = 0u; k < LIMBS; k = k + 1u) {
      mag.w[k] = ~mag.w[k];
    }
    add_at(&mag, 0u, 1u);
  }
  var top = LIMBS;
  for (var k = 0u; k < LIMBS; k = k + 1u) {
    if mag.w[k] != 0u {
      top = k;
    }
  }
  if top == LIMBS {
    if (f & 8u) != 0u && (f & 16u) == 0u {
      return 0x80000000u;
    }
    return 0u;
  }
  let log2 = 32u * top + 31u - countLeadingZeros(mag.w[top]);
  var s = 0u;
  if log2 > 23u {
    s = log2 - 23u;
  }
  let m0 = bits_from(&mag, s) & 0xFFFFFFu;
  let round_bit = s != 0u && bit_at(&mag, s - 1u);
  let sticky = s > 1u && any_below(&mag, s - 1u);
  var m = m0;
  if round_bit && (sticky || (m0 & 1u) == 1u) {
    m = m0 + 1u;
  }
  let magnitude = min((s << 23u) + m, 0x7F800000u);
  return (select(0u, 1u, negative) << 31u) | magnitude;
}

@compute @workgroup_size(64)
fn partial_sums(@builtin(workgroup_id) wid: vec3<u32>,
                @builtin(local_invocation_index) lid: u32) {
  let g = wid.x;
  let start = g * params.per_group;
  let end = min(start + params.per_group, params.n);
  var a = acc_zero();
  for (var i = start + lid; i < end; i = i + WG) {
    push(&a, input[i]);
  }
  tile[lid] = a;
  workgroupBarrier();
  for (var stride = WG / 2u; stride > 0u; stride = stride / 2u) {
    if lid < stride {
      tile[lid] = merge(tile[lid], tile[lid + stride]);
    }
    workgroupBarrier();
  }
  if lid == 0u {
    let r = tile[0];
    for (var k = 0u; k < LIMBS; k = k + 1u) {
      partials[11u * g + k] = r.w[k];
    }
    partials[11u * g + 10u] = r.flags;
  }
}

@compute @workgroup_size(1)
fn finish() {
  var a = acc_zero();
  for (var g = 0u; g < params.groups; g = g + 1u) {
    var p = acc_zero();
    for (var k = 0u; k < LIMBS; k = k + 1u) {
      p.w[k] = partials[11u * g + k];
    }
    p.flags = partials[11u * g + 10u];
    a = merge(a, p);
  }
  for (var k = 0u; k < LIMBS; k = k + 1u) {
    result[k] = a.w[k];
  }
  result[10] = a.flags;
  result[11] = round_acc(a);
}

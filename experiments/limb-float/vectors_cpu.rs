// Tests the emitted Rust of experiments/limb-float on the CPU (crate `limb_float`, built from
// the emitted out/limb_float.rs).
//
// Usage: vectors_cpu VECTORS_FILE
//
// 1. Against the vectors of `lake exe generate vectors`: every line
//    `mul A_HI A_LO B_HI B_LO = R_HI R_LO` (u32 words of eight hexadecimal digits) must hold
//    for the compiled function mul_f64_words, which returns [hi, lo].
// 2. Against the f64 multiplication of Rust, f64::from_bits(a) * f64::from_bits(b), on the
//    first 2^20 pairs in the domain of a pseudo-random sequence (splitmix64, four outputs for
//    each candidate pair) in the six families of the vectors: uniform fields; fraction fields
//    of few bits; ties with a product of 105 bits; ties with a product of 106 bits; exponent
//    fields around the lower boundary of the domain; and around the upper boundary. The domain
//    is decided here with u128 arithmetic on the fields, not with the function under test and
//    not with f64. A test, not a proof.
//
// For the vectors and for the pairs of 2. it prints how many are ties, round up with a carry
// out of a lower word 0xFFFFFFFF, round the significand up to 2^53, and have a result in the
// smallest normal or in the largest finite binade (of the expected result: the vector, or the
// f64 product); check.sh requires minimum counts. A vector outside the domain is an input
// error.
//
// Exit code 0 if every comparison held, 1 otherwise, 2 on a usage or input error.
use std::process::exit;

use limb_float::mul_f64_words;

const REFERENCE_COUNT: u64 = 1 << 20;

fn call(a: u64, b: u64) -> u64 {
    let [hi, lo] = mul_f64_words((a >> 32) as u32, a as u32, (b >> 32) as u32, b as u32);
    (u64::from(hi) << 32) | u64::from(lo)
}

/// Whether the pair is in the domain: both exponent fields from 1 to 2046; the exact product
/// at least 2^-1022; and the product rounded to 53 significant bits, to nearest with ties to
/// even, below 2^1024.
fn in_domain(a: u64, b: u64) -> bool {
    let (ea, eb) = ((a >> 52) & 0x7ff, (b >> 52) & 0x7ff);
    if ea == 0 || ea == 0x7ff || eb == 0 || eb == 0x7ff {
        return false;
    }
    let frac = (1u64 << 52) - 1;
    let p = u128::from((1 << 52) | (a & frac)) * u128::from((1 << 52) | (b & frac));
    // p has 105 or 106 bits: its value is p * 2^(ea + eb - 2150).
    let n = (p >> 105) as u64;
    if ea + eb + n < 1024 {
        return false;
    }
    let shift = 52 + n;
    let (q, rest, half) = (p >> shift, p & ((1 << shift) - 1), 1u128 << (shift - 1));
    let up = rest > half || (rest == half && q & 1 == 1);
    let carry = u64::from(up && q + 1 == 1 << 53);
    ea + eb + n + carry <= 3069
}

/// Counts of the pairs in the domain that are of a kind which a change of the function, or of
/// the generation of the operands, could lose without any other count changing.
#[derive(Default)]
struct Families {
    /// The remainder of the product of the significands is exactly half a unit.
    ties: u64,
    /// Rounded up from a quotient whose lower word is 0xFFFFFFFF.
    word_carries: u64,
    /// The significand rounds up to 2^53.
    carry_outs: u64,
    /// The expected result has the exponent field 1.
    smallest_binade: u64,
    /// The expected result has the exponent field 2046.
    largest_binade: u64,
}

impl Families {
    /// Counts the pair (a, b), which is in the domain, with the expected bits `want`.
    fn add(&mut self, a: u64, b: u64, want: u64) {
        let frac = (1u64 << 52) - 1;
        let p = u128::from((1 << 52) | (a & frac)) * u128::from((1 << 52) | (b & frac));
        let shift = 52 + (p >> 105) as u64;
        let (q, rest, half) = (p >> shift, p & ((1 << shift) - 1), 1u128 << (shift - 1));
        let up = rest > half || (rest == half && q & 1 == 1);
        self.ties += u64::from(rest == half);
        self.word_carries += u64::from(up && q & 0xffff_ffff == 0xffff_ffff);
        self.carry_outs += u64::from(up && q + 1 == 1 << 53);
        self.smallest_binade += u64::from((want >> 52) & 0x7ff == 1);
        self.largest_binade += u64::from((want >> 52) & 0x7ff == 2046);
    }

    fn print(&self, of: &str) {
        println!(
            "families of the {of}: {} ties, {} word carries, {} significand carry-outs, {} in the smallest normal binade, {} in the largest finite binade",
            self.ties, self.word_carries, self.carry_outs, self.smallest_binade, self.largest_binade
        );
    }
}

/// SplitMix64, to spread the inputs.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn bits(s: u64, e: u64, t: u64) -> u64 {
    ((s & 1) << 63) | ((e & 0x7ff) << 52) | (t & ((1 << 52) - 1))
}

/// One candidate pair, in the family `n % 6`.
fn candidate(n: u64, r: [u64; 4]) -> (u64, u64) {
    let (sa, sb) = (r[2] >> 60, r[3] >> 60);
    let (ea, eb) = (1 + r[2] % 2046, 1 + r[3] % 2046);
    match n % 6 {
        0 => (bits(sa, ea, r[0]), bits(sb, eb, r[1])),
        1 => {
            let (ka, kb) = ((r[2] >> 20) % 13, (r[3] >> 20) % 13);
            let top = |x: u64, k: u64| (x % (1 << k)) << (52 - k);
            (bits(sa, ea, top(r[0], ka)), bits(sb, eb, top(r[1], kb)))
        }
        2 => (bits(sa, ea, (r[0] % (1 << 50)) | 1), bits(sb, eb, 1 << 51)),
        3 => (bits(sa, ea, (1 << 51) + 8 * (r[0] % (1 << 47)) + 4), bits(sb, eb, 3 << 50)),
        4 => {
            let e = 1 + r[2] % 1024;
            // e is from 1 to 1024. For e = 1024 and r[3] % 3 == 0 the difference would be -1;
            // the exponent field is then 2047, an operand that is not finite, so that the
            // pair is outside the domain and is skipped.
            let eb = if 1023 + r[3] % 3 >= e { 1023 + r[3] % 3 - e } else { 2047 };
            (bits(sa, e, r[0]), bits(sb, eb, r[1]))
        }
        _ => {
            let e = 1023 + r[2] % 1024;
            (bits(sa, e, r[0]), bits(sb, 3067 + r[3] % 3 - e, r[1]))
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vectors_cpu VECTORS_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });

    // 1. Against the vectors.
    let (mut count, mut bad) = (0usize, 0usize);
    let mut families = Families::default();
    for (i, line) in text.lines().enumerate() {
        let n = i + 1;
        let words: Vec<&str> = line.split_whitespace().collect();
        if words.len() != 8 || words[0] != "mul" || words[5] != "=" {
            eprintln!("line {n}: expected 'mul A_HI A_LO B_HI B_LO = R_HI R_LO'");
            exit(2);
        }
        let word = |s: &str| -> u64 {
            u64::from(u32::from_str_radix(s, 16).unwrap_or_else(|_| {
                eprintln!("line {n}: not a u32 in hexadecimal: {s}");
                exit(2);
            }))
        };
        let a = (word(words[1]) << 32) | word(words[2]);
        let b = (word(words[3]) << 32) | word(words[4]);
        let want = (word(words[6]) << 32) | word(words[7]);
        if !in_domain(a, b) {
            eprintln!("line {n}: the operands are outside the domain");
            exit(2);
        }
        families.add(a, b, want);
        let got = call(a, b);
        if got != want {
            if bad < 5 {
                println!("line {n}: mul({a:016x}, {b:016x}): {got:016x}, vector {want:016x}");
            }
            bad += 1;
        }
        count += 1;
    }
    if count == 0 {
        eprintln!("no vectors in {}", args[1]);
        exit(2);
    }
    println!("vectors: {count} lines, {bad} mismatches");
    families.print("vectors");

    // 2. Against the f64 multiplication.
    let (mut compared, mut candidates, mut mismatched) = (0u64, 0u64, 0u64);
    let mut families = Families::default();
    let mut s = 0x4c49_4d42_4350_5531u64;
    while compared < REFERENCE_COUNT {
        let r = [splitmix64(&mut s), splitmix64(&mut s), splitmix64(&mut s), splitmix64(&mut s)];
        let (a, b) = candidate(candidates, r);
        candidates += 1;
        if !in_domain(a, b) {
            continue;
        }
        compared += 1;
        let want = (f64::from_bits(a) * f64::from_bits(b)).to_bits();
        families.add(a, b, want);
        let got = call(a, b);
        if got != want {
            if mismatched < 5 {
                println!("mul({a:016x}, {b:016x}): {got:016x}, f64 {want:016x}");
            }
            mismatched += 1;
        }
    }
    println!(
        "reference comparison: {compared} pairs in the domain of {candidates} candidates, {mismatched} mismatched"
    );
    families.print("reference pairs");

    if bad != 0 || mismatched != 0 {
        println!("FAILED");
        exit(1);
    }
    println!("all vectors matched, and every result equalled the f64 product");
}

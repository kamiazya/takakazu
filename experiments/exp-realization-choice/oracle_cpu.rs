// H11 of PREREGISTRATION.md: the inputs of the oracle comparison, and the results of both
// compiled rows on them. The reference is computed by check_oracle.py with Python's decimal
// module; this program only writes the inputs, the results and an f64 reference that
// check_oracle.py checks against its own.
//
// Inputs, in the model domain M (paper, wash finite in [2^-8, 1]; v, k finite, >= 0, with the real
// product v k <= 16):
// * the lines of the vectors file (`lake exe generate vectors`) that lie in M, in their order;
// * 2^20 pseudo-random inputs from xorshift32 with the seed 0x2545F491, stratified: input i lies in
//   the stratum (i mod 16) of v k, [s, s + 1), and the stratum ((i / 16) mod 4) of log2(paper wash),
//   [-16 + 4 b, -12 + 4 b). In a stratum, v k = s + U, v = 2^(8 U' - 4) and k = (v k) / v rounded to
//   f32 (then lowered one f32 at a time while the real product exceeds 16); log2(paper wash) = L
//   uniform in the stratum, log2(paper) uniform in [max(-8, L), min(0, L + 8)] and
//   wash = 2^(L - log2(paper)), each rounded to f32, which keeps them in [2^-8, 1].
//
// Usage: oracle_cpu VECTORS_FILE OUT_FILE. Writes one line per input,
// "paper wash v k native polynomial ref64" (f32 bit patterns in decimal, the results of
// erc_native::beer_lambert and erc_poly::beer_lambert, and the bits of paper * wash * exp(-v k)
// computed in f64 as a decimal u64), and prints "inputs: N (G from the vectors, R pseudo-random)".
use std::io::Write;
use std::process::exit;

const RANDOM: usize = 1 << 20;

fn in_m(p: f32, w: f32, v: f32, k: f32) -> bool {
    let r = |x: f32| x.is_finite() && (1.0 / 256.0..=1.0).contains(&x);
    r(p) && r(w) && v.is_finite() && k.is_finite() && v >= 0.0 && k >= 0.0 && (v as f64) * (k as f64) <= 16.0
}

struct Xorshift(u32);

impl Xorshift {
    fn next(&mut self) -> u32 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.0 = x;
        x
    }
    /// A uniform value in [0, 1) with 24 random bits.
    fn unit(&mut self) -> f64 {
        (self.next() >> 8) as f64 / 16_777_216.0
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: oracle_cpu VECTORS_FILE OUT_FILE");
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {e}", args[1]);
        exit(2);
    });
    let mut inputs: Vec<[f32; 4]> = Vec::new();
    for line in text.lines() {
        let w: Vec<u32> = line.split(' ').take(4).map(|s| s.parse().unwrap_or_else(|_| {
            eprintln!("not a u32: {s}");
            exit(2)
        })).collect();
        let x = [w[0], w[1], w[2], w[3]].map(f32::from_bits);
        if in_m(x[0], x[1], x[2], x[3]) {
            inputs.push(x);
        }
    }
    let from_vectors = inputs.len();
    let mut g = Xorshift(0x2545_F491);
    for i in 0..RANDOM {
        let s = (i % 16) as f64;
        let b = ((i / 16) % 4) as f64;
        let vk = s + g.unit();
        let v = (2f64).powf(8.0 * g.unit() - 4.0) as f32;
        let mut k = (vk / v as f64) as f32;
        while (v as f64) * (k as f64) > 16.0 {
            k = f32::from_bits(k.to_bits() - 1);
        }
        let l = -16.0 + 4.0 * b + 4.0 * g.unit();
        let (lo, hi) = (f64::max(-8.0, l), f64::min(0.0, l + 8.0));
        let lp = lo + (hi - lo) * g.unit();
        let p = (2f64).powf(lp) as f32;
        let w = (2f64).powf(l - lp).min(1.0) as f32;
        let x = [p, w.max(1.0 / 256.0), v, k];
        if !in_m(x[0], x[1], x[2], x[3]) {
            eprintln!("a generated input is outside the model domain: {x:?}");
            exit(2);
        }
        inputs.push(x);
    }
    let mut out = std::io::BufWriter::new(std::fs::File::create(&args[2]).unwrap_or_else(|e| {
        eprintln!("cannot write {}: {e}", args[2]);
        exit(2);
    }));
    for [p, w, v, k] in &inputs {
        let zn = erc_native::beer_lambert(*p, *w, *v, *k);
        let zp = erc_poly::beer_lambert(*p, *w, *v, *k);
        let r = (*p as f64) * (*w as f64) * (-(*v as f64) * (*k as f64)).exp();
        writeln!(out, "{} {} {} {} {} {} {}", p.to_bits(), w.to_bits(), v.to_bits(), k.to_bits(),
            zn.to_bits(), zp.to_bits(), r.to_bits()).unwrap();
    }
    out.flush().unwrap();
    println!("inputs: {} ({from_vectors} from the vectors, {RANDOM} pseudo-random)", inputs.len());
}

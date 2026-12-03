// Checks the hand-written Rust prototype (crate `adaptive_predicates`,
// prototype/adaptive_predicates.rs) against the test vectors of `lake exe generate vectors`,
// tests its filter against its exact stage on pseudo-random inputs, and measures the stages
// and operations that orient2d runs.
//
// 1. Vectors: for each line "orient FAM ax ay bx by cx cy = det e F r0 s0 r1 s1 r2 s2 X", the
//    prototype must give the same bits of det and e (when they are not "-"), the same filter
//    outcome, the same outcomes and numbers of stages of orient2d with the budgets 0, 1 and 2,
//    and the same outcome of always_exact; for each line "threshold x t = r s", the same outcome
//    and number of stages.
// 2. Random: on RANDOM pseudo-random nearly collinear inputs in range, every sign the filter
//    decides must equal the sign of the exact stage.
// 3. Cost: per family (of the vectors, and the random inputs), the inputs that the filter
//    decided, escalated to the exact stage or left undecided with the budget 2, and the
//    operations of the exact stage counted by the prototype, for orient2d and for the
//    fixed-precision baseline (the exact stage on every finite input). Written as JSON to
//    COST_FILE.
//
// Usage: vectors_cpu VECTORS_FILE COST_FILE. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use adaptive_predicates::{always_exact, det_fast, err_bound, filter, orient2d, threshold};
use adaptive_predicates::{exact_sign, Ops, Outcome, Point};

const RANDOM: u64 = 1 << 20;

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn fail_input(msg: &str) -> ! {
    eprintln!("{msg}");
    exit(2)
}

fn hex(t: &str) -> u32 {
    u32::from_str_radix(t, 16).unwrap_or_else(|_| fail_input(&format!("not a hexadecimal word: {t}")))
}

fn out_text(r: Outcome) -> &'static str {
    match r {
        Outcome::Pos => "p",
        Outcome::Neg => "n",
        Outcome::Zero => "z",
        Outcome::Undecided => "u",
        Outcome::Exhausted => "x",
    }
}

#[derive(Default)]
struct Tally {
    inputs: u64,
    decided: u64,
    escalated: u64,
    undecided: u64,
    filter_evaluations: u64,
    adaptive: Ops,
    baseline: Ops,
    baseline_calls: u64,
}

impl Tally {
    fn add(&mut self, a: Point, b: Point, c: Point) {
        self.inputs += 1;
        let (_, s) = orient2d(2, a, b, c, &mut self.adaptive);
        match s {
            0 => self.undecided += 1,
            1 => self.decided += 1,
            _ => self.escalated += 1,
        }
        let all = [a.x, a.y, b.x, b.y, c.x, c.y];
        if all.iter().all(|v| v.abs() <= f32::from_bits(0x5D80_0000)) {
            self.filter_evaluations += 1;
        }
        if all.iter().all(|v| v.is_finite()) {
            self.baseline_calls += 1;
        }
        always_exact(a, b, c, &mut self.baseline);
    }

    fn json(&self, name: &str) -> String {
        format!(
            "    \"{name}\": {{\"inputs\": {}, \"filter_decided\": {}, \"escalated\": {}, \"undecided\": {}, \
             \"adaptive\": {{\"filter_evaluations\": {}, \"exact_calls\": {}, \"u64.sub_limbs\": {}, \"u64.mul_limbs\": {}}}, \
             \"always_exact\": {{\"exact_calls\": {}, \"u64.sub_limbs\": {}, \"u64.mul_limbs\": {}}}}}",
            self.inputs,
            self.decided,
            self.escalated,
            self.undecided,
            self.filter_evaluations,
            self.escalated,
            self.adaptive.sub_limbs,
            self.adaptive.mul_limbs,
            self.baseline_calls,
            self.baseline.sub_limbs,
            self.baseline.mul_limbs
        )
    }
}

fn uniform(r: u64) -> f32 {
    ((r % (1 << 25)) as i64 - (1 << 24)) as f32 / 16_777_216.0
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        fail_input("usage: vectors_cpu VECTORS_FILE COST_FILE");
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail_input(&format!("{}: {e}", args[1])));
    let mut mismatched = 0u64;
    let (mut orients, mut thresholds) = (0u64, 0u64);
    let mut families: Vec<(String, Tally)> = Vec::new();
    for line in text.lines() {
        let t: Vec<&str> = line.split_whitespace().collect();
        match t.first() {
            Some(&"orient") => {
                if t.len() != 19 || t[8] != "=" {
                    fail_input(&format!("bad line: {line}"));
                }
                orients += 1;
                let v: Vec<f32> = t[2..8].iter().map(|s| f32::from_bits(hex(s))).collect();
                let (a, b, c) = (Point { x: v[0], y: v[1] }, Point { x: v[2], y: v[3] }, Point { x: v[4], y: v[5] });
                let (det, p, q) = det_fast(a, b, c);
                let de = if t[9] == "-" {
                    "- -".to_string()
                } else {
                    format!("{:08x} {:08x}", det.to_bits(), err_bound(p, q).to_bits())
                };
                let mut ops = Ops::default();
                let o = |n: u32, ops: &mut Ops| {
                    let (r, s) = orient2d(n, a, b, c, ops);
                    format!("{} {s}", out_text(r))
                };
                let got = format!(
                    "{de} {} {} {} {} {}",
                    out_text(filter(a, b, c)),
                    o(0, &mut ops),
                    o(1, &mut ops),
                    o(2, &mut ops),
                    out_text(always_exact(a, b, c, &mut ops))
                );
                let want = t[9..].join(" ");
                if got != want {
                    mismatched += 1;
                    if mismatched <= 10 {
                        eprintln!("mismatch: {line}\n  prototype: {got}");
                    }
                }
                let fam = t[1].to_string();
                if families.last().map(|(n, _)| n != &fam).unwrap_or(true) {
                    families.push((fam, Tally::default()));
                }
                families.last_mut().unwrap().1.add(a, b, c);
            }
            Some(&"threshold") => {
                if t.len() != 6 || t[3] != "=" {
                    fail_input(&format!("bad line: {line}"));
                }
                thresholds += 1;
                let (r, s) = threshold(f32::from_bits(hex(t[1])), f32::from_bits(hex(t[2])));
                let got = format!("{} {s}", out_text(r));
                let want = t[4..].join(" ");
                if got != want {
                    mismatched += 1;
                    if mismatched <= 10 {
                        eprintln!("mismatch: {line}\n  prototype: {got}");
                    }
                }
            }
            _ => fail_input(&format!("bad line: {line}")),
        }
    }
    println!("vectors: {orients} orientations, {thresholds} thresholds, {mismatched} mismatched");

    // Random nearly collinear inputs in range, scaled by 2^k with k in [-100, 50].
    let mut rng = SplitMix64(0x4150_5052);
    let mut random = Tally::default();
    let (mut decided, mut bad) = (0u64, 0u64);
    for _ in 0..RANDOM {
        let scale = f32::powi(2.0, (rng.next() % 151) as i32 - 100);
        let a = Point { x: uniform(rng.next()) * scale, y: uniform(rng.next()) * scale };
        let b = Point { x: uniform(rng.next()) * scale, y: uniform(rng.next()) * scale };
        let t = ((rng.next() % 769) as i64 - 256) as f32 / 256.0;
        let c = Point { x: a.x + t * (b.x - a.x), y: a.y + t * (b.y - a.y) };
        let f = filter(a, b, c);
        if f != Outcome::Undecided {
            decided += 1;
            if f != exact_sign(a, b, c, &mut Ops::default()) {
                bad += 1;
                if bad <= 10 {
                    eprintln!("filter disagrees with the exact stage: {a:?} {b:?} {c:?}: {f:?}");
                }
            }
        }
        random.add(a, b, c);
    }
    println!("random: {RANDOM} nearly collinear inputs, {decided} decided by the filter, {bad} mismatched");

    families.push(("random_near".to_string(), random));
    let mut one = Ops::default();
    let p = Point { x: 1.0, y: 2.0 };
    exact_sign(p, p, p, &mut one);
    for (name, t) in &families {
        println!(
            "cost {name}: {} inputs, {} decided by the filter, {} escalated to the exact stage, {} undecided",
            t.inputs, t.decided, t.escalated, t.undecided
        );
        if t.adaptive.sub_limbs != t.escalated * one.sub_limbs
            || t.adaptive.mul_limbs != t.escalated * one.mul_limbs
            || t.baseline.sub_limbs != t.baseline_calls * one.sub_limbs
        {
            mismatched += 1;
            eprintln!("cost {name}: the exact stage's operations are not the same on every call");
        }
    }
    println!("exact call: {} limb subtractions, {} limb products", one.sub_limbs, one.mul_limbs);
    let mut json = String::from("{\n");
    json += "  \"note\": \"measured by vectors_cpu.rs on the prototype, not a benchmark: for each family of inputs, the inputs that orient2d with the budget 2 decided in the filter, escalated to the exact stage, or left undecided (a coordinate not finite), and the operations of the exact stage counted on 576-bit integers (one per 64-bit limb of a subtraction, one per limb product of a multiplication), for orient2d and for the fixed-precision baseline that runs the exact stage on every finite input. A filter evaluation is 10 f32 operations (5 subtractions, 3 multiplications, 2 additions) and 2 absolute values; a filter call with a coordinate out of range does no arithmetic. Says nothing about time, other hardware or other integer code\",\n";
    json += &format!(
        "  \"per_call\": {{\"filter\": {{\"f32.sub\": 5, \"f32.mul\": 3, \"f32.add\": 2, \"f32.abs\": 2}}, \"exact\": {{\"u64.sub_limbs\": {}, \"u64.mul_limbs\": {}}}}},\n",
        one.sub_limbs, one.mul_limbs
    );
    json += "  \"families\": {\n";
    json += &families.iter().map(|(n, t)| t.json(n)).collect::<Vec<_>>().join(",\n");
    json += "\n  }\n}\n";
    std::fs::write(&args[2], json).unwrap_or_else(|e| fail_input(&format!("{}: {e}", args[2])));
    if mismatched > 0 || bad > 0 {
        exit(1);
    }
}

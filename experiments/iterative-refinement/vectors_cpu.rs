// Checks the hand-written Rust prototype (crate `iterative_refinement`,
// prototype/iterative_refinement.rs) against the test vectors of `lake exe generate vectors`,
// checks the error of its accepted results against the exact solution on pseudo-random
// systems, and measures the work of the refinement and of two fixed-precision baselines.
//
// 1. Vectors: for each line "solve FAM a11 a12 a21 a22 b1 b2 tol = S1 k1 y1 z1 S8 k8 y8 z8",
//    the prototype's refine with the budgets 1 and 8 must give the same outcome, the same
//    number of inner solves and the same bits of x.
// 2. Random: on RANDOM pseudo-random systems, every result that refine (budget 8) accepts must
//    be within tol of the exact solution, checked exactly by Cramer's rule (|x_i d - n_i 2^149|
//    <= tol |d| in units), a computation separate from the acceptance test.
// 3. Cost: per family (of the vectors, and the random systems), the outcomes of refine with the
//    budget 8 and with the budget 1 (one f32 solve, then the exact test), and the work: inner
//    f32 solves, exact residuals and limb operations of the exact integers; and the
//    always-exact baseline (Cramer's rule in exact integers on every valid system). Written as
//    JSON to COST_FILE.
//
// Usage: vectors_cpu VECTORS_FILE COST_FILE. Exit code 0 if every check passed, 1 if one
// failed, 2 on a usage or input error.
use std::process::exit;

use iterative_refinement::{refine, valid, within, Exact, Ops, Outcome, Refined, System};

const RANDOM: u64 = 1 << 16;
const MAX_BUDGET: u32 = 8;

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

fn status_text(o: Outcome) -> &'static str {
    match o {
        Outcome::Accepted => "a",
        Outcome::BudgetExhausted => "x",
        Outcome::NotConverging => "c",
        Outcome::FactorizationFailed => "i",
        Outcome::Invalid => "v",
    }
}

fn result_text(r: &Refined) -> String {
    format!("{} {} {:08x} {:08x}", status_text(r.outcome), r.steps, r.x1.to_bits(), r.x2.to_bits())
}

#[derive(Default)]
struct Run {
    outcomes: [u64; 5],
    ops: Ops,
}

impl Run {
    fn add(&mut self, r: &Refined) {
        let i = match r.outcome {
            Outcome::Accepted => 0,
            Outcome::BudgetExhausted => 1,
            Outcome::NotConverging => 2,
            Outcome::FactorizationFailed => 3,
            Outcome::Invalid => 4,
        };
        self.outcomes[i] += 1;
    }

    fn json(&self) -> String {
        let o = &self.outcomes;
        format!(
            "{{\"accepted\": {}, \"budget_exhausted\": {}, \"not_converging\": {}, \"factorization_failed\": {}, \"invalid\": {}, \"inner_solves\": {}, \"exact_residuals\": {}, \"mul_limbs\": {}, \"add_limbs\": {}}}",
            o[0], o[1], o[2], o[3], o[4], self.ops.solves, self.ops.residuals, self.ops.mul_limbs, self.ops.add_limbs
        )
    }
}

#[derive(Default)]
struct Family {
    systems: u64,
    refine: Run,
    one_solve: Run,
    exact_solves: u64,
    exact_ops: Ops,
}

impl Family {
    fn measure(&mut self, s: &System, tol: f32) -> (Refined, Refined) {
        self.systems += 1;
        let r8 = refine(MAX_BUDGET, s, tol, &mut self.refine.ops);
        self.refine.add(&r8);
        let r1 = refine(1, s, tol, &mut self.one_solve.ops);
        self.one_solve.add(&r1);
        if let Some(e) = valid(s, tol, &mut self.exact_ops) {
            let _ = e.solution(&mut self.exact_ops);
            self.exact_solves += 1;
        }
        (r1, r8)
    }

    fn summary(&self, name: &str) -> String {
        let (r, o) = (&self.refine.outcomes, &self.one_solve.outcomes);
        let (w8, w1) = (&self.refine.ops, &self.one_solve.ops);
        format!(
            "cost {name}: {} systems; budget 8: {} accepted, {} budget exhausted, {} not converging, {} factorization failed, {} invalid; budget 1: {} accepted, {} budget exhausted, {} not converging\n\
             work {name}: budget 8: {} inner solves, {} exact residuals, {} limb products; budget 1: {} inner solves, {} exact residuals, {} limb products; always exact: {} exact solves, {} limb products",
            self.systems, r[0], r[1], r[2], r[3], r[4], o[0], o[1], o[2],
            w8.solves, w8.residuals, w8.mul_limbs, w1.solves, w1.residuals, w1.mul_limbs, self.exact_solves, self.exact_ops.mul_limbs
        )
    }

    fn json(&self, name: &str) -> String {
        format!(
            "    \"{name}\": {{\"systems\": {}, \"refine_budget_8\": {}, \"one_solve_budget_1\": {}, \"always_exact\": {{\"exact_solves\": {}, \"mul_limbs\": {}, \"add_limbs\": {}}}}}",
            self.systems,
            self.refine.json(),
            self.one_solve.json(),
            self.exact_solves,
            self.exact_ops.mul_limbs,
            self.exact_ops.add_limbs
        )
    }
}

/// A value in [-1, 1) on the grid of 2^-24.
fn uniform(g: &mut SplitMix64) -> f32 {
    ((g.next() % (1 << 25)) as i64 - (1 << 24)) as f32 / (1u64 << 24) as f32
}

fn pow2(e: i32) -> f32 {
    f32::powi(2.0, e)
}

/// A pseudo-random system: rows scaled by 2^r, nearly dependent rows (2^-k apart) in half of
/// them, b = A x in f32 for x uniform times 2^c, and tol = max|x| * 2^-t.
fn random_system(g: &mut SplitMix64) -> (System, f32) {
    let r1 = pow2((g.next() % 41) as i32 - 20);
    let r2 = pow2((g.next() % 41) as i32 - 20);
    let (a11, a12) = (uniform(g), uniform(g));
    let (a21, a22) = if g.next() % 2 == 0 {
        (uniform(g), uniform(g))
    } else {
        let e = pow2(-((g.next() % 30) as i32 + 1));
        (a11 + e * uniform(g), a12 + e * uniform(g))
    };
    let (a11, a12, a21, a22) = (a11 * r1, a12 * r1, a21 * r2, a22 * r2);
    let c = pow2((g.next() % 41) as i32 - 20);
    let (x1, x2) = (uniform(g) * c, uniform(g) * c);
    let tol = x1.abs().max(x2.abs()) * pow2(-((g.next() % 17) as i32 + 8));
    (System { a11, a12, a21, a22, b1: a11 * x1 + a12 * x2, b2: a21 * x1 + a22 * x2 }, tol)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        fail_input("usage: vectors_cpu VECTORS_FILE COST_FILE");
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| fail_input(&format!("{}: {e}", args[1])));
    let mut families: Vec<(String, Family)> = Vec::new();
    let (mut lines, mut mismatched) = (0u64, 0u64);
    for line in text.lines() {
        let t: Vec<&str> = line.split_whitespace().collect();
        if t.len() != 18 || t[0] != "solve" || t[9] != "=" {
            fail_input(&format!("malformed line: {line}"));
        }
        let w: Vec<f32> = t[2..9].iter().map(|x| f32::from_bits(hex(x))).collect();
        let s = System { a11: w[0], a12: w[1], a21: w[2], a22: w[3], b1: w[4], b2: w[5] };
        if families.last().map(|(n, _)| n.as_str()) != Some(t[1]) {
            families.push((t[1].to_string(), Family::default()));
        }
        let fam = &mut families.last_mut().unwrap().1;
        let (r1, r8) = fam.measure(&s, w[6]);
        let got = format!("{} {}", result_text(&r1), result_text(&r8));
        let want = t[10..18].join(" ");
        lines += 1;
        if got != want {
            mismatched += 1;
            if mismatched <= 10 {
                eprintln!("mismatch: {line}\n  prototype: {got}");
            }
        }
    }
    println!("vectors: {lines} systems, {mismatched} mismatched");

    let mut g = SplitMix64(0x4952_5241_4E44_4F4D);
    let mut random = Family::default();
    let (mut accepted, mut violations) = (0u64, 0u64);
    for _ in 0..RANDOM {
        let (s, tol) = random_system(&mut g);
        let (_, r8) = random.measure(&s, tol);
        if r8.outcome == Outcome::Accepted {
            accepted += 1;
            let mut ops = Ops::default();
            let e = Exact::of(&s, &mut ops);
            let (n1, n2, d) = e.solution(&mut ops);
            if !(within(r8.x1, &n1, &d, tol, &mut ops) && within(r8.x2, &n2, &d, tol, &mut ops)) {
                violations += 1;
                if violations <= 10 {
                    eprintln!("accepted beyond tol: {s:?} tol {tol:e}: {r8:?}");
                }
            }
        }
    }
    println!("random: {RANDOM} systems, {accepted} accepted, {violations} accepted beyond tol");

    families.push(("random".to_string(), random));
    let mut json = String::from("{\n  \"note\": \"measured by vectors_cpu.rs on the prototype, not a benchmark: for each family of systems, the outcomes of refine with the budget 8 and with the budget 1 (one f32 solve, then the exact acceptance test), the inner f32 solves, the exact residual evaluations and the limb operations of the exact integers (sign and magnitude, 64-bit limbs; a multiplication counts the products of significant limbs, an addition or subtraction the limbs it touches), including the setup (det A and the row sums of adj(A)) and the acceptance tests; and the always-exact baseline (det A and Cramer's numerators in exact integers on every valid system, a rational result, not rounded to f32). An inner solve is 6 f32 operations (2 multiplications, 2 subtractions, 2 divisions) and 2 roundings of the exact residual to f32, and the update of x 2 f32 additions; the factorization is 3 f32 operations (a division, a multiplication, a subtraction). Says nothing about time, other hardware or other integer code\",\n  \"families\": {\n");
    let rows: Vec<String> = families.iter().map(|(n, f)| f.json(n)).collect();
    json.push_str(&rows.join(",\n"));
    json.push_str("\n  }\n}\n");
    for (n, f) in &families {
        println!("{}", f.summary(n));
    }
    std::fs::write(&args[2], json).unwrap_or_else(|e| fail_input(&format!("{}: {e}", args[2])));
    if mismatched > 0 || violations > 0 || lines == 0 {
        exit(1);
    }
}

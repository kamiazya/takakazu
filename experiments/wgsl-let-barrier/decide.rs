// The classifier and the decision rule of experiments/wgsl-let-barrier (PREREGISTRATION.md,
// sections 3.7, 5.2 to 5.4), hand-written, with no crates. Included as a module by
// check_cpu.rs (the CPU checks) and by experiments/gpu-conformance/src/bin/let_barrier.rs (the
// run on lavapipe); both also include scripts/f32_results.rs as the module f32_results.
//
// * The inputs: the grid G and the random set R (section 5.2); V is read from `lake exe search
//   text`.
// * A(F), the admitted values of a decision function on an input, by enumeration from the
//   definition of Admits: each maximal chain of + or * takes the values of every full binary
//   tree over every permutation of the values of its terms, each node rounded by binary32
//   round-to-nearest-even (Rust's f32 arithmetic); every other node is its operation on the
//   values of its operands. For fast_two_sum_err, A is the tree's value alone.
// * The contraction candidates (reading 7 of README.md): each product that feeds a + or - fused
//   into it (f32::mul_add) or not, every combination, on the tree as written.
// * The classes of a result against the tree's value, and the decision rule with N = 100.
#![allow(dead_code)]

use crate::f32_results::same;

pub const N: u64 = 100;
pub const SEED: u32 = 0x2545_F491;
const K1: f32 = 4.0767416621;
const K2: f32 = 3.3077115913;

pub fn next(s: u32) -> u32 {
    let s = s ^ (s << 13);
    let s = s ^ (s >> 17);
    s ^ (s << 5)
}

/// The random set R: 2^20 items of `k` parameters in [1, 2), drawn in parameter order from the
/// seed (restarted for each function), flattened.
pub fn random(k: usize) -> Vec<f32> {
    let mut s = SEED;
    (0..(1usize << 20) * k)
        .map(|_| {
            s = next(s);
            f32::from_bits(0x3F80_0000 | (s & 0x7F_FFFF))
        })
        .collect()
}

/// The grid G, 2^21 items, flattened: decision functions in [0, 1), the others in [1, 2).
pub fn grid(k: usize, decision: bool) -> Vec<f32> {
    let off = if decision { 0.0 } else { 1.0 };
    let pt = |i: usize, bits: i32| off + i as f32 * 2f32.powi(-bits);
    let mut out = Vec::with_capacity(k << 21);
    match k {
        1 => (0..1 << 21).for_each(|i| out.push(pt(i, 21))),
        2 => (0..1 << 10).for_each(|i| (0..1 << 11).for_each(|j| out.extend([pt(i, 10), pt(j, 11)]))),
        3 => (0..1 << 21).for_each(|n| out.extend([pt(n >> 14, 7), pt((n >> 7) & 127, 7), pt(n & 127, 7)])),
        _ => panic!("no grid for {k} parameters"),
    }
    out
}

fn push_unique(out: &mut Vec<u32>, x: f32) {
    if !out.contains(&x.to_bits()) {
        out.push(x.to_bits());
    }
}

/// The values of a chain of `+` (or `*`) over `t`: every full binary tree over every
/// permutation, by the subsets of the terms.
pub fn chain(t: &[f32], mul: bool) -> Vec<u32> {
    let n = t.len();
    let mut v: Vec<Vec<u32>> = vec![Vec::new(); 1 << n];
    for m in 1usize..1 << n {
        if m.count_ones() == 1 {
            v[m].push(t[m.trailing_zeros() as usize].to_bits());
            continue;
        }
        let mut out = Vec::new();
        let mut a = (m - 1) & m;
        while a > 0 {
            for &x in &v[a] {
                for &y in &v[m & !a] {
                    let (x, y) = (f32::from_bits(x), f32::from_bits(y));
                    push_unique(&mut out, if mul { x * y } else { x + y });
                }
            }
            a = (a - 1) & m;
        }
        v[m] = out;
    }
    v.pop().unwrap()
}

/// A(F) on the input `x`, without the tree's value of a function that has no chain of three
/// terms (fast_two_sum_err: A is the tree's value alone).
pub fn admitted(f: &str, x: &[f32]) -> Vec<u32> {
    match f {
        "cube_lit_diff" => {
            let (a, b) = (chain(&[x[0], x[0], x[0], K1], true), chain(&[x[1], x[1], x[1], K2], true));
            let mut out = Vec::new();
            for &p in &a {
                for &q in &b {
                    push_unique(&mut out, f32::from_bits(p) - f32::from_bits(q));
                }
            }
            out
        }
        "cube" => chain(&[x[0]; 3], true),
        "cube_tenth" => chain(&[x[0], x[0], x[0], 0.1], true),
        "sum_lit" => chain(&[x[0], x[1] * 0.1, x[2] * 0.3], false),
        _ => Vec::new(),
    }
}

/// The contraction candidates other than the tree as written: F1 3 in all, F4 4, none else.
pub fn candidates(f: &str, x: &[f32]) -> Vec<u32> {
    let v: Vec<f32> = match f {
        "cube_lit_diff" => {
            let (cl, cm) = ((x[0] * x[0]) * x[0], (x[1] * x[1]) * x[1]);
            vec![cl.mul_add(K1, -(cm * K2)), (-cm).mul_add(K2, cl * K1)]
        }
        "sum_lit" => {
            let (inner, fused) = (x[0] + x[1] * 0.1, x[1].mul_add(0.1, x[0]));
            vec![fused + x[2] * 0.3, x[2].mul_add(0.3, inner), x[2].mul_add(0.3, fused)]
        }
        _ => Vec::new(),
    };
    v.iter().map(|y| y.to_bits()).collect()
}

/// The tree's value is a NaN, an infinity or a subnormal: run, not compared.
pub fn excluded(t: u32) -> bool {
    let e = (t >> 23) & 0xff;
    e == 0xff || (e == 0 && t & 0x7f_ffff != 0)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Excluded,
    Same,
    ZeroSign,
    /// In A(F), not the tree's value, and not a contraction candidate.
    Admitted,
    /// In A(F), not the tree's value, and a contraction candidate.
    AdmittedContraction,
    /// A contraction candidate outside A(F).
    Contraction,
    Other,
}

impl Class {
    /// Admitted in the sense of section 3.7 (in A(F), not the tree's value), the classification
    /// of the comparison of section 5.3; `Admitted` alone is the D^A of section 5.4.
    pub fn in_a(self) -> bool {
        matches!(self, Class::Admitted | Class::AdmittedContraction)
    }

    pub fn differs(self) -> bool {
        matches!(self, Class::Admitted | Class::AdmittedContraction | Class::Contraction | Class::Other)
    }

    pub fn candidate(self) -> bool {
        matches!(self, Class::AdmittedContraction | Class::Contraction)
    }
}

/// The class of the result `g` against the tree's value `t` on the input `x`.
pub fn classify(f: &str, x: &[f32], t: u32, g: u32) -> Class {
    if excluded(t) {
        Class::Excluded
    } else if same(g, t) {
        Class::Same
    } else if (g | t) & 0x7fff_ffff == 0 {
        Class::ZeroSign
    } else {
        match (admitted(f, x).contains(&g), candidates(f, x).contains(&g)) {
            (true, false) => Class::Admitted,
            (true, true) => Class::AdmittedContraction,
            (false, true) => Class::Contraction,
            (false, false) => Class::Other,
        }
    }
}

/// The counts of section 5.3 for one function, version and set.
#[derive(Default)]
pub struct Tally {
    pub items: u64,
    pub compared: u64,
    pub excluded: u64,
    pub zero_sign: u64,
    pub differing: u64,
    pub admitted: u64,
    pub contraction: u64,
    pub admitted_contraction: u64,
    pub s_differs_o: u64,
}

impl Tally {
    pub fn add(&mut self, c: Class) {
        self.items += 1;
        self.compared += u64::from(c != Class::Excluded);
        self.excluded += u64::from(c == Class::Excluded);
        self.zero_sign += u64::from(c == Class::ZeroSign);
        self.differing += u64::from(c.differs());
        self.admitted += u64::from(c.in_a());
        self.contraction += u64::from(c.candidate());
        self.admitted_contraction += u64::from(c == Class::AdmittedContraction);
    }

    pub fn line(&self, label: &str) -> String {
        format!(
            "{label}: {} items, {} compared, {} excluded, {} zero sign, {} differing, {} admitted, {} not admitted, {} contraction candidates ({} of them admitted), {} S differs from O",
            self.items, self.compared, self.excluded, self.zero_sign, self.differing, self.admitted,
            self.differing - self.admitted, self.contraction, self.admitted_contraction, self.s_differs_o
        )
    }
}

/// The counts of the decision rule over the union of V, G and R.
#[derive(Default)]
pub struct Rule {
    pub da_o: u64,
    pub da_s: u64,
    pub dc_o: u64,
    pub dc_s: u64,
    pub s_eq_o: u64,
    pub s_eq_tree: u64,
}

impl Rule {
    pub fn add(&mut self, co: Class, cs: Class, go: u32, gs: u32, t: u32) {
        if co == Class::Admitted {
            self.da_o += 1;
            self.s_eq_o += u64::from(same(gs, go));
            self.s_eq_tree += u64::from(same(gs, t));
        }
        self.dc_o += u64::from(co.candidate());
        self.da_s += u64::from(cs == Class::Admitted);
        self.dc_s += u64::from(cs.candidate());
    }

    /// The verdict of section 5.4, rules 1 to 4.
    pub fn verdict(&self) -> &'static str {
        if self.da_s >= N || (self.da_o >= N && self.da_s > 0 && self.s_eq_o == self.da_o) {
            "not a barrier"
        } else if self.da_s > 0 {
            "inconclusive: mixed"
        } else if self.da_o >= N && self.s_eq_tree == self.da_o {
            "the let is a barrier"
        } else if self.da_o < N {
            "inconclusive: no power"
        } else {
            "inconclusive: other differences"
        }
    }

    pub fn line(&self, label: &str) -> String {
        format!(
            "{label}: {}; D^A_O {}, D^A_S {}, D^C_O {}, D^C_S {}, S equals O on D^A_O {}, S equals the tree on D^A_O {}",
            self.verdict(), self.da_o, self.da_s, self.dc_o, self.dc_s, self.s_eq_o, self.s_eq_tree
        )
    }
}

/// The reference of control C2: F1 in the issue's observed order, written by hand.
pub fn c2_reference(x: &[f32]) -> f32 {
    (x[0] * (x[0] * K1)) * x[0] - (x[1] * (x[1] * K2)) * x[1]
}

/// The input sets of a function: V (from `lake exe search text`), G, R; with the union of the
/// three for the decision rule (V and R both lie in [1, 2) and V (ii) is among the draws of R).
pub fn union_of(k: usize, v: &[f32], g: &[f32], r: &[f32]) -> Vec<f32> {
    let seen: std::collections::HashSet<Vec<u32>> =
        r.chunks(k).chain(g.chunks(k)).map(|c| c.iter().map(|y| y.to_bits()).collect()).collect();
    let mut out: Vec<f32> = g.iter().chain(r).copied().collect();
    for c in v.chunks(k) {
        if !seen.contains(&c.iter().map(|y| y.to_bits()).collect::<Vec<u32>>()) {
            out.extend_from_slice(c);
        }
    }
    out
}

/// V of the function `f` from the lines `NAME LEAN X1 ... XK` (hex words), without repeats:
/// the inputs, flattened, and the Lean values (None for `none`).
pub fn visible(text: &str, f: &str) -> (Vec<f32>, Vec<Option<u32>>) {
    let (mut xs, mut lean, mut seen) = (Vec::new(), Vec::new(), Vec::new());
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.first() == Some(&f) && !seen.contains(&w[2..].to_vec()) {
            seen.push(w[2..].to_vec());
            let hex = |s: &str| u32::from_str_radix(s.trim_start_matches("0x"), 16).expect("hex word");
            lean.push(if w[1] == "none" { None } else { Some(hex(w[1])) });
            xs.extend(w[2..].iter().map(|s| f32::from_bits(hex(s))));
        }
    }
    (xs, lean)
}

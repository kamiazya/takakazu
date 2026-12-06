// Hand-written realizations of the convolution requests of conv-cost-model, and the emitted
// conv8 of experiments/ntt-convolution, on the CPU.
//
// Usage: bench_cpu check VECTORS_FILE
//        bench_cpu bench
//
// `check`: for every `run` line of the direct candidate in `generate vectors` (the signal and
// the values of the reference), every plan below that the `app` lines of its request make
// applicable must return the same values: direct, combined first, quadratic staged and fused,
// radix-2 staged and fused, and the emitted conv8 (modulo 65521 only, the modulus it was
// emitted for). Exit code 0 if every value agreed, 1 otherwise, 2 on a usage or input error.
//
// `bench`: the timings of the pre-registration (run by hand through bench.sh). For each
// configuration and plan: one untimed run, a repetition count R so that a timed run lasts at
// least 5 ms, then 31 timed runs interleaved across the plans. Prints one line per plan:
// `time CONFIG N PLAN R T1 ... T31`, the nanoseconds per request of each run. Before timing,
// every plan's result must equal direct convolution's.
//
// None of these functions is proven: they are written from the definitions of the experiment
// and tested against the vectors of the Lean model.
use std::hint::black_box;
use std::process::exit;
use std::time::Instant;

// ---------- modular arithmetic ----------

fn powm<const M: u64>(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1 % M;
    b %= M;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % M;
        }
        b = b * b % M;
        e >>= 1;
    }
    r
}

// ---------- direct convolution ----------

/// One filter by direct convolution: cyclic of length n (`cap = n`, cyclic), or linear with
/// the result cut at `cap`. Terms: len(y) * min(len(f), cap).
fn conv_direct<const M: u64>(y: &[u64], f: &[u64], cap: usize, cyclic: bool) -> Vec<u64> {
    let lf = f.len().min(cap);
    let out_len = if cyclic { cap } else { (y.len() + lf - 1).min(cap) };
    let mut acc = vec![0u64; out_len];
    for (j, &fj) in f[..lf].iter().enumerate() {
        for (i, &yi) in y.iter().enumerate() {
            let mut idx = i + j;
            if cyclic {
                if idx >= cap {
                    idx -= cap;
                }
            } else if idx >= out_len {
                break;
            }
            acc[idx] += fj * yi % M;
        }
    }
    for v in acc.iter_mut() {
        *v %= M;
    }
    acc
}

struct Req {
    cyclic: bool,
    n_or_la: usize,
    out_len: usize,
    filters: Vec<Vec<u64>>,
}

fn direct<const M: u64>(r: &Req, x: &[u64]) -> Vec<u64> {
    let mut y = x.to_vec();
    for f in &r.filters {
        y = conv_direct::<M>(&y, f, r.out_len, r.cyclic);
    }
    y.resize(r.out_len, 0);
    y
}

/// The filters combined once by direct convolution (precomputation).
fn combine<const M: u64>(r: &Req) -> Vec<u64> {
    let mut h = r.filters[0][..r.filters[0].len().min(r.out_len)].to_vec();
    for f in r.filters.iter().skip(1) {
        h = conv_direct::<M>(&h, f, r.out_len, r.cyclic);
    }
    h
}

fn direct_combined<const M: u64>(r: &Req, h: &[u64], x: &[u64]) -> Vec<u64> {
    let mut y = conv_direct::<M>(x, h, r.out_len, r.cyclic);
    y.resize(r.out_len, 0);
    y
}

// ---------- quadratic transform ----------

struct Quad {
    n: usize,
    fwd: Vec<u64>, // w^e, e < n
    inv: Vec<u64>, // ninv * winv^e, e < n
}

fn quad<const M: u64>(n: usize, w: u64, winv: u64, ninv: u64) -> Quad {
    let fwd = (0..n).map(|e| powm::<M>(w, e as u64)).collect();
    let inv = (0..n).map(|e| ninv * powm::<M>(winv, e as u64) % M).collect();
    Quad { n, fwd, inv }
}

fn quad_apply<const M: u64>(n: usize, table: &[u64], x: &[u64]) -> Vec<u64> {
    (0..n)
        .map(|k| {
            let mut acc = 0u64;
            let mut idx = 0usize;
            for &xj in x.iter().take(n) {
                acc += xj * table[idx] % M;
                idx += k;
                if idx >= n {
                    idx -= n;
                }
            }
            acc % M
        })
        .collect()
}

fn padded(x: &[u64], n: usize) -> Vec<u64> {
    let mut y = x[..x.len().min(n)].to_vec();
    y.resize(n, 0);
    y
}

// ---------- radix-2 transform ----------

struct Radix {
    n: usize,
    tw: Vec<u64>,  // w^j, j < n/2
    itw: Vec<u64>, // winv^j, j < n/2
    ninv: u64,
}

fn radix<const M: u64>(n: usize, w: u64, winv: u64, ninv: u64) -> Radix {
    let tw = (0..n / 2).map(|j| powm::<M>(w, j as u64)).collect();
    let itw = (0..n / 2).map(|j| powm::<M>(winv, j as u64)).collect();
    Radix { n, tw, itw, ninv }
}

/// The iterative radix-2 transform in place: bit-reversal permutation, then the stages.
fn radix_apply<const M: u64>(a: &mut [u64], tw: &[u64]) {
    let n = a.len();
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            a.swap(i, j);
        }
    }
    let mut len = 2;
    while len <= n {
        let half = len / 2;
        let step = n / len;
        for i in (0..n).step_by(len) {
            for j in 0..half {
                let u = a[i + j];
                let v = a[i + j + half] * tw[j * step] % M;
                let s = u + v;
                a[i + j] = if s >= M { s - M } else { s };
                let d = u + M - v;
                a[i + j + half] = if d >= M { d - M } else { d };
            }
        }
        len <<= 1;
    }
}

fn radix_inverse<const M: u64>(t: &Radix, a: &mut [u64]) {
    radix_apply::<M>(a, &t.itw);
    for v in a.iter_mut() {
        *v = *v * t.ninv % M;
    }
}

// ---------- transform plans ----------

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Quad,
    Radix,
}

enum Tr {
    Q(Quad),
    R(Radix),
}

impl Tr {
    fn n(&self) -> usize {
        match self {
            Tr::Q(q) => q.n,
            Tr::R(r) => r.n,
        }
    }
    fn fwd<const M: u64>(&self, x: &[u64]) -> Vec<u64> {
        match self {
            Tr::Q(q) => quad_apply::<M>(q.n, &q.fwd, &padded(x, q.n)),
            Tr::R(r) => {
                let mut a = padded(x, r.n);
                radix_apply::<M>(&mut a, &r.tw);
                a
            }
        }
    }
    fn inv<const M: u64>(&self, z: &[u64]) -> Vec<u64> {
        match self {
            Tr::Q(q) => quad_apply::<M>(q.n, &q.inv, z),
            Tr::R(r) => {
                let mut a = z.to_vec();
                radix_inverse::<M>(r, &mut a);
                a
            }
        }
    }
}

fn transform<const M: u64>(kind: Kind, n: usize, w: u64) -> Tr {
    let winv = powm::<M>(w, (n - 1) as u64);
    let ninv = powm::<M>(n as u64, M - 2);
    match kind {
        Kind::Quad => Tr::Q(quad::<M>(n, w, winv, ninv)),
        Kind::Radix => Tr::R(radix::<M>(n, w, winv, ninv)),
    }
}

/// The spectra of the filters (precomputation of the staged plans).
fn spectra<const M: u64>(t: &Tr, r: &Req) -> Vec<Vec<u64>> {
    r.filters.iter().map(|f| t.fwd::<M>(f)).collect()
}

/// The product of the spectra (precomputation of the fused plans).
fn product<const M: u64>(t: &Tr, r: &Req) -> Vec<u64> {
    let sp = spectra::<M>(t, r);
    let mut h = sp[0].clone();
    for s in sp.iter().skip(1) {
        for (a, b) in h.iter_mut().zip(s) {
            *a = *a * b % M;
        }
    }
    h
}

fn staged<const M: u64>(t: &Tr, sp: &[Vec<u64>], r: &Req, x: &[u64]) -> Vec<u64> {
    let mut y = padded(x, t.n());
    for s in sp {
        let mut z = t.fwd::<M>(&y);
        for (a, b) in z.iter_mut().zip(s) {
            *a = *a * b % M;
        }
        y = t.inv::<M>(&z);
    }
    y.truncate(r.out_len);
    y
}

fn fused<const M: u64>(t: &Tr, h: &[u64], r: &Req, x: &[u64]) -> Vec<u64> {
    let mut z = t.fwd::<M>(x);
    for (a, b) in z.iter_mut().zip(h) {
        *a = *a * b % M;
    }
    let mut y = t.inv::<M>(&z);
    y.truncate(r.out_len);
    y
}

/// The emitted conv8, once per filter, on u32 residues modulo 65521.
fn conv8_staged(r: &Req, x: &[u64]) -> Vec<u64> {
    let mut y: Vec<u32> = padded(x, 8).iter().map(|&v| v as u32).collect();
    for f in &r.filters {
        let g: Vec<u32> = padded(f, 8).iter().map(|&v| v as u32).collect();
        y = conv8::conv8(
            y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7], g[0], g[1], g[2], g[3], g[4], g[5], g[6],
            g[7],
        )
        .to_vec();
    }
    y.iter().map(|&v| v as u64).collect()
}

// ---------- check ----------

fn nums(words: &[&str]) -> Vec<u64> {
    words.iter().map(|w| w.parse().unwrap_or_else(|_| { eprintln!("not a number: {w}"); exit(2) })).collect()
}

struct VReq {
    m: u64,
    req: Req,
    params: Vec<(usize, u64)>,     // (n, w)
    app: Vec<(String, usize)>,     // applicable candidates (name, n)
}

fn check_line<const M: u64>(v: &VReq, x: &[u64], y: &[u64], line: usize, bad: &mut u64, evals: &mut u64) {
    let r = &v.req;
    let mut compare = |name: &str, n: usize, got: Vec<u64>| {
        *evals += 1;
        if got != y {
            *bad += 1;
            println!("line {line}: {name} {n} returns {got:?}");
        }
    };
    compare("direct", 0, direct::<M>(r, x));
    compare("directCombined", 0, direct_combined::<M>(r, &combine::<M>(r), x));
    for (name, n) in &v.app {
        let w = v.params.iter().find(|p| p.0 == *n).map(|p| p.1).unwrap_or(0);
        match name.as_str() {
            "nttStaged" | "radix2Staged" => {
                let kind = if name == "nttStaged" { Kind::Quad } else { Kind::Radix };
                let t = transform::<M>(kind, *n, w);
                let fused_name = if kind == Kind::Quad { "nttFused" } else { "radix2Fused" };
                compare(name, *n, staged::<M>(&t, &spectra::<M>(&t, r), r, x));
                compare(fused_name, *n, fused::<M>(&t, &product::<M>(&t, r), r, x));
            }
            "conv8" if M == 65521 => compare("conv8", 8, conv8_staged(r, x)),
            _ => {}
        }
    }
}

fn check(path: &str) {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("{path}: {e}");
        exit(2)
    });
    let mut reqs: std::collections::HashMap<String, VReq> = Default::default();
    let (mut runs, mut evals, mut bad) = (0u64, 0u64, 0u64);
    for (number, line) in text.lines().enumerate() {
        let w: Vec<&str> = line.split_whitespace().collect();
        match w.first().copied() {
            Some("req") => {
                let m: u64 = w[2].parse().unwrap();
                let cyclic = w[3] == "cyclic";
                let n_or_la: usize = w[4].parse().unwrap();
                let s: usize = w[6].parse().unwrap();
                let lens: Vec<usize> = w[7..7 + s].iter().map(|v| v.parse().unwrap()).collect();
                let p: usize = w[7 + s].parse().unwrap();
                let ps = nums(&w[8 + s..8 + s + 4 * p]);
                let params = (0..p).map(|i| (ps[4 * i] as usize, ps[4 * i + 1])).collect();
                let out_len = if cyclic { n_or_la } else { n_or_la + lens.iter().map(|l| l - 1).sum::<usize>() };
                let filters = lens.iter().map(|&l| vec![0; l]).collect();
                reqs.insert(w[1].to_string(), VReq { m, req: Req { cyclic, n_or_la, out_len, filters }, params, app: vec![] });
            }
            Some("filt") => {
                let v = reqs.get_mut(w[1]).expect("filt before req");
                let vals = nums(&w[2..]);
                let mut at = 0;
                for f in v.req.filters.iter_mut() {
                    let l = f.len();
                    f.copy_from_slice(&vals[at..at + l]);
                    at += l;
                }
            }
            Some("app") if w[4] == "1" && w[2] != "direct" => {
                let v = reqs.get_mut(w[1]).expect("app before req");
                v.app.push((w[2].to_string(), w[3].parse().unwrap()));
            }
            Some("run") if w[2] == "direct" => {
                let v = &reqs[w[1]];
                let xl = if v.req.cyclic { v.req.n_or_la } else { v.req.n_or_la };
                let vals = nums(&w[4..]);
                let (x, y) = vals.split_at(xl);
                runs += 1;
                match v.m {
                    17 => check_line::<17>(v, x, y, number + 1, &mut bad, &mut evals),
                    65521 => check_line::<65521>(v, x, y, number + 1, &mut bad, &mut evals),
                    998244353 => check_line::<998244353>(v, x, y, number + 1, &mut bad, &mut evals),
                    m => {
                        eprintln!("line {}: modulus {m} not compiled in", number + 1);
                        exit(2)
                    }
                }
            }
            _ => {}
        }
    }
    println!("vectors: {runs} direct runs, {evals} plan evaluations, {bad} mismatches");
    exit(if bad == 0 && runs > 0 { 0 } else { 1 });
}

// ---------- bench ----------

fn xorshift(s: &mut u32) -> u32 {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    *s ^= *s << 5;
    *s
}

fn random(len: usize, m: u64, s: &mut u32) -> Vec<u64> {
    (0..len).map(|_| xorshift(s) as u64 % m).collect()
}

type Plan<'a> = (&'static str, Box<dyn Fn() -> Vec<u64> + 'a>);

/// Run the plans of one configuration: check them against the first, then time them.
fn time_plans(config: &str, n: usize, plans: &[Plan]) {
    let reference = (plans[0].1)();
    for (name, f) in plans {
        if f() != reference {
            eprintln!("{config} {n}: {name} differs from {}", plans[0].0);
            exit(1);
        }
    }
    let reps: Vec<u32> = plans
        .iter()
        .map(|(_, f)| {
            let t = Instant::now();
            black_box(f());
            let ns = t.elapsed().as_nanos().max(1);
            (5_000_000 / ns + 1).min(1 << 20) as u32
        })
        .collect();
    let mut times = vec![Vec::new(); plans.len()];
    for _ in 0..31 {
        for (i, (_, f)) in plans.iter().enumerate() {
            let t = Instant::now();
            for _ in 0..reps[i] {
                black_box(f());
            }
            times[i].push(t.elapsed().as_nanos() as f64 / reps[i] as f64);
        }
    }
    for (i, (name, _)) in plans.iter().enumerate() {
        let ts: Vec<String> = times[i].iter().map(|t| format!("{t:.1}")).collect();
        println!("time {config} {n} {name} {} {}", reps[i], ts.join(" "));
    }
}

/// All signals of a request through one plan; the precomputation is inside, once per request.
fn plans_for<'a, const M: u64>(r: &'a Req, xs: &'a [Vec<u64>], n: usize, w: u64, quad_too: bool,
                                 conv8_too: bool) -> Vec<Plan<'a>> {
    let mut plans: Vec<Plan<'a>> = vec![
        ("direct", Box::new(move || xs.iter().flat_map(|x| direct::<M>(r, black_box(x))).collect())),
        ("directCombined", Box::new(move || {
            let h = combine::<M>(r);
            xs.iter().flat_map(|x| direct_combined::<M>(r, &h, black_box(x))).collect()
        })),
    ];
    let mut kinds = vec![(Kind::Radix, "radix2Staged", "radix2Fused")];
    if quad_too {
        kinds.push((Kind::Quad, "nttStaged", "nttFused"));
    }
    for (kind, sname, fname) in kinds {
        plans.push((sname, Box::new(move || {
            let t = transform::<M>(kind, n, w);
            let sp = spectra::<M>(&t, r);
            xs.iter().flat_map(|x| staged::<M>(&t, &sp, r, black_box(x))).collect()
        })));
        plans.push((fname, Box::new(move || {
            let t = transform::<M>(kind, n, w);
            let h = product::<M>(&t, r);
            xs.iter().flat_map(|x| fused::<M>(&t, &h, r, black_box(x))).collect()
        })));
    }
    if conv8_too {
        plans.push(("conv8", Box::new(move || xs.iter().flat_map(|x| conv8_staged(r, black_box(x))).collect())));
    }
    plans
}

fn bench() {
    const P: u64 = 998244353;
    let mut seed = 0x2545F491u32;
    // Cyclic, s = 2 full-length filters, k in {1, 16}, n = 2^t, 1 <= t <= 11.
    for k in [1usize, 16] {
        for t in 1..=11 {
            let n = 1usize << t;
            let r = Req { cyclic: true, n_or_la: n, out_len: n, filters: vec![random(n, P, &mut seed), random(n, P, &mut seed)] };
            let xs: Vec<Vec<u64>> = (0..k).map(|_| random(n, P, &mut seed)).collect();
            let w = powm::<P>(3, (P - 1) / n as u64);
            time_plans(&format!("cyclic-k{k}"), n, &plans_for::<P>(&r, &xs, n, w, n <= 512, false));
        }
    }
    // Linear, one filter of length 3, k = 16, la = 2^j, 4 <= j <= 11, transforms of length 2 la.
    for j in 4..=11 {
        let la = 1usize << j;
        let n = 2 * la;
        let r = Req { cyclic: false, n_or_la: la, out_len: la + 2, filters: vec![random(3, P, &mut seed)] };
        let xs: Vec<Vec<u64>> = (0..16).map(|_| random(la, P, &mut seed)).collect();
        let w = powm::<P>(3, (P - 1) / n as u64);
        time_plans("linear-l3-k16", la, &plans_for::<P>(&r, &xs, n, w, false, false));
    }
    // n = 8 modulo 65521, s = 2, k = 16: the emitted conv8 against the hand-written plans.
    {
        const Q: u64 = 65521;
        let r = Req { cyclic: true, n_or_la: 8, out_len: 8, filters: vec![random(8, Q, &mut seed), random(8, Q, &mut seed)] };
        let xs: Vec<Vec<u64>> = (0..16).map(|_| random(8, Q, &mut seed)).collect();
        time_plans("conv8-k16", 8, &plans_for::<Q>(&r, &xs, 8, 7669, true, true));
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("check") if args.len() == 3 => check(&args[2]),
        Some("bench") if args.len() == 2 => bench(),
        _ => {
            eprintln!("usage: bench_cpu (check VECTORS_FILE | bench)");
            exit(2)
        }
    }
}

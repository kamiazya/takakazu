//! Realizations of reachability and bounded least-weight walks over the Boolean and min-plus
//! semirings, written by hand from PREREGISTRATION.md (sections 3 and 10). Not generated and not
//! proven: their agreement with the Lean definitions is tested on the vectors (vectors_cpu.rs).
//!
//! Min-plus values are `Option<u64>` (`None` is infinity); the u32 words of the fixed-width
//! realizations use `u32::MAX` as infinity.

/// A weighted directed graph: `n` vertices and edges `(u, v, w)`, all ends below `n`.
pub struct WGraph {
    pub n: usize,
    pub edges: Vec<(usize, usize, u64)>,
}

/// Which variant to run: the realization itself, or one with a fault (a negative control).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mutant {
    None,
    /// The CSR product reads each row from the positions of the next row.
    CsrRowPtrShift,
    /// The saturating sum without its overflow test (so it wraps).
    SatNoOverflowTest,
    /// The Jacobi round reads the labels of the round being computed.
    JacobiInPlace,
}

fn min_opt(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn plus_opt(a: Option<u64>, w: u64) -> Option<u64> {
    a.map(|x| x + w)
}

/// The min-plus adjacency: the least weight of the edges `(u, v, .)`.
pub fn adjacency(g: &WGraph) -> Vec<Vec<Option<u64>>> {
    let mut a = vec![vec![None; g.n]; g.n];
    for &(u, v, w) in &g.edges {
        a[u][v] = min_opt(a[u][v], Some(w));
    }
    a
}

/// `ident + A` in min-plus.
pub fn with_ident(a: &[Vec<Option<u64>>]) -> Vec<Vec<Option<u64>>> {
    let mut b = a.to_vec();
    for (i, row) in b.iter_mut().enumerate() {
        row[i] = min_opt(row[i], Some(0));
    }
    b
}

/// `k` dense vector-matrix products from the unit vector of `s`.
pub fn dense_steps(a: &[Vec<Option<u64>>], s: usize, k: usize) -> Vec<Option<u64>> {
    let n = a.len();
    let mut x = vec![None; n];
    x[s] = Some(0);
    for _ in 0..k {
        let mut y = vec![None; n];
        for (j, yj) in y.iter_mut().enumerate() {
            let mut acc = None;
            for l in 0..n {
                if let (Some(xl), Some(alj)) = (x[l], a[l][j]) {
                    acc = min_opt(acc, Some(xl + alj));
                }
            }
            *yj = acc;
        }
        x = y;
    }
    x
}

/// `k` products over the edge list, each pushing the edges in order from `inf`.
pub fn coo_steps(g: &WGraph, s: usize, k: usize) -> Vec<Option<u64>> {
    let mut x = vec![None; g.n];
    x[s] = Some(0);
    for _ in 0..k {
        let mut y = vec![None; g.n];
        for &(u, v, w) in &g.edges {
            y[v] = min_opt(y[v], plus_opt(x[u], w));
        }
        x = y;
    }
    x
}

/// Compressed sparse rows, built by a counting sort on the row (stable inside a row).
pub struct Csr {
    pub row_ptr: Vec<usize>,
    pub col: Vec<usize>,
    pub val: Vec<u64>,
}

pub fn build_csr(g: &WGraph) -> Csr {
    let mut row_ptr = vec![0usize; g.n + 1];
    for &(u, _, _) in &g.edges {
        row_ptr[u + 1] += 1;
    }
    for i in 0..g.n {
        row_ptr[i + 1] += row_ptr[i];
    }
    let mut fill = row_ptr.clone();
    let mut col = vec![0usize; g.edges.len()];
    let mut val = vec![0u64; g.edges.len()];
    for &(u, v, w) in &g.edges {
        col[fill[u]] = v;
        val[fill[u]] = w;
        fill[u] += 1;
    }
    Csr { row_ptr, col, val }
}

/// `k` products over the CSR layout.
pub fn csr_steps(c: &Csr, n: usize, s: usize, k: usize, m: Mutant) -> Vec<Option<u64>> {
    let mut x = vec![None; n];
    x[s] = Some(0);
    for _ in 0..k {
        let mut y = vec![None; n];
        for u in 0..n {
            let (lo, hi) = if m == Mutant::CsrRowPtrShift {
                (c.row_ptr[(u + 1).min(n)], c.row_ptr[(u + 2).min(n)])
            } else {
                (c.row_ptr[u], c.row_ptr[u + 1])
            };
            for p in lo..hi {
                y[c.col[p]] = min_opt(y[c.col[p]], plus_opt(x[u], c.val[p]));
            }
        }
        x = y;
    }
    x
}

/// `k` Bellman-Ford rounds, each reading only the labels of the previous round.
pub fn jacobi(g: &WGraph, s: usize, k: usize, m: Mutant) -> Vec<Option<u64>> {
    let mut d = vec![None; g.n];
    d[s] = Some(0);
    for _ in 0..k {
        let mut y = d.clone();
        for &(u, v, w) in &g.edges {
            let from = if m == Mutant::JacobiInPlace { y[u] } else { d[u] };
            y[v] = min_opt(y[v], plus_opt(from, w));
        }
        d = y;
    }
    d
}

/// `k` Bellman-Ford rounds updating the labels in place, in edge-list order.
pub fn in_place(g: &WGraph, s: usize, k: usize) -> Vec<Option<u64>> {
    let mut d = vec![None; g.n];
    d[s] = Some(0);
    for _ in 0..k {
        for &(u, v, w) in &g.edges {
            d[v] = min_opt(d[v], plus_opt(d[u], w));
        }
    }
    d
}

/// The Boolean adjacency, with or without the identity.
pub fn bool_matrix(g: &WGraph, with_identity: bool) -> Vec<Vec<bool>> {
    let mut a = vec![vec![false; g.n]; g.n];
    for &(u, v, _) in &g.edges {
        a[u][v] = true;
    }
    if with_identity {
        for (i, row) in a.iter_mut().enumerate() {
            row[i] = true;
        }
    }
    a
}

/// `k` dense Boolean products from the unit vector of `s`.
pub fn bool_dense_steps(a: &[Vec<bool>], s: usize, k: usize) -> Vec<bool> {
    let n = a.len();
    let mut x = vec![false; n];
    x[s] = true;
    for _ in 0..k {
        let mut y = vec![false; n];
        for (j, yj) in y.iter_mut().enumerate() {
            *yj = (0..n).any(|l| x[l] && a[l][j]);
        }
        x = y;
    }
    x
}

/// `k` dense Boolean products, with or without the identity.
pub fn bool_steps(g: &WGraph, s: usize, k: usize, with_identity: bool) -> Vec<bool> {
    bool_dense_steps(&bool_matrix(g, with_identity), s, k)
}

/// `k` Boolean products over `ident + A` in the CSR layout: each step starts from the vector
/// (the identity) and pushes the entries row by row.
pub fn bool_csr_at_most(c: &Csr, n: usize, s: usize, k: usize) -> Vec<bool> {
    let mut x = vec![false; n];
    x[s] = true;
    for _ in 0..k {
        let mut y = x.clone();
        for u in 0..n {
            if x[u] {
                for p in c.row_ptr[u]..c.row_ptr[u + 1] {
                    y[c.col[p]] = true;
                }
            }
        }
        x = y;
    }
    x
}

/// `k` Jacobi Bellman-Ford rounds over the CSR layout.
pub fn jacobi_csr(c: &Csr, n: usize, s: usize, k: usize) -> Vec<Option<u64>> {
    let mut d = vec![None; n];
    d[s] = Some(0);
    for _ in 0..k {
        let mut y = d.clone();
        for u in 0..n {
            if let Some(du) = d[u] {
                for p in c.row_ptr[u]..c.row_ptr[u + 1] {
                    y[c.col[p]] = min_opt(y[c.col[p]], Some(du + c.val[p]));
                }
            }
        }
        d = y;
    }
    d
}

/// The saturating sum of two words, `u32::MAX` standing for infinity.
pub fn sat_add(a: u32, b: u32, m: Mutant) -> u32 {
    let s = a.wrapping_add(b);
    if m != Mutant::SatNoOverflowTest && s < a {
        u32::MAX
    } else {
        s
    }
}

/// `k` dense products over `ident + clamp(A)` in u32 words: saturating (`wrap = false`) or
/// wrapping.
pub fn word_steps(g: &WGraph, s: usize, k: usize, wrap: bool, m: Mutant) -> Vec<u32> {
    let n = g.n;
    let mut a = vec![vec![u32::MAX; n]; n];
    for &(u, v, w) in &g.edges {
        let c = if w < u32::MAX as u64 { w as u32 } else { u32::MAX };
        a[u][v] = a[u][v].min(c);
    }
    for (i, row) in a.iter_mut().enumerate() {
        row[i] = row[i].min(0);
    }
    let mut x = vec![u32::MAX; n];
    x[s] = 0;
    for _ in 0..k {
        let mut y = vec![u32::MAX; n];
        for (j, yj) in y.iter_mut().enumerate() {
            let mut acc = u32::MAX;
            for l in 0..n {
                let t = if wrap { x[l].wrapping_add(a[l][j]) } else { sat_add(x[l], a[l][j], m) };
                acc = acc.min(t);
            }
            *yj = acc;
        }
        x = y;
    }
    x
}

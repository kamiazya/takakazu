//! Hand-written validators and conversions of the four graph storages, written from
//! PREREGISTRATION.md (section 4) and the counting conventions of
//! GraphRepresentations/Cost.lean. Not generated and not proven: its agreement with compiled
//! Lean is tested on the vectors (vectors_cpu.rs). Each conversion adds to `cnt` one for every
//! read and every write of a storage word (initialization included), which vectors_cpu.rs
//! compares with the Lean counting functions.

/// An edge `(u, v, w)`.
pub type Edge = (u32, u32, u32);

/// The dense matrix entry for "no edge"; a weight of `u32::MAX` is unsupported in the dense
/// matrix.
pub const NONE: u32 = u32::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Csr {
    pub n: usize,
    pub row_ptr: Vec<u32>,
    pub col: Vec<u32>,
    pub val: Vec<u32>,
}

/// Which test of the CSR validator to leave out (negative controls 11 and 12).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Skip {
    Nothing,
    Monotone,
    LastOffset,
}

pub fn edges_valid(n: usize, es: &[Edge]) -> bool {
    es.iter().all(|&(u, v, _)| (u as usize) < n && (v as usize) < n)
}

pub fn adj_valid(n: usize, rows: &[Vec<(u32, u32)>]) -> bool {
    rows.len() == n && rows.iter().all(|r| r.iter().all(|&(v, _)| (v as usize) < n))
}

pub fn dense_valid(n: usize, cells: &[u32]) -> bool {
    cells.len() == n * n
}

/// The CSR validator; `cnt` counts the reads of offsets and columns.
pub fn csr_valid(c: &Csr, weighted: bool, skip: Skip, cnt: &mut u64) -> bool {
    let n = c.n;
    let m = c.col.len();
    if c.row_ptr.len() != n + 1 {
        return false;
    }
    *cnt += 2;
    if c.row_ptr[0] != 0 || (skip != Skip::LastOffset && c.row_ptr[n] as usize != m) {
        return false;
    }
    let mut ok = true;
    for i in 0..n {
        *cnt += 2;
        if skip != Skip::Monotone && c.row_ptr[i] > c.row_ptr[i + 1] {
            ok = false;
        }
    }
    for p in 0..m {
        *cnt += 1;
        if c.col[p] as usize >= n {
            ok = false;
        }
    }
    ok && c.val.len() == if weighted { m } else { 0 }
}

/// Edge list to CSR by a counting sort on the source, stable inside a row.
pub fn csr_of_edges(n: usize, es: &[Edge], cnt: &mut u64) -> Csr {
    let m = es.len();
    let mut row_ptr = vec![0u32; n + 1];
    *cnt += (n + 1) as u64;
    for &(u, _, _) in es {
        row_ptr[u as usize + 1] += 1;
        *cnt += 3;
    }
    for i in 0..n {
        row_ptr[i + 1] += row_ptr[i];
        *cnt += 3;
    }
    let mut fill: Vec<u32> = row_ptr[..n].to_vec();
    *cnt += 2 * n as u64;
    let mut col = vec![0u32; m];
    let mut val = vec![0u32; m];
    *cnt += 2 * m as u64;
    for &(u, v, w) in es {
        let p = fill[u as usize] as usize;
        col[p] = v;
        val[p] = w;
        fill[u as usize] += 1;
        *cnt += 7;
    }
    Csr { n, row_ptr, col, val }
}

/// CSR to edge list, row by row.
pub fn edges_of_csr(c: &Csr, cnt: &mut u64) -> Vec<Edge> {
    let mut es = Vec::with_capacity(c.col.len());
    let mut lo = c.row_ptr[0] as usize;
    *cnt += 1;
    for u in 0..c.n {
        let hi = c.row_ptr[u + 1] as usize;
        *cnt += 1;
        for p in lo..hi {
            es.push((u as u32, c.col[p], c.val[p]));
            *cnt += 5;
        }
        lo = hi;
    }
    es
}

pub fn adj_of_edges(n: usize, es: &[Edge]) -> Vec<Vec<(u32, u32)>> {
    let mut rows = vec![Vec::new(); n];
    for &(u, v, w) in es {
        rows[u as usize].push((v, w));
    }
    rows
}

pub fn edges_of_adj(rows: &[Vec<(u32, u32)>]) -> Vec<Edge> {
    let mut es = Vec::new();
    for (u, r) in rows.iter().enumerate() {
        for &(v, w) in r {
            es.push((u as u32, v, w));
        }
    }
    es
}

/// Edge list to dense matrix, combining repeated pairs with the minimum.
pub fn dense_of_edges(n: usize, es: &[Edge], cnt: &mut u64) -> Vec<u32> {
    let mut d = vec![NONE; n * n];
    *cnt += (n * n) as u64;
    for &(u, v, w) in es {
        let k = u as usize * n + v as usize;
        let old = d[k];
        d[k] = if old == NONE || w < old { w } else { old };
        *cnt += 5;
    }
    d
}

/// Dense matrix to edge list, row-major.
pub fn edges_of_dense(n: usize, d: &[u32], cnt: &mut u64) -> Vec<Edge> {
    let mut es = Vec::new();
    for u in 0..n {
        for v in 0..n {
            *cnt += 1;
            if d[u * n + v] != NONE {
                es.push((u as u32, v as u32, d[u * n + v]));
                *cnt += 3;
            }
        }
    }
    es
}

/// CSR to dense matrix, combining repeated pairs with the minimum.
pub fn dense_of_csr(c: &Csr, cnt: &mut u64) -> Vec<u32> {
    let n = c.n;
    let mut d = vec![NONE; n * n];
    *cnt += (n * n) as u64 + 1;
    let mut lo = c.row_ptr[0] as usize;
    for u in 0..n {
        let hi = c.row_ptr[u + 1] as usize;
        *cnt += 1;
        for p in lo..hi {
            let k = u * n + c.col[p] as usize;
            let w = c.val[p];
            let old = d[k];
            d[k] = if old == NONE || w < old { w } else { old };
            *cnt += 4;
        }
        lo = hi;
    }
    d
}

/// Dense matrix to CSR, rows by increasing column.
pub fn csr_of_dense(n: usize, d: &[u32], cnt: &mut u64) -> Csr {
    let mut row_ptr = vec![0u32];
    let mut col = Vec::new();
    let mut val = Vec::new();
    *cnt += 1;
    for u in 0..n {
        for v in 0..n {
            *cnt += 1;
            if d[u * n + v] != NONE {
                col.push(v as u32);
                val.push(d[u * n + v]);
                *cnt += 2;
            }
        }
        row_ptr.push(col.len() as u32);
        *cnt += 1;
    }
    Csr { n, row_ptr, col, val }
}

/// Every row has strictly increasing columns.
pub fn canonical(c: &Csr) -> bool {
    (0..c.n).all(|u| {
        let (lo, hi) = (c.row_ptr[u] as usize, c.row_ptr[u + 1] as usize);
        (lo + 1..hi).all(|p| c.col[p - 1] < c.col[p])
    })
}

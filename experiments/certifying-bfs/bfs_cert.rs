//! A checker of breadth-first-search certificates, a BFS that produces them and SHA-256, written
//! by hand from PREREGISTRATION.md (sections 3.2 and 3.3). Not generated and not proven: its
//! agreement with the Lean checker `CertifyingBfs.check` is tested on the vectors
//! (vectors_cpu.rs).

/// A directed graph: `n` vertices and a list of edges.
pub struct Graph {
    pub n: u64,
    pub edges: Vec<(u64, u64)>,
}

/// A certificate: labels (`None` for unreachable), parents and the binding digest (lowercase hex).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    pub dist: Vec<Option<u64>>,
    pub parent: Vec<Option<u64>>,
    pub digest: String,
}

// ---------------------------------------------------------------- SHA-256 (FIPS 180-4)

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 over bytes fed incrementally.
pub struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    len: usize,
    total: u64,
}

impl Sha256 {
    pub fn new() -> Self {
        Sha256 {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0; 64],
            len: 0,
            total: 0,
        }
    }

    fn compress(&mut self) {
        let mut w = [0u32; 64];
        for t in 0..16 {
            w[t] = u32::from_be_bytes([
                self.buf[4 * t],
                self.buf[4 * t + 1],
                self.buf[4 * t + 2],
                self.buf[4 * t + 3],
            ]);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[t]).wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in self.h.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *x = x.wrapping_add(y);
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        self.total += bytes.len() as u64;
        while !bytes.is_empty() {
            let k = (64 - self.len).min(bytes.len());
            self.buf[self.len..self.len + k].copy_from_slice(&bytes[..k]);
            self.len += k;
            bytes = &bytes[k..];
            if self.len == 64 {
                self.compress();
                self.len = 0;
            }
        }
    }

    pub fn hex(mut self) -> String {
        let bits = self.total.wrapping_mul(8);
        self.update(&[0x80]);
        while self.len != 56 {
            self.update(&[0]);
        }
        self.update(&bits.to_be_bytes());
        self.h.iter().map(|x| format!("{:08x}", x)).collect()
    }
}

/// The binding digest: SHA-256 of "BFS1" and the 32-bit little-endian words n, s, m and the
/// ends of every edge. The words are taken modulo 2^32, as in the Lean `pushWord`; the checker
/// rejects any value that does not fit.
pub fn binding_digest(g: &Graph, s: u64) -> String {
    let mut h = Sha256::new();
    h.update(b"BFS1");
    let mut words: Vec<u8> = Vec::with_capacity(12 + 8 * g.edges.len());
    for w in [g.n, s, g.edges.len() as u64] {
        words.extend_from_slice(&(w as u32).to_le_bytes());
    }
    for &(u, v) in &g.edges {
        words.extend_from_slice(&(u as u32).to_le_bytes());
        words.extend_from_slice(&(v as u32).to_le_bytes());
    }
    h.update(&words);
    h.hex()
}

// ---------------------------------------------------------------- checker

/// A condition that a deliberately wrong checker leaves out, for the negative controls of the
/// differential test (vectors_cpu.rs --mutant); `Skip::Nothing` is the checker.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Skip {
    Nothing,
    /// the parent edge `(parent[v], v)` is not required to exist
    ParentEdge,
    /// the edge inequality `dist[v] <= dist[u] + 1` is not checked
    EdgeInequality,
    /// `dist[v] = dist[parent[v]] + 1` is not checked
    Level,
    /// the digest is not compared
    Digest,
}

/// Conditions 1 to 6 of section 3.2: the structure, without the digest. O(n + m).
pub fn check_core(g: &Graph, s: u64, c: &Cert) -> bool {
    check_core_skip(g, s, c, Skip::Nothing)
}

/// `check_core`, with the condition `skip` left out.
pub fn check_core_skip(g: &Graph, s: u64, c: &Cert, skip: Skip) -> bool {
    let n = g.n;
    if n >= 1 << 32 || g.edges.len() as u64 >= 1 << 32 || s >= n {
        return false;
    }
    if c.dist.len() as u64 != n || c.parent.len() as u64 != n {
        return false;
    }
    let n = n as usize;
    let dist = |v: u64| -> Option<u64> { c.dist.get(v as usize).copied().flatten() };
    // Edge pass: ends in range, the edge inequality, and the marks of the parent edges.
    let mut marked = vec![false; n];
    for &(u, v) in &g.edges {
        if u >= n as u64 || v >= n as u64 {
            return false;
        }
        if let Some(du) = dist(u) {
            match dist(v) {
                None => return false,
                Some(dv) => {
                    if dv > du.saturating_add(1) && skip != Skip::EdgeInequality {
                        return false;
                    }
                }
            }
        }
        if c.parent[v as usize] == Some(u) {
            marked[v as usize] = true;
        }
    }
    // Vertex pass.
    for v in 0..n {
        let (d, p) = (c.dist[v], c.parent[v]);
        if v as u64 == s {
            if d != Some(0) || p.is_some() {
                return false;
            }
            continue;
        }
        match (d, p) {
            (None, None) => {}
            (Some(d), Some(u)) => {
                if !marked[v] && skip != Skip::ParentEdge {
                    return false;
                }
                match dist(u) {
                    Some(du) if du.checked_add(1) == Some(d) => {}
                    Some(_) if skip == Skip::Level => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}

/// The checker: the structure and the binding digest.
pub fn check(g: &Graph, s: u64, c: &Cert) -> bool {
    check_skip(g, s, c, Skip::Nothing)
}

/// `check`, with the condition `skip` left out.
pub fn check_skip(g: &Graph, s: u64, c: &Cert, skip: Skip) -> bool {
    check_core_skip(g, s, c, skip) && (skip == Skip::Digest || c.digest == binding_digest(g, s))
}

// ---------------------------------------------------------------- BFS (unproven producer)

/// The labels and parents of a BFS from `s < n`, over adjacency lists in compressed form that
/// keep the order of the edge list. Edges with an end out of range are skipped.
pub fn bfs_arrays(g: &Graph, s: u64) -> (Vec<Option<u64>>, Vec<Option<u64>>) {
    let n = g.n as usize;
    let mut start = vec![0usize; n + 1];
    for &(u, v) in &g.edges {
        if (u as usize) < n && (v as usize) < n {
            start[u as usize + 1] += 1;
        }
    }
    for i in 0..n {
        start[i + 1] += start[i];
    }
    let mut fill = start.clone();
    let mut adj = vec![0usize; start[n]];
    for &(u, v) in &g.edges {
        if (u as usize) < n && (v as usize) < n {
            adj[fill[u as usize]] = v as usize;
            fill[u as usize] += 1;
        }
    }
    let mut dist: Vec<Option<u64>> = vec![None; n];
    let mut parent: Vec<Option<u64>> = vec![None; n];
    let mut queue = Vec::with_capacity(n);
    dist[s as usize] = Some(0);
    queue.push(s as usize);
    let mut head = 0;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        let du = dist[u].unwrap_or(0);
        for &v in &adj[start[u]..start[u + 1]] {
            if dist[v].is_none() {
                dist[v] = Some(du + 1);
                parent[v] = Some(u as u64);
                queue.push(v);
            }
        }
    }
    (dist, parent)
}

/// BFS with the binding digest; `None` when `s` is not a vertex.
pub fn bfs(g: &Graph, s: u64) -> Option<Cert> {
    if s >= g.n {
        return None;
    }
    let (dist, parent) = bfs_arrays(g, s);
    Some(Cert { dist, parent, digest: binding_digest(g, s) })
}

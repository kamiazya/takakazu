// Hand-written harness part shared by run_e and run_x1 (research-only). It runs the 308 calls (307 reference cases
// of Lean's interpreter + one 70000-element input), writes one JSON record per call, and counts value differences.
// The facts it observes itself (input length, outcome, digest of the returned value) are computed here with its
// own FNV-1a, independent of `path::digest`.
include!("../data/vectors.rs");

use pipe::path::{class, Class, CpuWhy, Event, HostReason, Outcome};
use std::fmt::Write as _;

pub fn xs32(mut x: u32) -> u32 {
    x ^= x << 13;
    x ^= x >> 17;
    x ^ (x << 5)
}

pub fn big_input() -> Vec<u32> {
    let (len, seed, mask, _, _) = BIG;
    let mut s = seed;
    (0..len)
        .map(|_| {
            s = xs32(s);
            if mask { s & 0xEFFF_FFFF } else { s }
        })
        .collect()
}

fn fnv32(a: &[u32]) -> u32 {
    a.iter().fold(2166136261u32, |h, &x| (h ^ x).wrapping_mul(16777619))
}

/// The harness's own 64-bit FNV-1a (same definition as `path::digest`, separate code).
pub fn own_digest(xs: &[u32]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for b in xs.iter().flat_map(|x| x.to_le_bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100_0000_01b3);
    }
    h
}

/// The 308 calls: (k, input, expected) where expected is `Some(Ok(vec))`/`Some(Err(v))` for the cases and `None`
/// for the big input (checked by FNV-1a-32).
pub fn calls() -> Vec<(u32, Vec<u32>, Option<Result<Vec<u32>, u32>>)> {
    let mut v: Vec<_> = CASES.iter().map(|(k, xs, w)| (*k, xs.to_vec(), Some(w.map(|w| w.to_vec())))).collect();
    v.push((BIG.3, big_input(), None));
    v
}

/// Value check against Lean: `true` if equal.
pub fn matches_lean(got: &Result<Vec<u32>, u32>, want: &Option<Result<Vec<u32>, u32>>) -> bool {
    match want {
        Some(w) => got == w,
        None => got.as_ref().map(|v| fnv32(v)).map_err(|e| *e) == BIG.4,
    }
}

fn hex(d: u64) -> String {
    format!("\"{d:016x}\"")
}

pub fn ev_json(e: &Event) -> String {
    let why = |w: &CpuWhy| match w {
        CpuWhy::CallerChose => "caller_chose",
        CpuWhy::NoDevice => "no_device",
        CpuWhy::AfterGpuError => "after_gpu_error",
    };
    match e {
        Event::GpuEntry => "{\"e\":\"gpu_entry\"}".into(),
        Event::CpuEntry(w) => format!("{{\"e\":\"cpu_entry\",\"why\":\"{}\"}}", why(w)),
        Event::HostReturn(r) => format!("{{\"e\":\"host_return\",\"reason\":\"{}\"}}", reason(r)),
        Event::Dispatched { stages, len } => format!("{{\"e\":\"dispatched\",\"stages\":{stages},\"len\":{len}}}"),
        Event::ReadBack { len, digest } => format!("{{\"e\":\"read_back\",\"len\":{len},\"digest\":{}}}", hex(*digest)),
        Event::DeviceError => "{\"e\":\"device_error\"}".into(),
        Event::ResultUsed { len, digest } => format!("{{\"e\":\"result_used\",\"len\":{len},\"digest\":{}}}", hex(*digest)),
        Event::Exit(Outcome::Ok { len, digest }) => format!("{{\"e\":\"exit\",\"outcome\":\"ok\",\"len\":{len},\"digest\":{}}}", hex(*digest)),
        Event::Exit(Outcome::ModelErr) => "{\"e\":\"exit\",\"outcome\":\"model_err\"}".into(),
        Event::Exit(Outcome::DeviceErr) => "{\"e\":\"exit\",\"outcome\":\"device_err\"}".into(),
    }
}

fn reason(r: &HostReason) -> &'static str {
    match r {
        HostReason::Validation => "validation",
        HostReason::EmptyInput => "empty_input",
        HostReason::DeviceLost => "device_lost",
        HostReason::TooLarge => "too_large",
        HostReason::UnknownStage => "unknown_stage",
    }
}

pub fn class_str(events: &[Event]) -> String {
    match class(events) {
        Class::HostEarly(r @ (HostReason::Validation | HostReason::EmptyInput)) => format!("host_early:{}", reason(&r)),
        Class::HostEarly(r) => format!("host_early:other:{}", reason(&r)),
        Class::DispatchedNotRead => "dispatched_not_read".into(),
        Class::DeviceReadBackUsed => "device_read_back_used".into(),
        Class::DeclaredCpu(CpuWhy::CallerChose) => "declared_cpu:caller_chose".into(),
        Class::DeclaredCpu(CpuWhy::NoDevice) => "declared_cpu:no_device".into(),
        Class::DeclaredCpu(CpuWhy::AfterGpuError) => "declared_cpu:after_gpu_error".into(),
        Class::Incomplete => "incomplete".into(),
    }
}

/// What the caller saw: "ok" with the value, "model_err", or "device_err".
pub enum Seen {
    Ok(Vec<u32>),
    ModelErr(u32),
    DeviceErr,
}

/// `p3_double`: the harness was compiled with the Cargo feature `p3_double` (set only by `assemble.sh double`).
/// `stages`: the stage names of the compiled crate. Both are post-review additions.
pub fn header(fixture: &str, mode: &str, runtime: &str, adapter: &str, calls: usize, p3_double: bool, stages: &[&str]) -> String {
    let control = std::env::var("P3_CONTROL").unwrap_or_else(|_| "none".into());
    format!(
        "{{\"header\":true,\"fixture\":\"{fixture}\",\"mode\":\"{mode}\",\"runtime\":\"{runtime}\",\"p3_double\":{p3_double},\"stages\":{stages:?},\"adapter\":{:?},\"calls\":{calls},\"control\":{control:?},\"facts\":{{\"length_preserving_before_segment\":true,\"fallible_after_segment\":false}}}}",
        adapter
    )
}

pub fn record_line(i: usize, input: &[u32], seen: &Seen, claim: &str, events: &[Event]) -> String {
    let mut s = format!("{{\"call\":{i},\"in_len\":{},", input.len());
    match seen {
        Seen::Ok(v) => write!(s, "\"outcome\":\"ok\",\"out_len\":{},\"out_digest\":{},", v.len(), hex(own_digest(v))).unwrap(),
        Seen::ModelErr(_) => s.push_str("\"outcome\":\"model_err\","),
        Seen::DeviceErr => s.push_str("\"outcome\":\"device_err\","),
    }
    let evs: Vec<String> = events.iter().map(ev_json).collect();
    write!(s, "\"claim\":\"{claim}\",\"class_rust\":\"{}\",\"events\":[{}]}}", class_str(events), evs.join(",")).unwrap();
    s
}

/// Spins a future to completion with a no-op waker (the runtime's wait wakes itself; no executor dependency).
pub fn block_on<F: std::future::Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    loop {
        if let std::task::Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
    }
}

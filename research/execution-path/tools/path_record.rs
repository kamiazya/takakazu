//! Per-call execution-path record (research-only; fixed text carried by the generator, no dependency).
//!
//! The generated root and the runtime emit `Event`s into a caller-owned `Sink`. The record observes only: no value
//! computed by the model reads it. `()` is the no-op sink (`ON = false`: no digest is computed). A record is a
//! self-report; an evidence checker decides what counts (see `class`).

/// Why a call finished on the host without dispatching to the device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostReason {
    /// A model stage before the device segment rejected an input value.
    Validation,
    /// The segment input was empty (zero-size bindings are invalid; the model's answer needs no device).
    EmptyInput,
    /// Other: the device was already lost.
    DeviceLost,
    /// Other: more elements than one dispatch or binding can hold.
    TooLarge,
    /// Other: a stage name without a pipeline.
    UnknownStage,
}

/// Why a declared CPU realisation was used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CpuWhy {
    /// The caller named the CPU site.
    CallerChose,
    /// No device was given.
    NoDevice,
    /// A GPU attempt in the same call failed.
    AfterGpuError,
}

/// How a call ended, as returned to the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Ok { len: u64, digest: u64 },
    ModelErr,
    DeviceErr,
}

/// One execution-path event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The GPU realisation was entered.
    GpuEntry,
    /// A declared CPU realisation was entered.
    CpuEntry(CpuWhy),
    /// The call (or its device segment) finished on the host without a dispatch.
    HostReturn(HostReason),
    /// Command buffers with `stages` compute passes over `len` elements were submitted.
    Dispatched { stages: u32, len: u64 },
    /// The device result was mapped and copied to the host.
    ReadBack { len: u64, digest: u64 },
    /// The device reported an error after submission (map, validation scope, loss).
    DeviceError,
    /// The generated code took the segment's value and continued with it.
    ResultUsed { len: u64, digest: u64 },
    /// The call returned.
    Exit(Outcome),
}

/// Receiver of events. Owned by the caller.
pub trait Sink {
    /// `false` for sinks that ignore events; the emitters skip digests then.
    const ON: bool = true;
    fn event(&mut self, e: Event);
}

impl Sink for () {
    const ON: bool = false;
    #[inline(always)]
    fn event(&mut self, _e: Event) {}
}

/// The events of one call.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Record {
    pub events: Vec<Event>,
}

impl Sink for Record {
    fn event(&mut self, e: Event) {
        self.events.push(e);
    }
}

/// 64-bit FNV-1a over the u32 words (little-endian bytes).
pub fn digest(xs: &[u32]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for x in xs {
        for b in x.to_le_bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// Final path class of one call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// GPU entry; finished on the host without a dispatch.
    HostEarly(HostReason),
    /// Dispatched, but no readback.
    DispatchedNotRead,
    /// Dispatched, read back, and the value read back was used.
    DeviceReadBackUsed,
    /// A declared CPU realisation produced the result.
    DeclaredCpu(CpuWhy),
    /// No entry or no exit.
    Incomplete,
}

/// The class this record states (it trusts the events; consistency is the checker's job).
pub fn class(events: &[Event]) -> Class {
    let has = |p: &dyn Fn(&Event) -> bool| events.iter().any(p);
    let framed = matches!(events.first(), Some(Event::GpuEntry | Event::CpuEntry(_)))
        && matches!(events.last(), Some(Event::Exit(_)));
    if !framed {
        return Class::Incomplete;
    }
    if let Some(Event::CpuEntry(why)) = events.iter().find(|e| matches!(e, Event::CpuEntry(_))) {
        return Class::DeclaredCpu(*why);
    }
    if let Some(Event::HostReturn(r)) = events.iter().find(|e| matches!(e, Event::HostReturn(_))) {
        return Class::HostEarly(*r);
    }
    let dispatched = has(&|e| matches!(e, Event::Dispatched { .. }));
    let read = has(&|e| matches!(e, Event::ReadBack { .. }));
    let used = has(&|e| matches!(e, Event::ResultUsed { .. }));
    match (dispatched, read, used) {
        (true, true, true) => Class::DeviceReadBackUsed,
        (true, false, _) => Class::DispatchedNotRead,
        _ => Class::Incomplete,
    }
}

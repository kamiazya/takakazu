//! The neutral fixture crate of the layout-readback study. Written by hand.
//!
//! `prng`, `state` and `div` are generated; `div` is internal, and `api` is a hand-written
//! public API over the internal generated items.
pub mod prng;
pub mod state;
mod div;
pub mod api;

//! Thin OS-custody shell and standalone CLI for Curator Pulse RS (`SPEC-001`..`SPEC-004`).
//!
//! All pure zero-I/O visibility, supervision, routing, label-hygiene, and bounded
//! guide-rendering invariants delegate directly to the Lean-verified `pulse-core` crate.
#![deny(unsafe_code)]

pub mod attach;
pub mod cli;
pub mod compiler;
pub mod custody;
pub mod error;
pub mod peercred;
pub mod readiness;
pub mod schema;

//! Verified Curator Pulse directory policy core (`FSPEC-001`..`FSPEC-003`):
//! pure, `no_std`, zero-dependency visibility, supervision, routing, and
//! bounded guide-rendering engine extracted to Lean 4 via Charon + Aeneas.
#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::if_same_then_else)]

pub mod landlord;
pub mod render;
pub mod routing;
pub mod supervision;
pub mod types;
pub mod visibility;

pub use landlord::*;
pub use render::*;
pub use routing::*;
pub use supervision::*;
pub use types::*;
pub use visibility::*;

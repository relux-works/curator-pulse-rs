# FSPEC-001: Pure Core Visibility, Default-Deny, Soundness, Completeness & Hidden-Graph Noninterference

<!-- spec-sync: key=FSPEC-001 type=fspec state=accepted rev_no=1 rev_id=rev_bnl3dn3jq54crqcdggzvlif5jm -->

> **Key:** `FSPEC-001` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r1` (`rev_bnl3dn3jq54crqcdggzvlif5jm`)
> **Grounded On:** [AXIOM-001](./AXIOM-001.md)
> **Supports:** [FSPEC-003](./FSPEC-003.md), [PROOF-001](./PROOF-001.md), [SPEC-001](./SPEC-001.md), [SPEC-002](./SPEC-002.md)

## 1. Abstract, Scope & Non-Goals

This formal specification (`FSPEC-001`) defines the pure, zero-I/O visibility policy model and deterministic per-seat projection functions in `crates/pulse-core` (`#![no_std]`, `#![forbid(unsafe_code)]`, panic-free Rust Edition 2024). Every normative rule in this document MUST be 100% machine-proven in Lean 4 (`PROOF-001`) over the Charon + Aeneas extraction (`lean/PulseCore/PulseCore.lean`) using `SpecModel.lean` + `Refinement.lean` + `Proofs.lean` + `CheckAxioms.lean` with `0` `sorry`, `0` `conformance_only`, `0` `gap`, total refinement into Aeneas `ok` (including `Err` outcomes), and standard axioms `{propext, Classical.choice, Quot.sound}` only.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Total shift-safe indexed compact seat representation (`MAX_SEATS = 64`, indices `0..seat_count`, `u64` bitmasks).
- Pure visibility queries (`effective_observe_mask`, `can_observe`, `project_view`) enforcing default deny, active-seat bounds, revocation filtering, guest isolation, separate `peer_mask` (excluding self and separately-rendered escalation endpoint), soundness, completeness, canonical bounded peer selection (`<= 6`), and strong **index-independent** hidden-graph noninterference (`LowEq` across arbitrary hidden-seat insertions, deletions, mutations, and order-preserving index re-embeddings).

### Non-Goals & Out-of-Scope Boundaries
- TOML/JSON parsing, filesystem I/O, kernel credential extraction, and CLI argument handling are strictly out of scope and governed by `SPEC-001`–`SPEC-004`.

## 2. Terminology & Numbered Rule Inventory

Every rule below MUST be 100% machine-proven in `PROOF-001` with `0` `conformance_only` and `0` `gap`:

| Rule ID | Symbol | State | Normative Requirement |
| --- | --- | --- | --- |
| `CP-VIS-001` | `pulse_core::visibility::effective_observe_mask` | `decided` | **Default Deny (`default_deny`):** `effective_observe_mask(g, c)` MUST enforce unified caller refusal precedence `SeatCountOutOfBounds` (`g.seat_count == 0 || g.seat_count > 64`) > `CallerUnknown` (`c >= g.seat_count`) > `Revoked` (`has_bit(g.revoked_mask, c)`). For an active non-guest caller `c`, bit `t != c` MUST be set in the returned mask iff `t < g.seat_count`, `!has_bit(g.revoked_mask, t)`, AND `has_bit(g.observe_grants[c], t)` (so `g.observe_grants[c] == 0` yields strictly `{c}` with zero implicit sibling, shared-supervisor, or contour grants). For an active guest caller `c`, bit `t != c` MUST be set iff `t == g.gateway_target[c]`, `t < g.seat_count`, `has_bit(g.is_gateway, t)`, `!has_bit(g.revoked_mask, t)`, AND `has_bit(g.observe_grants[c], t)`. |
| `CP-VIS-002` | `pulse_core::visibility::can_observe` | `decided` | **Visibility Soundness (`projection_sound`):** `can_observe(g, c, t)` MUST enforce the identical caller precedence (`SeatCountOutOfBounds > CallerUnknown > Revoked`), then return `Ok(true)` iff `t < 64` and `has_bit(m, t)` where `effective_observe_mask(g, c) == Ok(m)` (returning `Ok(false)` for any `t >= g.seat_count`, hidden, or revoked target). Every bit set in `project_view(g, c).visible_mask`, `project_view(g, c).peer_mask`, `project_view(g, c).messageable_mask`, every entry in `guide_peers[0..guide_peer_count]`, and any non-`NO_SEAT` `supervisor` or `gateway` MUST be active and satisfy `can_observe(g, c, x) == Ok(true)`. |
| `CP-VIS-003` | `pulse_core::visibility::project_view` | `decided` | **Visibility & Peer Completeness (`projection_complete`):** For every active caller `c`, `project_view(g, c)` MUST succeed with `view.visible_mask == effective_observe_mask(g, c)` and `view.messageable_mask == effective_message_mask(g, c)`. For non-guest `c`, `view.supervisor` MUST equal `p = g.supervisors[c]` iff `p < g.seat_count && p != c && has_bit(view.visible_mask, p)` (else `NO_SEAT`), `view.gateway == NO_SEAT`, and `view.peer_mask == view.visible_mask & !bit_of(c) & !bit_of(view.supervisor)` (excluding self and the separately-rendered supervisor). For guest `c`, `view.supervisor == NO_SEAT`, `view.gateway == g.gateway_target[c]` iff active authorized gateway (else `NO_SEAT`), and `view.peer_mask == 0`. `view.visible_peer_count` MUST equal exact popcount of `view.peer_mask`, `view.peers_truncated == (view.visible_peer_count > 6)`, `view.guide_peer_count == min(view.visible_peer_count, 6)`, and `view.guide_peers[0..view.guide_peer_count]` MUST be strictly ascending and equal to the exact first `guide_peer_count` set bits of `view.peer_mask` (unused slots = `NO_SEAT`). |
| `CP-VIS-004` | `pulse_core::visibility::project_view` | `decided` | **Strong Index-Independent Hidden-Graph Noninterference (`hidden_graph_noninterference`):** Define `LowEq(g1, g2, c1, c2, phi)` independently over raw graph/policy fields: `c1, c2` are both active with identical `caller_is_guest`, and `phi` is an order-preserving bijection (`a < b -> phi(a) < phi(b)`) between the active authorized sets of `c1` in `g1` and `c2` in `g2` satisfying `phi(c1) = c2`, preserving direct supervisor / guest gateway identity, raw `observe_grants` restricted to active authorized seats, and raw `message_grants` restricted to active authorized seats — while `g1` and `g2` MAY differ arbitrarily in `seat_count`, index assignment of hidden seats (including inserting hidden seats before, between, or after authorized seats), hidden seats' supervisors, grants, guest/gateway flags, and revocations. Under `LowEq(g1, g2, c1, c2, phi)`, `project_view(g1, c1)` and `project_view(g2, c2)` MUST agree identically on `caller_is_guest`, `visible_peer_count`, `peers_truncated`, `guide_peer_count`, exact `phi`-images of `supervisor`, `gateway`, `visible_mask`, `peer_mask`, `messageable_mask`, and every `guide_peers[k]`, AND `check_route` MUST produce identical `RouteMode` or `CoreError` across all `phi`-related and hidden targets! (Same-index exact equality `project_view(g1, c) = project_view(g2, c)` follows as the `phi = id` corollary.) |

## 3. State Machine, Verdict Semantics & Data Model

### Total Bitwise & Index Helpers (`pub(crate)`)
```rust
pub const MAX_SEATS: usize = 64;
pub const MAX_GUIDE_PEERS: usize = 6;
pub const MAX_GUIDE_BYTES: usize = 1024;
pub const MAX_LABEL_BYTES: usize = 64;
pub const NO_SEAT: u8 = 0xFF;

pub(crate) fn bit_of(idx: u8) -> u64 {
    if idx >= 64 { 0 } else { 1u64 << idx }
}
pub(crate) fn has_bit(mask: u64, idx: u8) -> bool {
    idx < 64 && ((mask >> idx) & 1) != 0
}
pub(crate) fn valid_seat_mask(seat_count: u8) -> u64 {
    if seat_count == 0 { 0 }
    else if seat_count >= 64 { u64::MAX }
    else { (1u64 << seat_count) - 1 }
}
```
Notice `bit_of(NO_SEAT) == 0` and `valid_seat_mask(65) == u64::MAX` — ZERO shift overflow paths exist anywhere in `pulse-core`!

### Core Types (`crates/pulse-core/src/types.rs`)
```rust
#[derive(Clone, Copy)]
pub struct PolicyGraph {
    pub seat_count: u8,            // valid: 1..=64
    pub supervisors: [u8; 64],     // NO_SEAT for root, else parent index < seat_count
    pub is_guest: u64,             // bitmask of guest seats
    pub is_gateway: u64,           // bitmask of gateway seats
    pub observe_grants: [u64; 64], // explicit directed observe mask per caller
    pub message_grants: [u64; 64], // explicit directed message mask per caller
    pub gateway_target: [u8; 64],  // guest -> authorized gateway index, else NO_SEAT
    pub revoked_mask: u64,         // bitmask of revoked seats
}

#[derive(Clone, Copy)]
pub struct ProjectedView {
    pub caller: u8,
    pub caller_is_guest: bool,
    pub supervisor: u8,            // visible direct supervisor (non-guest only), else NO_SEAT
    pub gateway: u8,               // active authorized gateway (guest only), else NO_SEAT
    pub visible_mask: u64,         // self | authorized active seats
    pub peer_mask: u64,            // visible_mask excluding self & escalation endpoint (0 for guests)
    pub messageable_mask: u64,     // exact effective_message_mask(g, caller)
    pub visible_peer_count: u8,    // exact popcount of peer_mask
    pub peers_truncated: bool,     // visible_peer_count > 6
    pub guide_peers: [u8; 6],      // first <= 6 bits of peer_mask ascending; unused = NO_SEAT
    pub guide_peer_count: u8,      // min(visible_peer_count, 6)
}
```

## 4. Closed Error Surface & Deterministic Refusal Precedence

Unified caller check precedence across ALL query functions (`effective_observe_mask`, `can_observe`, `effective_message_mask`, `project_view`, `check_route`, `escalation_chain`):
1. `CoreError::SeatCountOutOfBounds` if `g.seat_count == 0 || g.seat_count > 64`.
2. `CoreError::CallerUnknown` if `c >= g.seat_count`.
3. `CoreError::Revoked` if `has_bit(g.revoked_mask, c)`.

## 5. Honest Threat Model & Security Invariants

- **Index-Shift Noninterference:** Because `LowEq` is parameterized by an order-preserving embedding `phi` rather than assuming equal raw bitmasks, inserting hidden seat `seat-b` between `seat-a` and `seat-z` (shifting `seat-z` from index `1` to `2` and changing raw masks from `(3, 2)` to `(5, 4)`) is explicitly covered by the Lean theorem `hidden_graph_noninterference`!
- **Separate `peer_mask` Budget Integrity:** Excluding `self` and the separately-rendered `supervisor` (or `gateway`) from `peer_mask` guarantees that 6 ordinary peers + 1 supervisor render without spurious truncation and guests always have `visible_peer_count == 0`.
- **Honest Boundary:** Core proofs guarantee zero value-level information flow; timing confidentiality and OS filesystem isolation remain shell/deployment obligations (`SPEC-002`).

## 6. Conformance Matrix & Verification Gates

| Rule ID | Lean Theorem (`PulseCore.Proofs`) | Extraction Binding |
| --- | --- | --- |
| `CP-VIS-001` | `PulseCore.Proofs.default_deny` | `direct_call` (`pulse_core::visibility::effective_observe_mask`) |
| `CP-VIS-002` | `PulseCore.Proofs.projection_sound` | `direct_call` (`pulse_core::visibility::can_observe`) |
| `CP-VIS-003` | `PulseCore.Proofs.projection_complete` | `direct_call` (`pulse_core::visibility::project_view`) |
| `CP-VIS-004` | `PulseCore.Proofs.hidden_graph_noninterference` | `direct_call` (`pulse_core::visibility::project_view`) |

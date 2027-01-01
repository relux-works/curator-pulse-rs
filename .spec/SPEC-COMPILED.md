# Curator Pulse RS — Unified Compiled Specification

- **Board Sequence (`board_seq`):** `173`
- **Published Nodes:** `13` (`21` support edges)

## Table of Contents

- **1. Root Axioms (Foundational Invariants)**
  - [`AXIOM-001` — AXIOM-001: Curator Pulse RS — Verified Directory Visibility, Noninterference & Authority Boundaries](./specs/AXIOM-001.md) (`accepted`)
- **3. Formal Core Specifications (FSPECs)**
  - [`FSPEC-001` — FSPEC-001: Pure Core Visibility, Default-Deny, Soundness, Completeness & Hidden-Graph Noninterference](./specs/FSPEC-001.md) (`accepted`)
  - [`FSPEC-002` — FSPEC-002: Pure Core Supervision Acyclicity, Escalation Termination & Hierarchical Landlord Accountability](./specs/FSPEC-002.md) (`accepted`)
  - [`FSPEC-003` — FSPEC-003: Pure Core Directed Routing, Guest Isolation, Local Refinement & Safe Landlord Guide Rendering](./specs/FSPEC-003.md) (`accepted`)
- **4. Formal Proofs & Theorem Suites (PROOFs)**
  - [`PROOF-001` — PROOF-001: Lean 4 Code-in-Lean Proofs for Pulse Core (FSPEC-001..003, 18 Theorems)](./specs/PROOF-001.md) (`accepted`)
- **5. Normative Specifications (RFC 2119 / RFC 8174)**
  - [`SPEC-001` — SPEC-001: Topology Input, Owner-Held TOML Policy, Landlords, Preferred Channels, Publication & Revocation](./specs/SPEC-001.md) (`accepted`)
  - [`SPEC-002` — SPEC-002: Kernel Principal Binding, Descriptor-Anchored Custody & Fail-Closed Authority Separation](./specs/SPEC-002.md) (`accepted`)
  - [`SPEC-003` — SPEC-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025, Guide & CLI](./specs/SPEC-003.md) (`accepted`)
  - [`SPEC-004` — SPEC-004: Independent Host Delivery Auth, Ack-Only Contract, 25ms Advisory Readiness & Perf Budgets](./specs/SPEC-004.md) (`accepted`)
- **9. Executable Conformance Suites**
  - [`CONF-001` — CONF-001: 64x64 Matrix, Landlords, Preferred Channels, Noninterference & Revocation Conformance Suite](./specs/CONF-001.md) (`accepted`)
  - [`CONF-002` — CONF-002: Principal Binding, Spoofing Refusal, Descriptor Custody & Revocation Conformance Suite](./specs/CONF-002.md) (`accepted`)
  - [`CONF-003` — CONF-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025 & CLI Conformance Suite](./specs/CONF-003.md) (`accepted`)
  - [`CONF-004` — CONF-004: Delivery Auth Seam, Ack-Only Contract, 25ms Monotonic Readiness & Perf Budget Suite](./specs/CONF-004.md) (`accepted`)

---

## 1. Root Axioms (Foundational Invariants)

### AXIOM-001: Curator Pulse RS — Verified Directory Visibility, Noninterference & Authority Boundaries

- **Key:** `AXIOM-001` · **Type:** `axiom` · **State:** `accepted` · **Support:** `supported` · **Depth:** `0` · **Revision:** `r1` (`rev_xzg2ymmwe56aovgcvw6yih6jri`)
- **Supports:** `FSPEC-001`, `FSPEC-002`

## 1. Abstract, Scope & Non-Goals

Curator Pulse RS (`curator-pulse`) defines the formally verified, read-only directory policy engine and bounded projection boundary for multi-agent fleets. It answers exactly one organizational question for an authenticated principal: **who else am I permitted to discover and contact, through which authorized route, and with what bounded metadata?**

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document and all derived specifications are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174) when, and only when, they appear in all capitals.

### Activation & Deployment Gate
Building `curator-pulse-rs` is authorized as a clean-room verified foundation superseding the deprecated Go implementation. Verified policy compilation and actual cross-contour confidentiality enforcement remain **independent release gates**: restricted cross-contour confidentiality MUST be withheld unless actual OS-isolated principal boundaries (`SPEC-002`) are deployed and verified.

### Scope
- **Pure Verified Core (`crates/pulse-core`):** Zero-I/O, `#![no_std]`, `#![forbid(unsafe_code)]`, panic-free Rust Edition 2024 policy engine over bounded indexed sets (`MAX_SEATS = 64`), extracted via Charon + Aeneas to Lean 4 (`lean/PulseCore/`) and machine-verified with zero `sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Directory Visibility, Supervision & Routing (`FSPEC-001`, `FSPEC-002`, `FSPEC-003`):** Default-deny directed visibility, strong index-independent hidden-graph noninterference (`LowEq` across arbitrary hidden-seat insertions, deletions, mutations, and re-embeddings), supervision acyclicity (biconditional `iff` well-formedness), bounded escalation termination, directed messaging/gateway isolation, local-view route refinement, strict safe identifier validation, and bounded fixed-template guide rendering (`<= 1024` bytes, `<= 6` peers).
- **Thin OS Shell & CLI (`crates/pulse-cli`, `SPEC-001`–`SPEC-004`):** Minimal owner-side topology export (`topology-export/v1`), private owner-held TOML policy (`pulse-policy/v1`), immutable generation-directory publication with atomic pointer switch and authoritative immediate revocation ledger, descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) custody, kernel peer authentication (`LOCAL_PEERCRED`/`SO_PEERCRED`), `directory-view/v1`, optional `SPEC-025` `slot=directory` attachment (`env: {}`), standalone CLI (`whoami`, `peers`, `route`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`), independent Host delivery-authorization seam, and bounded optional `25 ms` advisory readiness.

### Permanently Out-of-Scope & Retired Surfaces
- **Retired Legacy Surfaces:** Legacy `product-card/v3|v4|v5` and `company-card/v1` YAML formats, card converters, atomic card publishers, rollback checkers, public-key curve decoders (`secp256k1`/`curve25519`), DNS naming registries, room registries, `--local-unsigned --card ABS --revision sha256:` ceremony, and resident directory/presence daemons are **permanently retired** and MUST NOT be implemented.
- **External Supervised Session Host (Out of Scope)** (e.g., an external session host): Owns process lifecycles, session IPC, notice delivery, `--ask` acknowledgement-only routing enforcement, authenticated peer connections, and guide composition. Pulse NEVER launches, mutates, or controls sessions.
- **External Environment Manager & Topology Authority (Out of Scope)** (e.g., an external environment manager): Remains authoritative for seat membership and direct supervisor configuration; supplies minimal `topology-export/v1` input to trusted owner-side compilation.
- **OS Sandboxing & Kernel Identity Isolation (Out of Scope):** OS UID separation, socket permissions, and sandbox enforcement are host/deployment obligations; where multiple cooperative seats share one OS UID, Pulse MUST disclose `adversarial_isolation: false` honestly and MUST NOT certify strong cross-contour isolation.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-AXIOM-001` | `decided` | Directory visibility and messaging MUST be **default deny**: sibling relationships, shared supervisors, and shared contour membership MUST NEVER grant implicit observe or message rights. |
| `CP-AXIOM-002` | `decided` | Directory projections MUST satisfy **strong hidden-graph noninterference**: any two admitted graphs differing solely in facts hidden from caller `c` (including hidden seat count, index re-embedding, hidden policy generation bumps, and guest gateway rebinding under an unchanged public alias) MUST produce bit-for-bit identical decoded `directory-view/v1` projections, peer counts, orderings, truncation flags, guide blocks, and route outcomes for `c`. |
| `CP-AXIOM-003` | `decided` | Ambient caller claims (environment variables, working directory, CLI flags, profile names, attachment request fields) MUST carry **zero authorization weight**; authorization MUST derive strictly from kernel-authenticated identity (`LOCAL_PEERCRED`/`SO_PEERCRED` or verified invoking UID) bound to owner-controlled configuration and protected precomputed projections. |
| `CP-AXIOM-004` | `decided` | Pure zero-I/O visibility, supervision, routing, identifier hygiene, and bounded guide-rendering invariants MUST reside exclusively in `crates/pulse-core` (`FSPEC-001`–`FSPEC-003`) and be 100% machine-proven in Lean 4 (`0` `conformance_only`, `0` `gap`); OS/filesystem/IPC/CLI contracts MUST reside in `SPEC-001`–`SPEC-004` grounded on `FSPEC-001`–`FSPEC-003`. |
| `CP-AXIOM-005` | `decided` | Pulse MUST operate without a resident daemon or network service; guide reads MUST perform `0` subprocesses and `0` network calls, and optional advisory readiness MUST enforce one monotonic `25 ms` wall-clock deadline failing closed to `unknown` without ever broadening visibility. |

## 3. State Machine, Verdict Semantics & Data Model

Pulse separates three distinct outcome classes so CLI failures never conflate with typed protocol replies:
- **CLI / Custody / Usage Failure:** Invalid flags exit `2` (`ERR usage` on stderr, empty stdout); custody, policy compilation, or unauthorized agent CLI requests exit `1` (`ERR <code>` on stderr, empty stdout).
- **Typed Protocol Replies (`delivery-auth/v1`, `attachment-provider/v1`):** Closed tagged JSON written to stdout (exit `0` for valid protocol replies including `permitted: false` or `status: "unavailable"`); framing/malformed-input transport failures exit non-zero without emitting malformed JSON.
- **Advisory Unknown (`readiness`):** Missing, stalled (`> 25 ms`), or unreadable optional readiness socket degrades strictly to `readiness = "unknown"`.

## 4. Closed Wire / CLI / Config Contract & Refusal Boundary

- Normative wire schemas: `topology-export/v1` (`SPEC-001`), `pulse-policy/v1` (`SPEC-001`), `directory-view/v1` & `directory-revoked/v1` (`SPEC-003`), `attachment-provider/v1` (`slot=directory`, `provider=curator-pulse`, `env: {}`, `SPEC-003`), `delivery-auth/v1` & `delivery-ack/v1` & `readiness-probe/v1` (`SPEC-004`).
- Bounded core limits: `MAX_SEATS = 64`, `MAX_GUIDE_PEERS = 6`, `MAX_GUIDE_BYTES = 1024`, `MAX_LABEL_BYTES = 64`, `MAX_POLICY_FILE_BYTES = 262144` (256 KiB), `MAX_ATTACH_STDOUT_BYTES = 65536` (64 KiB).

## 5. Honest Threat Model & TCB

- **Trusted Computing Base (Formal Core):** `rustc`, `Charon`, `Aeneas`, and the Lean 4.36.0 kernel (standard axioms `{propext, Classical.choice, Quot.sound}` only).
- **Honest Proof Boundary:** Lean 4 proofs establish exact mathematical correspondence between `crates/pulse-core` and `FSPEC-001`–`FSPEC-003`. Lean CANNOT certify kernel credential authenticity, filesystem permissions, deployed sandbox isolation, side-channel timing confidentiality, or LLM prompt compliance; those are enforced and tested via `SPEC-001`–`SPEC-004`, `CONF-001`–`CONF-004`, active AppSec pentesting, and cross-UID deployment acceptance.

## 6. Conformance Matrix & Verification Gates

| Pillar | Governing Specs | Verification Artifact |
| --- | --- | --- |
| Pure Core Visibility, Supervision, Routing & Safe Rendering | `FSPEC-001`, `FSPEC-002`, `FSPEC-003` | `PROOF-001` (`lean/PulseCore/`, `rust-test proof-tree --strict-fspec --strict-shell-seam`) |
| Topology, Policy, Generation Publication & Immediate Revocation | `SPEC-001` | `CONF-001` (64x64 matrix + re-indexed differential noninterference) |
| Principal Binding & Descriptor-Anchored Custody | `SPEC-002` | `CONF-002` (peercred + spoofing + `dirfd`/`O_NOFOLLOW` + revocation) |
| `directory-view/v1`, `SPEC-025` (`env:{}`) & Standalone CLI | `SPEC-003` | `CONF-003` (wire parity + prompt-injection + bounded render) |
| Host Delivery Auth Seam, Ack-Only, 25ms Readiness & Perf Budgets | `SPEC-004` | `CONF-004` (ack-only + 25ms monotonic deadline + release benchmarks) |

---

## 3. Formal Core Specifications (FSPECs)

### FSPEC-001: Pure Core Visibility, Default-Deny, Soundness, Completeness & Hidden-Graph Noninterference

- **Key:** `FSPEC-001` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `1` · **Revision:** `r1` (`rev_bnl3dn3jq54crqcdggzvlif5jm`)
- **Grounded On:** `AXIOM-001`
- **Supports:** `FSPEC-003`, `PROOF-001`, `SPEC-001`, `SPEC-002`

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

---

### FSPEC-002: Pure Core Supervision Acyclicity, Escalation Termination & Hierarchical Landlord Accountability

- **Key:** `FSPEC-002` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `1` · **Revision:** `r3` (`rev_pp7t7phyhqnqei3axza2s2as7i`)
- **Grounded On:** `AXIOM-001`
- **Supports:** `FSPEC-003`, `PROOF-001`, `SPEC-001`

## 1. Abstract, Scope & Non-Goals

This formal specification (`FSPEC-002`) defines the pure, zero-I/O supervision-graph validation (biconditional `iff` well-formedness) and bounded escalation-chain termination contract in `crates/pulse-core` (`#![no_std]`, `#![forbid(unsafe_code)]`, panic-free Rust Edition 2024). Every normative rule MUST be 100% machine-proven in Lean 4 (`PROOF-001`) with `0` `sorry`, `0` `conformance_only`, `0` `gap`, positive acceptance witnesses (single root, multi-root forest, maximal 64-seat chain), and standard axioms `{propext, Classical.choice, Quot.sound}` only.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Pure supervision validation (`validate_supervision`) rejecting invalid seat counts, out-of-range supervisors, self-supervision, and cycles of any length `1..=64`, proven **iff** independent mathematical well-formedness and acyclicity (using a separate single-start `walk_to_root` helper with decreasing fuel — zero nested-loop early returns for Aeneas!).
- Pure full policy validation (`validate_policy`) rejecting unused high bits, `message` without `observe`, guests serving as supervisors, guest-and-gateway overlap, missing/extra/revoked guest gateway grants, and unauthorized/revoked supervisors on active non-guest non-root seats.
- Pure bounded escalation chain (`escalation_chain`) matching consecutive authorized escalation steps and terminating at a root (non-guest) or active gateway (guest) in `<= seat_count` seats (`<= seat_count - 1` seat-to-seat edges).

### Non-Goals & Out-of-Scope Boundaries
- Topology file I/O, external environment manager invocation, and Host WakeHook management are strictly out of scope (`SPEC-001`, `SPEC-004`).

## 2. Terminology & Numbered Rule Inventory

Every rule below MUST be 100% machine-proven in `PROOF-001` with `0` `conformance_only` and `0` `gap`:

| Rule ID | Symbol | State | Normative Requirement |
| --- | --- | --- | --- |
| `CP-SUP-001` | `pulse_core::supervision::validate_supervision` | `decided` | **No Self-Supervision & Exact Well-Formedness (`no_self_supervision`):** `validate_supervision(seat_count, supervisors)` MUST refuse `SeatCountOutOfBounds` if `seat_count == 0 || seat_count > 64`, `InvalidSupervisor` if any `i < seat_count` has `supervisors[i] != NO_SEAT && supervisors[i] >= seat_count`, and `SelfSupervision` if any `i < seat_count` has `supervisors[i] == i`. Whenever `validate_supervision` returns `Ok(())`, every `i < seat_count` satisfies `supervisors[i] != i`, and concrete valid witnesses (1-seat root, 2-root forest, 64-seat chain) MUST evaluate to `Ok(())`. |
| `CP-SUP-002` | `pulse_core::supervision::validate_supervision` | `decided` | **Biconditional Graph Acyclicity (`accepted_graph_acyclic`):** For every seat `i < seat_count`, at most `seat_count` parent lookups (at most `seat_count - 1` seat-to-seat edges) MUST reach `NO_SEAT`; otherwise `validate_supervision` MUST refuse `SupervisionCycle`. `validate_supervision(seat_count, supervisors) == Ok(())` MUST hold **iff** `1 <= seat_count <= 64`, every parent is `NO_SEAT` or `< seat_count`, AND no seat `i < seat_count` reaches itself in any `k >= 1` parent hops. |
| `CP-SUP-003` | `pulse_core::supervision::validate_policy` | `decided` | **Non-Root Authorized Escalation (`nonroot_has_authorized_escalation`):** `validate_policy(g)` MUST run `validate_supervision`, reject unused high bits (`>= seat_count`) in any mask (`PolicyCorrupt`), reject any `message_grants[i] & !observe_grants[i] != 0` (`MessageWithoutObserve`), reject `(is_guest & is_gateway) != 0` (`GuestDirectGrantForbidden`), reject ANY seat whose `supervisors[i]` is a guest seat (`GuestDirectGrantForbidden`), require every non-guest `i` to have `gateway_target[i] == NO_SEAT` (`GuestDirectGrantForbidden`), require every active guest `i` to have an active gateway `gw = gateway_target[i]` (`gw < seat_count`, `has_bit(is_gateway, gw)`, `!has_bit(revoked_mask, gw)`, `gw != i`) with **EXACTLY** `observe_grants[i] == bit_of(gw)` and `message_grants[i] == bit_of(gw)` (`GuestDirectGrantForbidden`, and revoked guests have `observe_grants[i] == 0 && message_grants[i] == 0` or only gateway), and require every active non-root non-guest `i` (`p = supervisors[i] != NO_SEAT`) to have `p` active (`!has_bit(revoked_mask, p)`) and explicitly present in BOTH `observe_grants[i]` and `message_grants[i]` (`SupervisorNotAuthorized`). Consequently, whenever `validate_policy(g) == Ok(())`, every active non-root seat has an active, distinct, observe-and-message-authorized escalation target via `check_route`. |
| `CP-SUP-004` | `pulse_core::supervision::escalation_chain` | `decided` | **Escalation Termination (`escalation_terminates`):** For every graph `g` with `validate_policy(g) == Ok(())` and every active seat `c < g.seat_count`, `escalation_chain(g, c)` MUST return `Ok(path)` where: (a) if `c` is non-guest, `1 <= path.len <= g.seat_count` (at most `seat_count - 1` edges), `path.hops[0] == c`, every consecutive edge `path.hops[k+1] == g.supervisors[path.hops[k]]` is an active non-guest authorized route (`check_route(g, hops[k], hops[k+1]) == Ok(AskSupervisor)`), all hops are pairwise distinct, `g.supervisors[path.hops[path.len - 1]] == NO_SEAT`, and `path.terminates_at_root == true`; (b) if `c` is guest, `path.len == 2`, `path.hops[0] == c`, `path.hops[1] == g.gateway_target[c]`, `check_route(g, c, hops[1]) == Ok(GatewayOnly)`, and `path.terminates_at_gateway == true`. |
| `CP-SUP-005` | `pulse_core::landlord::validate_landlords` | `decided` | **Biconditional Total Landlord Accountability (`landlord_total_accountability`):** `validate_landlords(g, landlord_count, direct_landlords)` MUST invoke `validate_policy(g)`, reject `landlord_count > 64` or any trailing slot `i >= g.seat_count` with `direct_landlords[i] != NO_LANDLORD` (`PolicyCorrupt`), reject any seat `i < g.seat_count` (active or revoked) with `direct_landlords[i] != NO_LANDLORD && direct_landlords[i] >= landlord_count` (`LandlordUnknown`), and require every active seat `s < g.seat_count` to resolve via `resolve_effective_landlord` to `< landlord_count` (with active guests requiring explicit `direct_landlords[s] != NO_LANDLORD`, refusing `LandlordMissing` otherwise). `validate_landlords(g, lc, dl) == Ok(())` MUST hold **iff** `ValidPolicy(g)`, `lc <= 64`, all assigned indices `< lc`, trailing slots equal `NO_LANDLORD`, and every active seat resolves to `< lc` (with active guests direct-only), accompanied by positive acceptance witnesses. |
| `CP-SUP-006` | `pulse_core::landlord::resolve_effective_landlord` | `decided` | **Hierarchical Inheritance, Guest Isolation & Relevant-Set Equivariance (`landlord_inheritance_and_noninterference`):** For every valid policy `g` (`ValidPolicy(g)`), `lc <= 64`, and active seat `s`, `resolve_effective_landlord(g, lc, dl, s)` MUST be total (always returning `ok (.Ok r)` or exact `ok (.Err e)`), MUST stop immediately at the first explicit `dl[cur] != NO_LANDLORD` returning `{ landlord: dl[cur], source_seat: cur, inherited: cur != s }` (or `LandlordUnknown` if `dl[cur] >= lc`), MUST refuse `LandlordMissing` for any guest with `dl[s] == NO_LANDLORD` (never walking to an internal supervisor) or any root with `dl[root] == NO_LANDLORD`, MUST satisfy exact one-step hierarchy recursion and sufficient-fuel equivalence, AND MUST satisfy exact result-mapping equivariance `resolve_effective_landlord g2 lc2 dl2 (phi s1) = mapResolutionResult phi sigma (resolve_effective_landlord g1 lc1 dl1 s1)` under any relevant-set correspondence `(phi, sigma)` preserving `is_guest`, `revoked_mask`, `supervisors`, `NO_LANDLORD`, and `< lc` validity along `ChainNodes(g1, s1)` (implying off-chain and guest noninterference under arbitrary hidden insertions, deletions, and re-indexing). |

## 3. State Machine, Verdict Semantics & Data Model

```rust
#[derive(Clone, Copy)]
pub struct EscalationPath {
    pub hops: [u8; 64],
    pub len: u8,
    pub terminates_at_root: bool,
    pub terminates_at_gateway: bool,
}
```

### Single-Start Fuel Walk (`pub(crate)` — Aeneas-Safe, Zero Nested Early Return)
- `walk_to_root(seat_count: u8, supervisors: &[u8; 64], start: u8) -> Result<u8, CoreError>` walks `cur = start`, looping at most `seat_count` lookups:
  - `let parent = supervisors[cur as usize];`
  - if `parent == NO_SEAT` -> terminates at root (returns hop count `1..=seat_count`),
  - if `parent >= seat_count` -> `Err(InvalidSupervisor)`,
  - if `parent == cur` -> `Err(SelfSupervision)`,
  - advance `cur = parent`, `steps += 1`; if `steps == seat_count` without reaching `NO_SEAT` -> `Err(SupervisionCycle)`.
- Notice: a 1-seat root does 1 lookup (`steps = 0`, sees `NO_SEAT`, succeeds); a 64-seat chain `63 -> 62 -> ... -> 0 -> NO_SEAT` does 63 seat-to-seat edges and 64 lookups (`steps = 0..63`, sees `NO_SEAT` at `steps = 63`, succeeds); any cycle of length `1..=64` fails to see `NO_SEAT` within `seat_count` lookups and refuses `SupervisionCycle`!

### Validation Precedence (`validate_policy`)
1. `SeatCountOutOfBounds`: `seat_count == 0 || seat_count > 64`.
2. `PolicyCorrupt`: any bit outside `valid_seat_mask(seat_count)` set in `is_guest`, `is_gateway`, `revoked_mask`, or any `observe_grants[i]`/`message_grants[i]` (`i < seat_count`).
3. `validate_supervision`: `InvalidSupervisor` / `SelfSupervision` / `SupervisionCycle`.
4. `MessageWithoutObserve`: any `i < seat_count` with `(message_grants[i] & !observe_grants[i]) != 0`.
5. `GuestDirectGrantForbidden`:
   - `(is_guest & is_gateway) != 0`, OR
   - any `i < seat_count` with `supervisors[i] != NO_SEAT && has_bit(is_guest, supervisors[i])` (guests CANNOT supervise anyone!), OR
   - any non-guest `i < seat_count` with `gateway_target[i] != NO_SEAT`, OR
   - any guest `i < seat_count` where:
     - if active (`!has_bit(revoked_mask, i)`): `gw = gateway_target[i]` fails `gw < seat_count && gw != i && has_bit(is_gateway, gw) && !has_bit(revoked_mask, gw)`, OR `observe_grants[i] != bit_of(gw)`, OR `message_grants[i] != bit_of(gw)`;
     - if revoked: any bit outside `{gateway_target[i]}` set in `observe_grants[i]` or `message_grants[i]`.
6. `SupervisorNotAuthorized`: any active non-guest `i < seat_count` with `p = supervisors[i] != NO_SEAT` where `has_bit(revoked_mask, p)` OR `!has_bit(observe_grants[i], p)` OR `!has_bit(message_grants[i], p)`.

## 4. Closed Error Surface & Determinism

All supervision functions are total, deterministic, zero-allocation, and bounded by `MAX_SEATS = 64` steps per seat. Note that `escalation_chain` is an internal-audit/compilation check invoked by `pulse-cli` ONLY under owner custody; an agent's `directory-view/v1` exposes ONLY the caller's authorized direct escalation endpoint (never disclosing upper hidden chain hops!).

## 5. Honest Threat Model & Security Invariants

- **No Vacuous Validator:** Proving `validate_supervision(n, sup) = Ok(()) ↔ WellFormedAcyclic(n, sup)` together with explicit `Ok(())` witnesses for `N=1`, multi-root forests, and `N=64` chains guarantees the validator neither misses cycles nor vacuously rejects valid topologies.
- **Zero Guest-Supervision Divergence:** Prohibiting guest seats from acting as supervisors guarantees that non-guest supervisor chains never collide with guest gateway-only escalation boundaries.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Lean Theorem (`PulseCore.Proofs`) | Extraction Binding |
| --- | --- | --- |
| `CP-SUP-001` | `PulseCore.Proofs.no_self_supervision` | `direct_call` (`pulse_core::supervision::validate_supervision`) |
| `CP-SUP-002` | `PulseCore.Proofs.accepted_graph_acyclic` | `direct_call` (`pulse_core::supervision::validate_supervision`) |
| `CP-SUP-003` | `PulseCore.Proofs.nonroot_has_authorized_escalation` | `direct_call` (`pulse_core::supervision::validate_policy`) |
| `CP-SUP-004` | `PulseCore.Proofs.escalation_terminates` | `direct_call` (`pulse_core::supervision::escalation_chain`) |

| `CP-SUP-005` | `PulseCore.Proofs.landlord_total_accountability` | `direct_call` (`pulse_core::landlord::validate_landlords`) |
| `CP-SUP-006` | `PulseCore.Proofs.landlord_inheritance_and_noninterference` | `direct_call` (`pulse_core::landlord::resolve_effective_landlord`) |

---

### FSPEC-003: Pure Core Directed Routing, Guest Isolation, Local Refinement & Safe Landlord Guide Rendering

- **Key:** `FSPEC-003` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `2` · **Revision:** `r2` (`rev_rz5s25au7ulmqhryfypvkj5qji`)
- **Grounded On:** `FSPEC-001`, `FSPEC-002`
- **Supports:** `PROOF-001`, `SPEC-001`, `SPEC-003`, `SPEC-004`

## 1. Abstract, Scope & Non-Goals

This formal specification (`FSPEC-003`) defines the pure, zero-I/O directed routing authorization, guest gateway isolation, caller-local view routing refinement, strict identifier grammar validation, and prompt-injection-safe fixed-template guide rendering in `crates/pulse-core` (`#![no_std]`, `#![forbid(unsafe_code)]`, panic-free Rust Edition 2024). Every normative rule MUST be 100% machine-proven in Lean 4 (`PROOF-001`) with `0` `sorry`, `0` `conformance_only`, `0` `gap`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Pure directed messaging mask (`effective_message_mask`) enforcing `message => observe`.
- Pure full-graph route adjudication (`check_route`) enforcing default-deny grants, hidden-target indistinguishability, and guest gateway-only restriction.
- Pure caller-local route adjudication (`check_local_route`) over a caller's precomputed `directory-view/v1` facts, proven equivalent to `check_route` for every stable target (including guest gateway alias matching).
- Strict identifier validation (`validate_label`) rejecting all control bytes, ANSI/OSC escapes, CR/LF, whitespace, path separators, `..`, and non-ASCII bytes.
- Bounded fixed-template guide rendering (`render_guide_block`) emitting strictly `<= 1024` bytes (maximal non-guest template arithmetically bounded at `590 <= 1024` bytes) and `<= 6` peers with proven exact template equality and authorized label provenance.

### Non-Goals & Out-of-Scope Boundaries
- Transport delivery, UDS framing, acknowledgement correlation IDs, and advisory readiness collection are strictly out of scope (`SPEC-003`, `SPEC-004`).

## 2. Terminology & Numbered Rule Inventory

Every rule below MUST be 100% machine-proven in `PROOF-001` with `0` `conformance_only` and `0` `gap`:

| Rule ID | Symbol | State | Normative Requirement |
| --- | --- | --- | --- |
| `CP-RTE-001` | `pulse_core::routing::effective_message_mask` | `decided` | **Message Implies Observe (`message_implies_observe`):** `effective_message_mask(g, c)` MUST enforce unified caller precedence (`SeatCountOutOfBounds > CallerUnknown > Revoked`), and whenever `effective_observe_mask(g, c) == Ok(obs)` and `effective_message_mask(g, c) == Ok(msg)`, `msg` MUST equal `obs & g.message_grants[c] & !bit_of(c)`, guaranteeing `(msg & !obs) == 0` and `!has_bit(msg, c)` unconditionally for every graph `g` and caller `c`. |
| `CP-RTE-002` | `pulse_core::routing::check_route` | `decided` | **Route Requires Grant (`route_requires_grant`):** `check_route(g, c, t)` MUST enforce unified caller precedence (`SeatCountOutOfBounds > CallerUnknown > Revoked`), refuse `AccessDenied` whenever `t >= g.seat_count`, `t == c`, or `!has_bit(obs, t)` (hidden, revoked, and nonexistent targets indistinguishable), refuse `RouteDenied` whenever `has_bit(obs, t)` but `!has_bit(msg, t)`, and return `Ok(RouteDecision { caller: c, target: t, mode })` iff `has_bit(obs, t) && has_bit(msg, t)` (with `mode = GatewayOnly` for guests, `AskSupervisor` when `!guest && t == g.supervisors[c]`, else `AskPeer`). |
| `CP-RTE-003` | `pulse_core::routing::check_route` | `decided` | **Guest Gateway Only (`guest_gateway_only`):** For every active guest caller `c`, `check_route(g, c, t)` MUST return `Ok(d)` ONLY when `t == g.gateway_target[c]`, `t < g.seat_count`, `has_bit(g.is_gateway, t)`, `!has_bit(g.revoked_mask, t)`, `has_bit(g.observe_grants[c], t)`, `has_bit(g.message_grants[c], t)`, and `d.mode == RouteMode::GatewayOnly`; ANY other target `t` MUST return `Err(CoreError::AccessDenied)`. |
| `CP-RTE-004` | `pulse_core::render::validate_label` | `decided` | **Projected Label Safety (`projected_label_safe`):** `validate_label(label)` MUST return `Ok(())` iff `1 <= label.len <= 64`, `label.bytes[0]` is ASCII lowercase/digit `[a-z0-9]`, every `label.bytes[i]` (`i < label.len`) is in `[a-z0-9._-]`, and no adjacent pair `(label.bytes[i], label.bytes[i+1])` equals `(b'.', b'.')`. Whenever `validate_label(label) == Ok(())`, NO byte in `0..label.len` is `< 0x20` (NUL, LF, CR, ESC, TAB), `0x20` (space), `/` (`0x2f`), `\` (`0x5c`), `0x7f` (DEL), or `>= 0x80`. |
| `CP-RTE-005` | `pulse_core::render::render_guide_block` | `decided` | **Bounded Safe Fixed-Template Guide Rendering (`projection_bounded`):** `render_guide_block(input)` MUST validate `input.caller`, `input.escalation_label` (when `has_escalation`), and every `input.peers[0..peer_count]` (when `!is_guest`) via `validate_label`, reject `peer_count > 6` or `is_guest && (peer_count != 0 || peers_truncated)` with `RenderBudgetExceeded`, and for EVERY valid input MUST succeed (`Ok(RenderedGuide)` — never overflowing because maximal non-guest template is `590 <= 1024` bytes) with `len <= 1024`, `peer_count <= 6`, byte-for-byte equality to the fixed canonical template over strictly the supplied authorized labels (omitting `Supervisor` and `Peers` for guests), and every emitted byte in `0..len` strictly printable ASCII `0x20..=0x7e` or template `\n` (`0x0a`). |
| `CP-RTE-006` | `pulse_core::routing::check_local_route` | `decided` | **Local-View Routing Refinement (`local_route_refines_full_route`):** `check_local_route(caller_is_guest, target_is_self, target_matches_gateway, target_is_supervisor, target_observed, target_messageable)` MUST match `check_route(g, c, t)`'s exact `Ok(RouteMode)` or `Err(AccessDenied | RouteDenied)` verdict for EVERY active `(g, c, t)` when instantiated from `project_view(g, c)` (including guest alias lookup against `gateway.alias` and non-guest lookup against `supervisor` / `peers`). |
| `CP-RTE-007` | `pulse_core::render::validate_contact_ascii` | `decided` | **Bounded Safe Contact ASCII Validation (`contact_ascii_safe`):** `validate_contact_ascii(contact)` MUST be total and return `Ok(())` **iff** `1 <= contact.len <= 128`, `contact.bytes[0] != 0x20`, `contact.bytes[contact.len - 1] != 0x20`, and every byte `b = contact.bytes[i]` (`i < contact.len`) satisfies frozen `IsSafeContactByte(b)` (`0x20 <= b <= 0x7e` and `b` not in `{'(', ')', '\'', '"', '`', ',', '\\'}`), rejecting all control/ANSI/ESC/CR/LF/TAB/NUL/DEL/non-ASCII/delimiter bytes with `ContactInvalid`. Length MUST be checked before copying, narrowing, or indexing. |
| `CP-RTE-008` | `pulse_core::render::render_guide_block_with_landlord` | `decided` | **Exact Bounded Guide Rendering with Landlord Line (`projection_with_landlord_bounded`):** `render_guide_block_with_landlord(view, caller_label, escalation_label, peer_labels, landlord_id, primary_contact)` MUST validate all inputs via `validate_render_inputs`, `validate_label(landlord_id)`, and `validate_contact_ascii(primary_contact)` returning exact error codes on invalid inputs, and for EVERY valid input MUST succeed (`Ok(RenderedGuide)`) with exact byte-for-byte equality to the canonical fixed template inserting `Landlord    <landlord_id> (<primary_contact>)\n` immediately after `Me          <caller>\n`, `len <= 798 <= 1024` (guest `len <= 384`), `peer_count == view.guide_peer_count <= 6` (guest `0`), and every emitted byte syntactically safe (`0x20..=0x7e` or `0x0a`). Syntactic template safety is formally proven; semantic LLM prompt compliance remains outside formal proof. |

## 3. State Machine, Verdict Semantics & Data Model

```rust
#[derive(Clone, Copy)]
pub enum RouteMode {
    AskSupervisor,
    AskPeer,
    GatewayOnly,
}

#[derive(Clone, Copy)]
pub struct RouteDecision {
    pub caller: u8,
    pub target: u8,
    pub mode: RouteMode,
}

#[derive(Clone, Copy)]
pub struct LabelBuf {
    pub bytes: [u8; 64],
    pub len: u8,
}

#[derive(Clone, Copy)]
pub struct GuideRenderInput {
    pub caller: LabelBuf,
    pub is_guest: bool,
    pub has_escalation: bool,
    pub escalation_label: LabelBuf,
    pub peer_count: u8,             // 0..=6 (MUST be 0 for guests)
    pub peers: [LabelBuf; 6],
    pub peers_truncated: bool,      // MUST be false for guests
}

#[derive(Clone, Copy)]
pub struct RenderedGuide {
    pub buf: [u8; 1024],
    pub len: u16,
    pub peer_count: u8,
}
```

### Fixed Canonical Guide Template (Exact Bytes)
- Header: `"## Fleet Surroundings\n"` (22 bytes)
- Line 2: `"Me          "` (12 bytes) + `<caller>` (1..=64 bytes) + `"\n"` (1 byte)
- Line 3 (when `has_escalation`):
  - non-guest: `"Supervisor  "` (12 bytes) + `<escalation_label>` (1..=64 bytes) + `"\n"` (1 byte)
  - guest: `"Gateway     "` (12 bytes) + `<escalation_label>` (1..=64 bytes) + `"\n"` (1 byte)
- Line 4 (non-guest only, when `peer_count > 0`):
  - `"Peers       "` (12 bytes) + `<p0>` + `", <p1>"` ... (up to 6 peers, at most `6*64 + 5*2 = 394` bytes) + optional `", +more"` (7 bytes when `peers_truncated`) + `"\n"` (1 byte)
- Maximal non-guest length: `22 + (12+64+1) + (12+64+1) + (12+394+7+1) = 590 bytes <= 1024`!
- Maximal guest length: `22 + (12+64+1) + (12+64+1) = 176 bytes <= 1024`!

## 4. Closed Error Surface & Exact Public Core API Inventory

Every public function in `crates/pulse-core` (15 total) maps directly to proven `FSPEC-001`–`FSPEC-003` theorems and is called directly in production by `crates/pulse-cli`:
1. `visibility::effective_observe_mask` (`CP-VIS-001`)
2. `visibility::can_observe` (`CP-VIS-002`)
3. `visibility::project_view` (`CP-VIS-003`, `CP-VIS-004`)
4. `supervision::validate_supervision` (`CP-SUP-001`, `CP-SUP-002`)
5. `supervision::validate_policy` (`CP-SUP-003`)
6. `supervision::escalation_chain` (`CP-SUP-004`)
7. `routing::effective_message_mask` (`CP-RTE-001`)
8. `routing::check_route` (`CP-RTE-002`, `CP-RTE-003`)
9. `routing::check_local_route` (`CP-RTE-006`)
10. `render::validate_label` (`CP-RTE-004`)
11. `render::render_guide_block` (`CP-RTE-005`)
12. `landlord::validate_landlords` (`CP-SUP-005`)
13. `landlord::resolve_effective_landlord` (`CP-SUP-006`)
14. `render::validate_contact_ascii` (`CP-RTE-007`)
15. `render::render_guide_block_with_landlord` (`CP-RTE-008`)

All internal helpers (`bit_of`, `has_bit`, `valid_seat_mask`, `walk_to_root`, `push_byte`, `push_slice`, `push_label`) are `pub(crate)`.

## 5. Honest Threat Model & Security Invariants

- **Structural Prompt-Injection Immunity:** Fixed template + `[a-z0-9][a-z0-9._-]{0,63}` (no `..`) guarantees zero newlines, ESC/ANSI/OSC, CR, NUL, quotes, spaces, or markdown header injection from any label. Semantic LLM behavior remains outside formal proof.
- **Hidden-Target Oracle Closure:** Both `check_route` and `check_local_route` return identical `AccessDenied` for nonexistent, revoked, and hidden targets.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Lean Theorem (`PulseCore.Proofs`) | Extraction Binding |
| --- | --- | --- |
| `CP-RTE-001` | `PulseCore.Proofs.message_implies_observe` | `direct_call` (`pulse_core::routing::effective_message_mask`) |
| `CP-RTE-002` | `PulseCore.Proofs.route_requires_grant` | `direct_call` (`pulse_core::routing::check_route`) |
| `CP-RTE-003` | `PulseCore.Proofs.guest_gateway_only` | `direct_call` (`pulse_core::routing::check_route`) |
| `CP-RTE-004` | `PulseCore.Proofs.projected_label_safe` | `direct_call` (`pulse_core::render::validate_label`) |
| `CP-RTE-005` | `PulseCore.Proofs.projection_bounded` | `direct_call` (`pulse_core::render::render_guide_block`) |
| `CP-RTE-006` | `PulseCore.Proofs.local_route_refines_full_route` | `direct_call` (`pulse_core::routing::check_local_route`) |

| `CP-RTE-007` | `PulseCore.Proofs.contact_ascii_safe` | `direct_call` (`pulse_core::render::validate_contact_ascii`) |
| `CP-RTE-008` | `PulseCore.Proofs.projection_with_landlord_bounded` | `direct_call` (`pulse_core::render::render_guide_block_with_landlord`) |

---

## 4. Formal Proofs & Theorem Suites (PROOFs)

### PROOF-001: Lean 4 Code-in-Lean Proofs for Pulse Core (FSPEC-001..003, 18 Theorems)

- **Key:** `PROOF-001` · **Type:** `proof` · **State:** `accepted` · **Support:** `supported` · **Depth:** `3` · **Revision:** `r2` (`rev_u3d7hgslh4pah5uzntb54ug5p4`)
- **Grounded On:** `FSPEC-001`, `FSPEC-002`, `FSPEC-003`

## 1. Scope & Non-Goals

This proof specification (`PROOF-001`) establishes machine-checked Lean 4 verification for `FSPEC-001`, `FSPEC-002`, and `FSPEC-003` over the `#![no_std]` `#![forbid(unsafe_code)]` Rust crate `crates/pulse-core` using Charon/Aeneas extraction (`lean/PulseCore/PulseCore.lean`), pure functional specification (`lean/PulseCore/SpecModel.lean`), code-in-Lean refinement (`lean/PulseCore/Refinement.lean`), exported core theorems (`lean/PulseCore/Proofs.lean`), and transitive kernel axiom verification (`lean/PulseCore/CheckAxioms.lean`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Extraction of 100% of `crates/pulse-core` pure decision functions (15 public core entrypoints, 0 warnings, 0 errors, 0 Aeneas drift).
- Full functional equivalence proofs (`Refinement.lean`) equating every extracted Aeneas function (`pulse_core::visibility::*`, `pulse_core::supervision::*`, `pulse_core::landlord::*`, `pulse_core::routing::*`, `pulse_core::render::*`) with its pure Lean specification in `SpecModel.lean`.
- Exported Lean 4 theorems (`Proofs.lean`) covering all 18 normative `FSPEC-001..003` rules (`CP-VIS-001..004`, `CP-SUP-001..006`, `CP-RTE-001..008`) whose elaborated types directly reference the extracted Aeneas functions (`binding_kind = "direct_call"`).
- Kernel axiom gate (`CheckAxioms.lean`) verifying that all 18 exported theorems depend strictly on Lean standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `axiom`, zero `admit`, and zero `native_decide`.
- Strict reverse-call shell-seam audit (`--strict-fspec --strict-shell-seam`) verifying that `crates/pulse-cli` calls proven `pulse_core` decision entrypoints with zero unaudited dependent crates, zero uncalled direct proofs, and zero unproven core callers.

### Non-Goals
- Operating-system FFI (`LOCAL_PEERCRED`/`SO_PEERCRED`), descriptor-anchored filesystem custody, TOML/JSON parsing, and 25 ms Unix socket readiness probing belong strictly to `SPEC-001..004` and executable conformance suites `CONF-001..004` in `crates/pulse-cli`.
- Per-commit attestation digests (`commit_sha`, `proof_tree_sha256`, `verifier_sha256`) are recorded strictly in non-cyclic `PATT-*` records and MUST NOT be cycled into `FSPEC-*`, `SPEC-*`, or `PROOF-001`.

## 2. Terminology & Rules

- **Aeneas Drift (`0` required):** Fresh Charon + Aeneas extraction of `crates/pulse-core` MUST match tracked `lean/PulseCore/PulseCore.lean` byte-for-byte.
- **Direct-Call Binding:** Every exported theorem in `lean/PulseCore/Proofs.lean` MUST name the extracted Aeneas symbol listed in `lean/proof-manifest.json` (`binding_kind = "direct_call"`).
- **Zero-Warning Lean Build:** `lake build --wfail` over `PulseCore` MUST succeed with zero errors and zero warnings across all six modules (`PulseCore.PulseCore`, `PulseCore.SpecModel`, `PulseCore.Refinement`, `PulseCore.LandlordProofs`, `PulseCore.Proofs`, `PulseCore.CheckAxioms`).
- **Standard Axioms Only:** Every transitive dependency reported by `Lean.collectAxioms` across all 18 theorems MUST lie within `[propext, Classical.choice, Quot.sound]`.

## 3. State Machine & Verification Pipeline

1. **Extract:** Charon compiles `crates/pulse-core` to LLBC; Aeneas translates LLBC into `lean/PulseCore/PulseCore.lean` (15 public core entrypoints, 0 Aeneas drift).
2. **Refine:** `lean/PulseCore/Refinement.lean` proves total termination and input/output equality (`loop_eq_of_measure`) between each extracted Aeneas function and `lean/PulseCore/SpecModel.lean`.
3. **Prove:** `lean/PulseCore/Proofs.lean` proves all 18 `FSPEC-001..003` security and liveness properties over `SpecModel.lean` and transports them across `Refinement.lean` onto the extracted Aeneas symbols.
4. **Gate Axioms:** `lean/PulseCore/CheckAxioms.lean` runs `#eval` with `Lean.collectAxioms` over all 18 exported theorems and fails closed on any non-standard axiom.
5. **Audit Shell Seam & Emit Attestation:** `TOOL-001` (`rust-test proof-tree --strict-fspec --strict-shell-seam`) verifies zero Aeneas drift, zero Lean warnings, live Axiloom `spec_rev_id` freshness, 100% FSPEC coverage (`0` gaps, `0` FSPEC `conformance_only`), reverse-call shell-seam completeness, and full `CONF-001..004` execution.

## 4. Closed Contract & Refusal Codes

Verification MUST fail closed on any of the following conditions:
- `AENEAS_DRIFT`: regenerated `PulseCore.lean` differs from tracked file.
- `LAKE_BUILD_FAILED`: any Lean compilation error, `sorry`, or linter/deprecation warning.
- `AXIOM_VIOLATION`: any transitive axiom outside `[propext, Classical.choice, Quot.sound]`.
- `FSPEC_GAP` / `STRICT_FSPEC_VIOLATION`: any `FSPEC-001..003` rule unmapped or downgraded to `conformance_only`.
- `SHELL_SEAM_VIOLATION`: any unaudited dependent crate, uncalled direct proof, unproven called `pulse_core` function, or unwaived unresolved seam call.
- `ATTESTATION_DRIFT`: re-verified proof tree fails to match committed schema v3 attestation (`lean/proof-attestation.json`).

## 5. Honest Threat Model

- **Trusted Computing Base (TCB):** Rust compiler (`rustc`), Charon + Aeneas translator (`b434e6e8`), Lean 4.36.0 kernel, and pinned `rust-test` verifier binary (verified by SHA-256).
- **Residual Boundary Risks:** Bugs in `crates/pulse-cli` I/O, kernel peercred FFI, or OS filesystem permissions fall outside the Lean proof boundary and are mitigated through `CONF-001..004`, negative-case boundary testing, and independent security review.

## 6. Conformance & Theorem Matrix

| Rule ID | Spec | Rust Symbol (`crates/pulse-core`) | Aeneas Definition | Exported Lean Theorem (`PulseCore.Proofs`) |
| --- | --- | --- | --- | --- |
| `CP-VIS-001` | `FSPEC-001` | `pulse_core::visibility::effective_observe_mask` | `visibility.effective_observe_mask` | `default_deny` |
| `CP-VIS-002` | `FSPEC-001` | `pulse_core::visibility::can_observe` | `visibility.can_observe` | `projection_sound` |
| `CP-VIS-003` | `FSPEC-001` | `pulse_core::visibility::project_view` | `visibility.project_view` | `projection_complete` |
| `CP-VIS-004` | `FSPEC-001` | `pulse_core::visibility::project_view` | `visibility.project_view` | `hidden_graph_noninterference` |
| `CP-SUP-001` | `FSPEC-002` | `pulse_core::supervision::validate_supervision` | `supervision.validate_supervision` | `no_self_supervision` |
| `CP-SUP-002` | `FSPEC-002` | `pulse_core::supervision::validate_supervision` | `supervision.validate_supervision` | `accepted_graph_acyclic` |
| `CP-SUP-003` | `FSPEC-002` | `pulse_core::supervision::validate_policy` | `supervision.validate_policy` | `nonroot_has_authorized_escalation` |
| `CP-SUP-004` | `FSPEC-002` | `pulse_core::supervision::escalation_chain` | `supervision.escalation_chain` | `escalation_terminates` |
| `CP-RTE-001` | `FSPEC-003` | `pulse_core::routing::effective_message_mask` | `routing.effective_message_mask` | `message_implies_observe` |
| `CP-RTE-002` | `FSPEC-003` | `pulse_core::routing::check_route` | `routing.check_route` | `route_requires_grant` |
| `CP-RTE-003` | `FSPEC-003` | `pulse_core::routing::check_route` | `routing.check_route` | `guest_gateway_only` |
| `CP-RTE-004` | `FSPEC-003` | `pulse_core::render::validate_label` | `render.validate_label` | `projected_label_safe` |
| `CP-RTE-005` | `FSPEC-003` | `pulse_core::render::render_guide_block` | `render.render_guide_block` | `projection_bounded` |
| `CP-RTE-006` | `FSPEC-003` | `pulse_core::routing::check_local_route` | `routing.check_local_route` | `local_route_refines_full_route` |
| `CP-SUP-005` | `FSPEC-002` | `pulse_core::landlord::validate_landlords` | `landlord.validate_landlords` | `landlord_total_accountability` |
| `CP-SUP-006` | `FSPEC-002` | `pulse_core::landlord::resolve_effective_landlord` | `landlord.resolve_effective_landlord` | `landlord_inheritance_and_noninterference` |
| `CP-RTE-007` | `FSPEC-003` | `pulse_core::render::validate_contact_ascii` | `render.validate_contact_ascii` | `contact_ascii_safe` |
| `CP-RTE-008` | `FSPEC-003` | `pulse_core::render::render_guide_block_with_landlord` | `render.render_guide_block_with_landlord` | `projection_with_landlord_bounded` |

---

## 5. Normative Specifications (RFC 2119 / RFC 8174)

### SPEC-001: Topology Input, Owner-Held TOML Policy, Landlords, Preferred Channels, Publication & Revocation

- **Key:** `SPEC-001` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `3` · **Revision:** `r6` (`rev_tb5kt53cg4ytlfco7m2dq66ogu`)
- **Grounded On:** `FSPEC-001`, `FSPEC-002`, `FSPEC-003`
- **Supports:** `CONF-001`, `SPEC-002`

# SPEC-001: Topology Input, Owner-Held TOML Policy, Landlords, Preferred Channels, Publication & Revocation

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-001`) defines the minimal owner-side topology export (`topology-export/v1`), private owner-held TOML policy (`pulse-policy/v1`) including configurable bounded per-seat communication channels (`curator_host` | `matrix`) with explicit `preferred` markers, the human `landlords` registry (`[landlords.<id>]`) with mandatory upward DAG inheritance (`[seat_landlords]`), descriptor-anchored custody, validation over `pulse-core`, immutable generation-directory atomic publication (`curator-pulse compile` emitting compact `directory-view/v3`), and immediate authoritative revocation (`curator-pulse revoke`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Minimal `topology-export/v1` JSON schema (seat IDs, optional direct supervisor, closed seat class — zero workspace paths, zero landlord PII, zero legacy card fields).
- Private `pulse-policy/v1` TOML schema (`deny_unknown_fields`, max `256 KiB`, owner-only regular file, descriptor-anchored custody), with `[channels]` (`preferred: bool`), `[landlords.<id>]`, `[seat_landlords]`, `[[gateways]].channels` (`preferred: bool`), and epoch-bound `[[reinstatements]]`.
- Closed seat/gateway transport channel model (`kind in {"curator_host", "matrix"}`, `<= 4` ordered unique endpoints, target `<= 128 B` ASCII, `preferred = true` on at most `1` input endpoint normalizing `0` marked to index `[0].preferred = true` and refusing `> 1`, `curator_host` bound strictly to owning seat ID, public gateway channels strictly `matrix` disjoint from all internal protected values).
- Closed human `landlords` registry (`<= 64` entries, `display_name`, optional `role`, optional `cooperative_shared` default `false`, `1..=4` ordered unique contact `channels` with closed `kind in {"matrix", "email", "phone", "handle", "note"}` and explicit `preferred` normalization), resolved via Lean-verified `pulse_core::landlord::{validate_landlords, resolve_effective_landlord}` with fail-closed `landlord_missing`, `landlord_unknown`, and `landlord_invalid`.
- Strict universal zero-seat-ID/zero-agent-endpoint hygiene across all landlord cards, complete cross-kind guest/gateway disjointness (including `GatewayBinding.alias`), cooperative transitive inheritance and shared-card confidentiality checks, and mandatory explicit `os_uid_guest` principal bindings on `v3`.
- Immutable generation-directory publication (`<store>/generations/gen-<NNNNNNNN>/`, canonical compact `directory-view/v3` JSON bounded `<= 262144 B`, compact `meta.json` `<= 262144 B`, compact `revocations.json` with `8192 B` emergency headroom) switched atomically under `.store.lock` with fail-closed `.view.pending` managed exports.

### Non-Goals & Out-of-Scope Boundaries
- **External Environment Manager (Out of Scope):** Authoritative for seat membership and direct supervisor topology; emits `topology-export/v1`.
- **Transport & Human Contact Execution (Out of Scope):** Channels and human landlord contacts are purely descriptive metadata conferring zero additional observe, message, delivery, or readiness privileges. Pulse performs zero network, Matrix, SMTP, or telephony calls.
- **Retired Legacy Cards:** Legacy multi-version YAML card formats, converters, and public-key decoders are permanently excluded.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-POL-001` | `decided` | `topology-export/v1` MUST enforce `deny_unknown_fields`, require `schema == "topology-export/v1"`, `1 <= seats.len() <= 64`, unique seat IDs passing `pulse_core::render::validate_label`, closed `class` in `{"operator", "lead", "worker", "guest", "gateway"}`, optional `supervisor` referencing a declared seat ID, and MUST be read through descriptor-anchored `O_NOFOLLOW` custody with bounded read `<= 262144 + 1` bytes (`topology_invalid` / `input_too_large` / `input_custody`). |
| `CP-POL-002` | `decided` | `pulse-policy/v1` TOML MUST enforce `deny_unknown_fields`, require `schema == "pulse-policy/v1"`, `policy_generation >= 1`, descriptor-anchored `O_NOFOLLOW` `0o600` regular-file custody bounded at `<= 262144` bytes, validate every contour/domain/tool/gateway-alias/seat/landlord identifier via `pulse_core::render::validate_label`, deduplicate & sort `domains`/`tools` (`<= 8`), enforce class/execution_class consistency (`guest <-> guest`, `operator <-> owner`), require explicit `execution_class = "guest"` principal bindings for all active `guest` seats on `v3` (`policy_invalid`), and reject undeclared seat references (`unknown_seat_ref`, with the sole ledger-reference exception that `[[reinstatements]]` MAY name valid seat labels absent from `topology` to clear persistent revocations against the live `revocation_epoch`; compile refuses unrevoked reinstatement targets with `policy_invalid`; offline `simulate-route` validates label/duplicate/conflict hygiene without store state). `[channels]` maps declared seats to `1..=4` ordered unique endpoints (`kind in {"curator_host", "matrix"}`, optional `preferred: bool` with `<= 1` true normalizing `0` true to `[0].preferred = true` and rejecting `> 1` with `policy_invalid`; omitted defaults to `[curator_host(seat_id, preferred=true)]`; `curator_host.target == seat_id`; strict Matrix grammar `<= 128 B`). `[landlords.<id>]` (`<= 64` entries) MUST validate `display_name` (`1..=64` trimmed printable ASCII), optional `role` (`1..=64` trimmed printable ASCII), optional `cooperative_shared: bool` (default `false`), and `1..=4` ordered unique contact `channels` (`kind in {"matrix", "email", "phone", "handle", "note"}`, optional `preferred: bool` normalizing `0` true to `[0].preferred = true` and rejecting `> 1`, every `target` passing `pulse_core::render::validate_contact_ascii` plus per-kind grammar: `matrix` exact Matrix grammar, `email` ASCII `local@fqdn` with alphabetic TLD `<= 128 B`, `phone` E.164 `+[1-9][0-9]{6,14}`, `handle` `<= 64 B` total including optional `@` with no `..`/whitespace/URL delimiters, `note` trimmed printable ASCII `<= 128 B`), returning deterministic `landlord_invalid` on any malformed `[landlords]` definition or unknown contact kind. `[seat_landlords]` maps declared seats to declared landlord IDs (`unknown_seat_ref` / `landlord_unknown`). Universal confidentiality (`policy_invalid`): no text field of any landlord (`id`, `display_name`, `role`, all `channels[].target`, ASCII-folded) MAY contain any seat ID or agent seat Matrix endpoint; `guest_landlords` MUST be disjoint from `internal_landlords` (active and revoked); every guest landlord text field, every guest landlord channel target, every `GatewayBinding.alias`, and every `GatewayBinding.channels` target (ASCII-folded) MUST NOT equal or contain any element of `internal_protected_values` (internal seat IDs, internal seat Matrix endpoints, internal landlord IDs, and all 5 kinds of internal landlord channel targets across active and revoked seats). |
| `CP-POL-003` | `decided` | Policy compilation MUST be strictly default-deny: contours, domains, tools, channels, and landlords MUST NEVER synthesize implicit grants. Every directed grant MUST appear explicitly in `[[grants]]` (rejecting duplicate `(from, to)` pairs). Cooperative seats (explicit `same_uid_lead` and unbound non-operator non-guest fallbacks classified as `same_uid_cooperative`) MUST withhold restricted cross-contour, OS-isolated, guest, and gateway targets from compiled grants and projections; furthermore, no seat disclosed to a cooperative caller `c` (`c`, `c.supervisor`, visible peers) MAY inherit its landlord through any seat restricted relative to `c`, and for every landlord `L` disclosed to `c` and every landlord `R` assigned to or resolved for any seat restricted relative to `c` (active or revoked), unless `L.id == R.id && L.cooperative_shared == true`, every ASCII-folded text field of `L` (`id`, `display_name`, `role`, all `channels[].target`) MUST NOT equal or contain `R.id` or any `R.channels[].target` (`policy_invalid`). Compiled `PolicyGraph` and direct landlord table MUST pass `pulse_core::supervision::{validate_supervision, validate_policy, escalation_chain}` and `pulse_core::landlord::{validate_landlords, resolve_effective_landlord}` for all active seats (refusing unresolved active seats or guests without direct landlord with `landlord_missing`, and invalid indices with `landlord_unknown`) before any publication occurs. |
| `CP-POL-004` | `decided` | `curator-pulse compile` MUST stage an entire immutable generation directory `<store>/generations/gen-<NNNNNNNN>.tmp.<pid>/` (`seats/<seat>.json` serialized as canonical compact `directory-view/v3` JSON enforced `<= 262144 B` pre-commit, compact owner-only `meta.json` `<= 262144 B`, and compact `revocations.json` `<= 253952 B`), `fsync` every file and directory, rename into `<store>/generations/gen-<NNNNNNNN>/`, verify monotonic `policy_generation > prior_active_generation` (`generation_rollback`), durably write `.view.pending` on affected/removed managed exports pre-commit, commit `<store>/current.json` atomically under exclusive `.store.lock`, atomically replace `<store>/revocations.json` and `<store>/principals/<seat>/view.json`, and remove stale seat directories in view-first, marker-last order (`unlink view.json` -> `sync_dir` -> `unlink .view.pending` -> `sync_dir` -> `rmdir`). Mode A store readers MUST acquire shared `.store.lock` (`LOCK_SH`, failing closed if missing). Serialized noninterference MUST hold over admitted same-version projections with equal independent `PublicFacts_v3(G, P, c)` (including `caller` tuple, `supervisor` + channels/preferred, guest public `gateway` alias + channels/preferred, visible `peers` + domains/tools/messageable channels/preferred, and per-visible-seat resolved landlord card + `inherited` + 1-hop `disclosed_source_seat`): hidden non-ancestor mutations/revocations, hidden intermediate assignment toggles preserving effective landlord, seat/landlord re-indexing, unused `[landlords]` edits, observe-only peer transport channel/`preferred` mutations, opposite-side guest gateway rebinding (`seat-a-gw < seat-guest < seat-z-gw`) under identical public alias/channels, and `policy_generation` bumps MUST yield byte-identical `seats/<seat>.json` and `principals/<seat>/view.json`. |
| `CP-POL-005` | `decided` | `curator-pulse revoke --store <DIR> --seat <SEAT>` (AI seat revocation, distinct from human landlord contact replacement via `compile`) MUST immediately and atomically append `<SEAT>` to `<store>/revocations.json` (advancing `revocation_epoch`, bounded `<= 262144 B` using reserved `8192 B` emergency headroom), replace `<store>/principals/<seat>/view.json` with a fail-closed `directory-revoked/v1` tombstone, and across every active managed export: clear the entire revoked supervisor tuple (`supervisor`, `supervisor_preferred_channel`, `supervisor_channels`, `supervisor_landlord`), remove revoked peers (with their channels and landlords), scrub `source_seat = None` on any retained card whose `source_seat` was revoked, retain each surviving seat's independently-approved accountable landlord card, preserve legacy `v1`/`v2` format on pre-migration stores, reapply cooperative withholding, re-render `guide_block`, and run `verify_directory_view` before atomic write. Pre-commit `.view.pending` markers and rollback tracking MUST ensure interrupted revocations fail closed for Mode B until reconciled. Compiling a replacement policy MUST preserve all outstanding live revocations in `revocations.json` independently of topology membership unless an explicit epoch-bound `[[reinstatements]]` entry matches the live `revocation_epoch` under `.store.lock` (`policy_invalid`), and MUST enforce the `253952 B` compile revocation-ledger cap (`input_too_large`). Missing `revocations.json`, missing `.store.lock`, or missing `current.json` with existing finalized history MUST fail closed (`input_custody`). |

## 3. State Machine, Verdict Semantics & Data Model

### Normative Valid Positive Example (`topology-export/v1` + `pulse-policy/v1`)
```json
{
  "schema": "topology-export/v1",
  "generation": 1,
  "seats": [
    { "id": "seat-root", "class": "operator" },
    { "id": "seat-alpha", "supervisor": "seat-root", "class": "lead" },
    { "id": "seat-remote", "supervisor": "seat-root", "class": "worker" },
    { "id": "seat-gw", "supervisor": "seat-root", "class": "gateway" },
    { "id": "seat-guest", "supervisor": "seat-root", "class": "guest" }
  ]
}
```
```toml
schema = "pulse-policy/v1"
policy_generation = 1
revoked = []

[contours]
contour-core = ["seat-root", "seat-alpha", "seat-remote", "seat-gw"]
contour-guest = ["seat-guest"]

[domains]
seat-alpha = ["domain-core"]
seat-remote = ["domain-remote"]

[tools]
seat-alpha = ["tool-cli"]

[landlords.owner-alice]
display_name = "Alice Operator"
role = "Fleet Lead"
channels = [
  { kind = "matrix", target = "@alice-human:example.invalid", preferred = true },
  { kind = "email", target = "alice@example.invalid" },
]

[landlords.client-bob]
display_name = "Bob External"
role = "Guest Sponsor"
channels = [
  { kind = "email", target = "bob-public@guest.example" },
  { kind = "handle", target = "@bob_public" },
]

[seat_landlords]
seat-root = "owner-alice"
seat-guest = "client-bob"

[channels]
seat-root = [
  { kind = "curator_host", target = "seat-root", preferred = true },
  { kind = "matrix", target = "@root-bot:fleet.example" },
]
seat-remote = [
  { kind = "matrix", target = "!remote-room:fleet.example", preferred = true },
  { kind = "curator_host", target = "seat-remote" },
]

[[grants]]
from = "seat-alpha"
to = "seat-root"
observe = true
message = true

[[grants]]
from = "seat-alpha"
to = "seat-remote"
observe = true
message = true

[[grants]]
from = "seat-remote"
to = "seat-root"
observe = true
message = true

[[grants]]
from = "seat-gw"
to = "seat-root"
observe = true
message = true

[[grants]]
from = "seat-guest"
to = "seat-gw"
observe = true
message = true

[[gateways]]
guest = "seat-guest"
gateway = "seat-gw"
alias = "gw-public"
channels = [
  { kind = "matrix", target = "!public-lobby:gateway.example", preferred = true },
]

[[principals]]
uid = 501
seat = "seat-root"
execution_class = "owner"

[[principals]]
uid = 502
seat = "seat-alpha"
execution_class = "isolated_worker"

[[principals]]
uid = 503
seat = "seat-remote"
execution_class = "isolated_worker"

[[principals]]
uid = 504
seat = "seat-gw"
execution_class = "isolated_worker"

[[principals]]
uid = 505
seat = "seat-guest"
execution_class = "guest"
```

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Owner commands:
  - `curator-pulse compile --topology <PATH> --policy <PATH> --store <DIR>`
  - `curator-pulse revoke --store <DIR> --seat <SEAT>`
- Deterministic refusal codes (exit `1`, stderr `ERR <code>`, empty stdout):
  - `input_custody`, `input_too_large`, `topology_invalid`, `policy_invalid`, `landlord_missing`, `landlord_unknown`, `landlord_invalid`, `duplicate_seat`, `duplicate_grant`, `unknown_seat_ref`, `seat_count_out_of_bounds`, `self_supervision`, `supervision_cycle`, `message_without_observe`, `guest_direct_grant_forbidden`, `supervisor_not_authorized`, `label_invalid`, `render_budget_exceeded`, `generation_rollback`, `atomic_publish_failed`.
- Usage errors exit `2` (`ERR usage`).

## 5. Honest Threat Model & Security Invariants

- **Mandatory Accountability & Syntactic Hygiene:** Lean-proven `validate_landlords` guarantees zero active unaccountable orphan agents; `validate_contact_ascii` and strict per-kind grammars block control/ANSI/newline/delimiter injection, while operators remain responsible for keeping contacts strictly non-secret.
- **Universal Separation & Guest Disjointness:** Prohibiting seat IDs and agent Matrix endpoints inside all landlord text fields prevents observe-only transport leakage and revoked-seat residue; full cross-kind ASCII-folded substring exclusion across guest landlord fields, `GatewayBinding.alias`, and `GatewayBinding.channels` prevents internal contact leakage into guest sandboxes.
- **1-Hop Provenance & Cooperative Shared-Card Control:** Limiting inherited `source_seat` disclosure to a caller's own direct supervisor prevents hidden-intermediate topology inference; explicit `cooperative_shared = true` prevents accidental restricted contact exposure to same-UID cooperative callers.
- **Compact `v3` Sizing & Seat-vs-Human Revocation Distinction:** Canonical compact `v3` serialization keeps maximal 64-seat dense views (`~215 KiB`) well below `262144 B` so reconciliation and emergency revocation never wedge.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-POL-001` | `CONF-001` | `cp_pol_001_topology_schema_bounds_and_hygiene` |
| `CP-POL-002` | `CONF-001` | `cp_pol_002_policy_toml_strict_parsing_and_custody` |
| `CP-POL-003` | `CONF-001` | `cp_pol_003_complete_64x64_matrix_and_default_deny` |
| `CP-POL-004` | `CONF-001` | `cp_pol_004_atomic_generation_publish_and_reindexed_noninterference` |
| `CP-POL-005` | `CONF-001` | `cp_pol_005_immediate_revocation_tombstone_and_rollback_refusal` |

---

### SPEC-002: Kernel Principal Binding, Descriptor-Anchored Custody & Fail-Closed Authority Separation

- **Key:** `SPEC-002` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `4` · **Revision:** `r4` (`rev_gcwtzgunnw33omt6jqfm2jxv7y`)
- **Grounded On:** `FSPEC-001`, `SPEC-001`
- **Supports:** `CONF-002`, `SPEC-003`, `SPEC-004`

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-002`) defines kernel principal authentication (`LOCAL_PEERCRED` on macOS, `SO_PEERCRED` on Linux, and verified invoking UID custody for standalone CLI execution), continuous descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) projection custody, execution-class authority separation, owner-store vs per-principal isolation, and fail-closed refusal semantics.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Kernel peer credential extraction (`peer_uid` via `LOCAL_PEERCRED` / `SO_PEERCRED`) returning a sealed `VerifiedPeerUid` type for UDS-authenticated seams.
- Standalone CLI identity verification requiring `getuid() == geteuid()` (refusing setuid mismatches with `os_principal`).
- Owner store (`0o700`, owner-only `current.json`, `revocations.json`, `generations/`, policy) strictly separated from isolated per-principal read-only delivery (Mode A: trusted Host reading owner store after `LOCAL_PEERCRED`/`SO_PEERCRED`; Mode B: per-principal read-only directory `<store>/principals/<seat>/view.json` containing zero sibling filenames or global manifests).
- Honest four-class authority matrix (`owner`, `same_uid_lead`, `isolated_worker`, `guest`) where `same_uid_lead` is explicitly convenience-only (`adversarial_isolation: false`, never certified for strong cross-contour confidentiality).
- Continuous descriptor-anchored filesystem resolution (`openat` component-by-component with `O_NOFOLLOW`, `fstat` per descriptor, bounded `take(cap + 1)` read).

### Non-Goals & Out-of-Scope Boundaries
- OS user creation, macOS sandbox profiles, Linux namespaces, and Session Host control-socket ACLs are deployment/host obligations outside Pulse.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-AUTH-001` | `decided` | **Zero-Weight Ambient Claims:** Environment variables (`CURATOR_PULSE_AGENT`, `A2A_AGENT`, `USER`, etc.), working directory, profile names, CLI flags, and `AttachmentRequest.seat` MUST carry **zero authorization weight**. Authoritative delivery checks MUST NEVER accept a caller-supplied `--caller-uid` from argv; principal identity MUST derive strictly from a kernel-authenticated `VerifiedPeerUid` (`LOCAL_PEERCRED`/`SO_PEERCRED` or verified invoking `getuid() == geteuid()`). |
| `CP-AUTH-002` | `decided` | **Continuous Descriptor-Anchored Custody & Peercred:** `peercred.rs` (the sole narrow audited platform FFI module in `crates/pulse-cli`, keeping `crates/pulse-core` strictly `#![forbid(unsafe_code)]`) MUST extract kernel peer UID via `LOCAL_PEERCRED` (macOS) / `SO_PEERCRED` (Linux) with strict return/length checks. All file opens (topology, policy, store, `current.json`, `revocations.json`, views) MUST anchor at a trusted root directory descriptor, walk relative components via `openat(..., O_NOFOLLOW | O_CLOEXEC)`, verify `fstat` on each opened descriptor (regular file/directory, non-group/world-writable, expected ownership), and bound reads to `MAX_POLICY_FILE_BYTES + 1` bytes (`input_custody` / `input_too_large`). |
| `CP-AUTH-003` | `decided` | **Execution-Class & Administrative Authority Separation:** `isolated_worker` and `guest` principals MUST bind injectively (`1:1` `uid -> seat`, refusing duplicate UID binding with `caller_ambiguous`), MUST NOT share a UID with `owner` administrative authority, and report `adversarial_isolation: true` ONLY under OS-isolated UID custody. `same_uid_lead` (cooperative leads sharing an owner UID) MUST report `trust_boundary: "same_uid_cooperative"` and `adversarial_isolation: false`, treated strictly as convenience with restricted cross-contour access withheld until real cross-UID isolation is deployed. Unmapped UIDs MUST refuse `caller_unknown`. |
| `CP-AUTH-004` | `decided` | **Path-Traversal, Symlink, Isolated-Reader & Revocation Enforcement:** Seat/target identifiers MUST pass `pulse_core::render::validate_label` before any path construction (rejecting `..`, `/`, `\`, NUL, control bytes). Isolated readers MUST NEVER require read access to the owner's global manifest, sibling projection filenames, or policy file; loading a `directory-revoked/v1` tombstone or any seat listed in `revocations.json` MUST fail closed (`revoked`, exit `1`, empty stdout). |

## 3. State Machine, Verdict Semantics & Data Model

### Principal Execution Classes
| Execution Class | Topology Class Allowed | Identity Source | Trust Boundary | Restricted Contour Access |
| --- | --- | --- | --- | --- |
| `owner` | `operator` | Owner UID + explicit admin CLI (`compile`, `revoke`, `simulate-route`) | `owner_admin` | Administrative only; disjoint from agent views |
| `same_uid_lead` | `lead`, `worker`, `gateway` | Cooperative owner-provisioned seat view | `same_uid_cooperative` (`adversarial_isolation: false`) | **Withheld** (convenience only) |
| `isolated_worker` | `lead`, `worker`, `gateway` | Kernel `VerifiedPeerUid` (1:1 UID -> seat) | `os_uid_isolated` (`adversarial_isolation: true`) | Permitted per verified `pulse-core` policy |
| `guest` | `guest` | Kernel `VerifiedPeerUid` (1:1 UID -> guest) | `os_uid_guest` (`adversarial_isolation: true`) | Gateway-only per `FSPEC-003` |
| Unknown / Ambiguous | none | Unmapped / duplicate isolated UID | none | **DENY ALL** (`caller_unknown` / `caller_ambiguous`) |

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Refusal codes (exit `1`, stderr `ERR <code>`, empty stdout):
  - `os_principal`, `caller_unknown`, `caller_ambiguous`, `principal_mismatch`, `input_custody`, `input_too_large`, `view_invalid`, `revoked`, `access_denied`.
- `crates/pulse-core` enforces `#![forbid(unsafe_code)]`; `crates/pulse-cli` enforces `#![deny(unsafe_code)]` with narrow `#[allow(unsafe_code)]` confined strictly to `crates/pulse-cli/src/peercred.rs` and `crates/pulse-cli/src/custody.rs` (`openat`/`O_NOFOLLOW`/`fstat` syscalls).

## 5. Honest Threat Model & Security Invariants

- **TOCTOU & Symlink Resistance:** Descriptor-anchored `openat` with `O_NOFOLLOW` + `fstat` on the actual opened FD + bounded `.take(cap + 1)` eliminates pathname-swap TOCTOU and symlink-chain traversal races.
- **Zero-Leak Isolated Custody:** In Mode A (Host-mediated) and Mode B (per-principal read-only directory), an isolated guest or worker cannot list sibling seat filenames, read the owner's `current.json` generation counter, or read `pulse-policy/v1`.
- **Honest Test Boundary:** Same-UID unit/socketpair tests verify kernel `LOCAL_PEERCRED`/`SO_PEERCRED` extraction and UID-mapping logic; certifying real cross-contour isolation in production requires actual multi-UID OS deployment acceptance.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-AUTH-001` | `CONF-002` | `cp_auth_001_ambient_env_cwd_arg_spoofing_ignored_and_refused` |
| `CP-AUTH-002` | `CONF-002` | `cp_auth_002_peercred_uds_and_dirfd_custody_checks` |
| `CP-AUTH-003` | `CONF-002` | `cp_auth_003_execution_class_isolation_and_ambiguous_denial` |
| `CP-AUTH-004` | `CONF-002` | `cp_auth_004_symlink_traversal_and_revocation_fail_closed` |

---

### SPEC-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025, Guide & CLI

- **Key:** `SPEC-003` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Depth:** `5` · **Revision:** `r6` (`rev_ooksrg7ouidzign2ps2dyo26g4`)
- **Grounded On:** `FSPEC-003`, `SPEC-002`
- **Supports:** `CONF-003`, `SPEC-004`

# SPEC-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025, Guide & CLI

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-003`) defines the closed, canonical-compact, noninterfering `directory-view/v3` projection schema (with strict triple-reader `directory-view/v1` and `directory-view/v2` backward compatibility), explicit `preferred` channel designation on seats, public gateways, and human landlords, accountable human landlord projection with 1-hop provenance privacy, optional `SPEC-025` `attachment-provider/v1` (`slot=directory`, `provider=curator-pulse`, `env: {}`), Lean-verified canonical guide rendering with the `Landlord` line (`<= 798 B <= 1024 B`), and the standalone `curator-pulse` CLI (`whoami`, `peers`, `route <target>`, `landlord <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Closed, canonical-compact, noninterfering `directory-view/v3` JSON (`deny_unknown_fields`, required-nullable keys via `deserialize_with` rejecting omitted nullable keys as `view_invalid`, exact-1 `preferred: bool` + matching `preferred_channel` summaries, mandatory `landlord` + `supervisor_landlord` + `peers[].landlord` with 1-hop provenance verification, ZERO landlord field on guest `gateway`, ZERO global `policy_generation`), plus strict legacy `directory-view/v1` and `directory-view/v2` decoding and version-preserving `reconcile`/`revoke`.
- Exact `SPEC-025` `attachment-provider/v1` parity (`curator-pulse attach-provider`) across `v1`/`v2`/`v3` views and stores with `env: {}`, `ingress: false`, and fixed non-echoing diagnostics.
- Lean-verified guide rendering (`curator-pulse guide`) backed strictly by `pulse_core::render::render_guide_block_with_landlord` on `v3` (`<= 798 B <= 1024 B`, guest `<= 384 B`, `<= 6` peers, `0` subprocesses, `0` network calls) and `pulse_core::render::render_guide_block` on legacy `v1`/`v2`.
- Standalone CLI exposing `whoami`, `peers` (7-column TSV + JSON), `route <target>` (4-column TSV + JSON), `landlord <target>` (JSON + text, zero existence oracle), `guide`, `compile`, `revoke`, `attach-provider`, and `simulate-route`.

### Non-Goals & Out-of-Scope Boundaries
- **External Supervised Session Host (Out of Scope):** Consumes `directory-view/v3` (or `v1`/`v2`) or `guide` locally and enforces delivery independently (`SPEC-004`).
- **External Transport Clients (Out of Scope):** Agents invoke an external session host or external Matrix client using projected channels; Pulse performs zero network or messaging calls.
- **External Environment Manager (Out of Scope):** Registers `/attachments/directory` per `SPEC-025` and enforces the S4 env denylist.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-VIEW-001` | `decided` | **`directory-view/v3` Closed Required-Nullable Schema & Strict Triple-Reader (`v1` | `v2` | `v3`):** Newly compiled per-seat projections MUST serialize as canonical compact JSON (`<= 262144 B`) with `schema = "directory-view/v3"`, `deny_unknown_fields`, and required-nullable deserialization (rejecting omitted nullable keys, duplicate keys, unknown keys, or mixed-version keys with `view_invalid`). Required top-level fields: `schema`, `caller` (`seat`, `class`, `trust_boundary`, `adversarial_isolation`, requiring `os_uid_guest` + `adversarial_isolation == true` for `v3` guests), `landlord` (`LandlordView`: `id`, `display_name`, `role`, `preferred_channel`, `channels` `1..=4` with exact 1 `preferred == true` matching `preferred_channel` including `preferred == true`, `inherited`, `source_seat`), `supervisor`, `supervisor_preferred_channel`, `supervisor_channels` (`1..=4` exact 1 preferred when `supervisor` present, else `[]` + `null`), `supervisor_landlord` (`Some` iff `supervisor` present, `null` for guests/root), `gateway` (guest only; `alias`, `route_mode`, `preferred_channel`, `channels` `0..=4` Matrix-only exact 1 preferred when non-empty; ZERO landlord field), `peers` (canonical ascending `seat` order; `seat`, sorted unique `domains`/`tools`, `can_message`, `readiness`, `preferred_channel`, `channels` with exact 1 preferred when `can_message` else `[]` + `null`, and mandatory `landlord` on all visible peers), `visible_peer_count`, `guide_peers_truncated`, `guide_block`. 1-hop provenance wire invariants on `v3`: guest caller requires `!inherited && source_seat == Some(caller.seat)`; direct caller requires `source_seat == Some(caller.seat)`; inherited caller with present `supervisor` & `supervisor_landlord` requires matching effective landlord card and `source_seat == Some(sup)` iff `!supervisor_landlord.inherited` else `None` (and `None` when `supervisor` is `None`); `supervisor_landlord` and every `peer.landlord` require `source_seat == Some(seat)` when direct and `None` when inherited. Readers MUST strictly dispatch on `schema` accepting closed `v1`, closed `v2`, and closed `v3` without repairing malformed lists. |
| `CP-VIEW-002` | `decided` | **Strict `SPEC-025` `slot=directory` Attachment Provider (`env: {}`):** `curator-pulse attach-provider` MUST parse all 8 closed fields of `AttachmentRequest` with `deny_unknown_fields`, require `protocol == "attachment-provider/v1"`, `slot == "directory"`, and `op in {"prepare", "check"}`, validate referenced `v1`/`v2`/`v3` views via both `params.view` and `params.store` (mapping malformed channels, preferred mismatches, inconsistent landlord cards, missing required-nullable keys, and all landlord/view/custody errors to `status: "unavailable"`, `error.code: "custody_failed"` with fixed non-echoing messages leaking ZERO channel/landlord strings), emit strictly closed 7-field `AttachmentResponse` (`provider: "curator-pulse"`, `env: {}`, `ingress: false`, `<= 65536 B` stdout, exit `0`), and support unbound `op == "check"` with `seat == "check"`. |
| `CP-VIEW-003` | `decided` | **Canonical Lean-Verified Guide Rendering with Landlord Line (`guide`):** `curator-pulse guide --view <PATH>` (or `--store <DIR>`) MUST load the `v1`/`v2`/`v3` view via descriptor-anchored custody (`SPEC-002`), validate all labels and primary contact via `pulse_core::render::{validate_label, validate_contact_ascii}`, re-render strictly via Lean-verified `pulse_core::render::render_guide_block_with_landlord` on `v3` (`<= 798 B <= 1024 B`, guest `<= 384 B`, inserting `Landlord    <id> (<preferred_channel.target>)\n` after `Me`) and `pulse_core::render::render_guide_block` on legacy `v1`/`v2`, refuse tampered/mismatched `guide_block` (`view_invalid`), emit `<= 6` peers, and perform `0` subprocess spawns and `0` network calls. |
| `CP-VIEW-004` | `decided` | **Standalone CLI (`whoami`, `peers`, `route <target>`, `landlord <target>`, `simulate-route`):** `curator-pulse` MUST expose `whoami`, `peers`, `route <target>`, `landlord <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`, `--help`, and `--version`, requiring explicit `--view` or `--store` (zero ambient env authority). `whoami` JSON exposes `landlord`, `supervisor_preferred_channel`, `supervisor_channels`, `supervisor_landlord`, and `gateway` (`text` appends labeled lines). `peers` JSON exposes `preferred_channel`, `channels`, and `landlord` per peer; `text` emits 7 tab-separated columns `seat\tperm\treadiness\tdomains\ttools\tchannels\tlandlord` with preferred channel marked `*<kind>:<target>`, landlord summarized `<id>:<kind>:<target>` (primary preferred contact), and `-` when absent. `route <target>` adjudicates strictly via `pulse_core::routing::check_local_route` and surfaces `preferred_channel`, `channels`, and `landlord` (`supervisor_landlord` for `ask_supervisor`, `peer.landlord` for `ask_peer`, `null` for `gateway_only` or legacy `v1`/`v2`; shared identically with `simulate-route`, which returns `preferred_channel: null`, `channels: []`, `landlord: null` on refusal); `route --format text` emits 4 tab-separated columns `<mode>\t<preferred_or_dash>\t<channels_or_dash>\t<landlord_or_dash>`. `landlord <target>` validates `<target>` via `validate_label` and resolves strictly against the caller's verified `v3` view (self, direct supervisor, or visible peer — observe-only or messageable), refusing hidden, nonexistent, revoked, guest-gateway, and all legacy `v1`/`v2` queries uniformly with `ERR access_denied` (exit `1`, empty stdout). Exit `0` on success (and typed JSON protocol replies from `attach-provider` and `simulate-route`), `1` on refusal, `2` on usage error. |

## 3. State Machine, Verdict Semantics & Data Model

### `directory-view/v3` Example (Non-Guest Lead — Inherited 1-Hop Landlord, Dual-Channel Preferred)
```json
{
  "schema": "directory-view/v3",
  "caller": {
    "seat": "seat-alpha",
    "class": "lead",
    "trust_boundary": "os_uid_isolated",
    "adversarial_isolation": true
  },
  "landlord": {
    "id": "owner-alice",
    "display_name": "Alice Operator",
    "role": "Fleet Lead",
    "preferred_channel": { "kind": "matrix", "target": "@alice-human:example.invalid", "preferred": true },
    "channels": [
      { "kind": "matrix", "target": "@alice-human:example.invalid", "preferred": true },
      { "kind": "email", "target": "alice@example.invalid", "preferred": false }
    ],
    "inherited": true,
    "source_seat": "seat-root"
  },
  "supervisor": "seat-root",
  "supervisor_preferred_channel": { "kind": "curator_host", "target": "seat-root", "preferred": true },
  "supervisor_channels": [
    { "kind": "curator_host", "target": "seat-root", "preferred": true },
    { "kind": "matrix", "target": "@root-bot:fleet.example", "preferred": false }
  ],
  "supervisor_landlord": {
    "id": "owner-alice",
    "display_name": "Alice Operator",
    "role": "Fleet Lead",
    "preferred_channel": { "kind": "matrix", "target": "@alice-human:example.invalid", "preferred": true },
    "channels": [
      { "kind": "matrix", "target": "@alice-human:example.invalid", "preferred": true },
      { "kind": "email", "target": "alice@example.invalid", "preferred": false }
    ],
    "inherited": false,
    "source_seat": "seat-root"
  },
  "gateway": null,
  "peers": [],
  "visible_peer_count": 0,
  "guide_peers_truncated": false,
  "guide_block": "## Fleet Surroundings\nMe          seat-alpha\nLandlord    owner-alice (@alice-human:example.invalid)\nSupervisor  seat-root\n"
}
```

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- `attach-provider` closed diagnostic codes: `invalid_request`, `unsupported_slot`, `view_missing`, `view_revoked`, `custody_failed`, `principal_mismatch`.
- CLI flags:
  - `curator-pulse whoami (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]`
  - `curator-pulse peers (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]`
  - `curator-pulse route <TARGET> (--view PATH | --store DIR) [--format json|text]`
  - `curator-pulse landlord <TARGET> (--view PATH | --store DIR) [--format json|text]`
  - `curator-pulse guide (--view PATH | --store DIR)`
  - `curator-pulse compile --topology PATH --policy PATH --store DIR`
  - `curator-pulse revoke --store DIR --seat SEAT`
  - `curator-pulse attach-provider`
  - `curator-pulse simulate-route --topology PATH --policy PATH --caller SEAT --target SEAT`
  - `curator-pulse --help | --version`

## 5. Honest Threat Model & Security Invariants

- **Structural Validation vs Authenticity:** `verify_directory_view` enforces closed required-nullable fields, exact-1 preferred consistency, strict channel/contact grammar, 1-hop provenance consistency, and canonical Lean-verified `guide_block` equality, NOT cryptographic authentication of arbitrary copied offline files. Authoritative reads and instant revocation require owner `--store` custody or managed `<store>/principals/<seat>/view.json`.
- **Zero-Oracle Landlord Queries:** `curator-pulse landlord <TARGET>` inspects strictly the caller's verified projection and returns uniform `ERR access_denied` for hidden, nonexistent, revoked, guest-gateway, and legacy `v1`/`v2` queries.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-VIEW-001` | `CONF-003` | `cp_view_001_directory_view_v1_closed_schema_and_guest_isolation` |
| `CP-VIEW-002` | `CONF-003` | `cp_view_002_spec025_attach_provider_slot_directory_parity` |
| `CP-VIEW-003` | `CONF-003` | `cp_view_003_guide_block_bounded_safe_and_zero_subprocesses` |
| `CP-VIEW-004` | `CONF-003` | `cp_view_004_cli_whoami_peers_route_and_tampered_view_refusal` |

---

### SPEC-004: Independent Host Delivery Auth, Ack-Only Contract, 25ms Advisory Readiness & Perf Budgets

- **Key:** `SPEC-004` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Depth:** `6` · **Revision:** `r5` (`rev_egzlldluii4fg7xpatzjosxyci`)
- **Grounded On:** `FSPEC-003`, `SPEC-002`, `SPEC-003`
- **Supports:** `CONF-004`

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-004`) defines the independent Host delivery-authorization seam (`delivery-auth/v1`), the acknowledgement-only cross-contour messaging contract (`delivery-ack/v1`), optional bounded advisory readiness collection (`readiness-probe/v1`, single monotonic `25 ms` total deadline, fallback `unknown`), and mandatory release performance budgets.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Kernel-authenticated delivery authorization seam (`authorize_delivery_for_peer` taking a sealed `VerifiedPeerUid` from `LOCAL_PEERCRED`/`SO_PEERCRED` + current owner store/policy + `revocations.json` + exact target), returning closed tagged `delivery-auth/v1` JSON (never reading argv `--caller-uid`, never trusting cached guide text).
- Closed acknowledgement-only cross-contour receipt schema (`delivery-ack/v1`, `<= 4096` bytes, mandatory opaque `correlation_id` on `accepted`, enumerated closed `refusal_code` on `refused`, zero target snapshot fields, zero privileged fallback).
- Opt-in advisory readiness (`readiness-probe/v1`) enforcing a single monotonic `25 ms` wall-clock deadline started BEFORE socket custody/connect/write/read, discarding late replies and returning `unknown`.
- Empirical release performance and RSS budgets verified on `<build-host>`, measuring added Host guide latency separately from standalone core projection and CLI cold start.

### Non-Goals & Out-of-Scope Boundaries
- **External Supervised Session Host (Out of Scope):** Owns notice queuing, `--ask` IPC transport, correlation-ID tracking, and authorized reply routing. Pulse NEVER acquires session-control privileges.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-DELIV-001` | `decided` | **Independent Kernel-Authenticated Delivery Authorization (`delivery-auth/v1`):** Host delivery authorization MUST accept ONLY a kernel-authenticated `VerifiedPeerUid` (never argv `--caller-uid`, env vars, or cached guide text), load current owner policy and authoritative `revocations.json`, reject revoked/unknown/ambiguous callers and `same_uid_lead` restricted contour attempts fail-closed, invoke `pulse_core::routing::check_route`, and emit closed tagged `delivery-auth/v1` JSON (`schema`, `permitted`, `mode`, `refusal_code`, `bound_generation`). Denied decisions MUST carry closed enumerated `refusal_code` in `{"caller_unknown", "caller_ambiguous", "revoked", "access_denied", "route_denied", "isolation_required"}`. |
| `CP-DELIV-002` | `decided` | **Acknowledgement-Only Cross-Contour Contract (`delivery-ack/v1`):** Every cross-contour ask receipt MUST obey closed `delivery-ack/v1` (`deny_unknown_fields`, `<= 4096` bytes): `status == "accepted"` MUST carry `correlation_id` matching `^[a-z0-9_-]{8,64}$` and `refusal_code: null`; `status == "refused"` MUST carry `correlation_id: null` and a closed enumerated `refusal_code`; target status snapshots, session records, WakeHooks, goals, and pending deliveries MUST be rejected; refused `--ask` requests MUST NEVER fall back to privileged enqueue. Replies MUST be independently authorized. |
| `CP-DELIV-003` | `decided` | **Single-Deadline 25 ms Advisory Readiness (`readiness-probe/v1`):** Opt-in readiness (`--with-readiness --host-sock <PATH>`) MUST NEVER run during `curator-pulse guide` (`0` subprocesses, `0` network calls). It MUST capture `deadline = Instant::now() + 25ms` BEFORE all probe work (socket custody, connect, write, read), apply remaining time (`deadline - now`) to every socket/poll step, authenticate the local Unix socket endpoint (never TCP/network or subprocesses), send closed `{"protocol":"readiness-probe/v1","targets":[...]}` capped at `<= 4096` bytes, bound response frames at `<= 4096` bytes, discard any response arriving past `deadline`, and return `readiness: "unknown"` on timeout, missing socket, custody failure, or malformed reply without ever modifying `peers` or route authorization. |
| `CP-DELIV-004` | `decided` | **Release Performance & Resource Budgets:** Release builds MUST empirically meet ALL budgets on target arm64 hardware: (a) incremental Host guide load+verify+render latency `p95 <= 5 ms`, (b) cold standalone CLI (`whoami`/`peers`/`route`) `p95 <= 50 ms`, (c) 64-seat full projection generation (`pulse_core` + JSON view serialization, excl. disk I/O) `p95 <= 10 ms`, (d) rendered guide block `<= 1024` bytes and `<= 6` peers, (e) CLI peak RSS `<= 16 MiB`, (f) guide subprocesses = `0` and network calls = `0`, (g) optional readiness total deadline `<= 25 ms`. |

## 3. State Machine, Verdict Semantics & Data Model

### `delivery-auth/v1` (Tagged Protocol Decision)
```json
{
  "schema": "delivery-auth/v1",
  "permitted": true,
  "mode": "ask_supervisor",
  "refusal_code": null,
  "bound_generation": 1
}
```

### `delivery-ack/v1` (Ack-Only Cross-Contour Receipt)
```json
{
  "schema": "delivery-ack/v1",
  "status": "accepted",
  "correlation_id": "ask-9f8e7d6c5b4a3210",
  "refusal_code": null
}
```

### `readiness-probe/v1` (Local UDS Advisory Protocol)
- Request (single newline-terminated JSON line, `<= 4096` bytes): `{"protocol":"readiness-probe/v1","targets":["seat-beta"]}\n`
- Response (single newline-terminated JSON line, `<= 4096` bytes): `{"protocol":"readiness-probe/v1","statuses":{"seat-beta":"ready"}}\n` (unknown/missing keys default to `"unknown"`, extra unlisted keys ignored — never adding seats!).

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Closed `delivery-auth/v1` / `delivery-ack/v1` refusal codes:
  - `caller_unknown`, `caller_ambiguous`, `revoked`, `access_denied`, `route_denied`, `isolation_required`, `policy_unavailable`, `delivery_rejected`.
- Non-authorizing owner diagnostic CLI (`curator-pulse simulate-route --topology PATH --policy PATH --caller SEAT --target SEAT`) emits `"authoritative": false` and MUST NEVER be invoked by Host for enforcement.

## 5. Honest Threat Model & Security Invariants

- **Zero Snapshot Leakage:** Rejecting any unknown field in `delivery-ack/v1` guarantees target state snapshots cannot leak across contours.
- **Zero Readiness Amplification:** Ignoring any seat key in `readiness-probe/v1` responses not already present in the caller's authorized `peers` list guarantees a compromised readiness responder CANNOT inject unauthorized seats into `peers`.
- **Monotonic Deadline Enforcement:** Starting the `25 ms` timer prior to socket custody and discarding post-deadline responses bounds CLI latency even under OS scheduling jitter or stalled peer sockets.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-DELIV-001` | `CONF-004` | `cp_deliv_001_independent_delivery_auth_and_revocation` |
| `CP-DELIV-002` | `CONF-004` | `cp_deliv_002_ack_only_schema_rejects_snapshot_fields` |
| `CP-DELIV-003` | `CONF-004` | `cp_deliv_003_advisory_readiness_25ms_deadline_and_unknown_fallback` |
| `CP-DELIV-004` | `CONF-004` | `cp_deliv_004_release_latency_rss_and_zero_subprocess_budgets` |

---

## 9. Executable Conformance Suites

### CONF-001: 64x64 Matrix, Landlords, Preferred Channels, Noninterference & Revocation Conformance Suite

- **Key:** `CONF-001` · **Type:** `conformance` · **State:** `accepted` · **Support:** `supported` · **Depth:** `4` · **Revision:** `r4` (`rev_gdq3nwz55xaby3qfwvi34oqksy`)
- **Grounded On:** `SPEC-001`

# CONF-001: 64x64 Matrix, Landlords, Preferred Channels, Noninterference & Revocation Conformance Suite

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-001`) verifying `SPEC-001` (`CP-POL-001`–`CP-POL-005`): `topology-export/v1` and `pulse-policy/v1` strict parsing including closed communication channels (`curator_host` | `matrix`) with explicit `preferred` markers, the human `landlords` registry (`[landlords.<id>]`, `[seat_landlords]`) with mandatory upward inheritance, universal/guest/cooperative confidentiality checks, complete 64×64 authorization/channel/landlord matrix verification, max-density 64-seat compact `v3` publish/readback/emergency-revoke, differential re-indexed noninterference across opposite-side gateway rebinding and hidden intermediate assignment toggles, atomic publication, and epoch-bound revocation/reinstatement continuity.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_policy_matrix.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002` (`rust-test test` / `rust-test prop`)
- **Out of Scope:** Live multi-UID OS user administration and external environment manager binaries.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-001-01` | `CP-POL-001` | `decided` | Positive `topology-export/v1` (`N=1`, multi-root, `N=64` chain) + negative unknown fields, `N=0`, `N=65`, duplicate IDs, invalid classes, `>256 KiB` cap. |
| `CONF-001-02` | `CP-POL-002` | `decided` | Positive `pulse-policy/v1` TOML (preferred-channel normalization 0->[0] & explicit non-zero preferred index, `[landlords.<id>]` across all 5 contact kinds `matrix|email|phone|handle|note`, 64-byte handle incl. `@`, upward inheritance, explicit guest binding & disjoint guest landlord) + negative `landlord_missing` (root/orphan/guest without direct landlord), `landlord_unknown`, `landlord_invalid` (unknown kind, `>64` landlords, `>4` contacts, `>1` preferred, bad email/phone/handle/note/display_name), `>1` preferred on seat/gateway channels, unbound active guest on `v3`, universal seat-ID/agent-endpoint leakage in any landlord text/channel kind (incl. observe-only `handle`), cross-kind guest contact/text/gateway-alias/gateway-channel overlap (incl. revoked assignments). |
| `CONF-001-03` | `CP-POL-003` | `decided` | **Complete 64×64 Authorization, Channel & Landlord Matrix:** Exhaustively verify all `64 × 64 = 4,096` pairs across multi-contour, guest, gateway, unbound cooperative fallback, and multi-hop landlord inheritance confirming default deny, `message => observe`, observe-only `channels: []` + non-overlapping landlord, cooperative transitive inheritance refusal, cooperative shared-card refusal without `cooperative_shared = true` (including free-text substring exclusion), and max-density 64-seat compact `v3` publish/readback/reconcile/emergency-revoke under `262144 B`. |
| `CONF-001-04` | `CP-POL-004` | `decided` | Differential re-indexed noninterference under equal `PublicFacts_v3`: hidden non-ancestor insertions/deletions/mutations/revocations, `c -> s -> h -> r` hidden intermediate landlord assignment toggle preserving effective landlord (1-hop `source_seat` stays `None`), unused `[landlords]` edits, observe-only peer channel/`preferred` mutations, opposite-side guest gateway rebinding (`seat-a-gw < seat-guest < seat-z-gw`) with different internal gateway landlords/channels, and `policy_generation` bumps yield byte-identical `directory-view/v3` JSON and `guide_block`; failed compiles leave `current.json` untouched; rollback refuses `generation_rollback`; concurrent readers observe consistent `LOCK_SH` snapshots. |
| `CONF-001-05` | `CP-POL-005` | `decided` | `revoke` updates `revocations.json` (respecting `253952 B` compile cap and `8192 B` emergency headroom), writes `directory-revoked/v1` tombstone, clears the full supervisor tuple (`supervisor`, `supervisor_preferred_channel`, `supervisor_channels`, `supervisor_landlord`), scrubs revoked `source_seat` to `None`, retains surviving accountable landlord cards, revalidates via `verify_directory_view`, preserves legacy `v1`/`v2` format on pre-migration stores, enforces fail-closed `.view.pending` + view-first/marker-last stale removal, and enforces epoch-bound `[[reinstatements]]` continuity across topology changes and `v1`/`v2`->`v3` upgrades. |

## 3. Verdict Semantics & Matrix Oracle
All tests run in isolated `0o700` temporary directories using strictly neutral synthetic IDs (`seat-00`..`seat-63`, `owner-alice`, `.example`/`.invalid` domains).

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
rust-test --project . --remote <build-host> prop
```

## 5. Security & Hygiene Invariants
Zero real fleet names, zero real personal contacts/PII, and zero residual uncommitted temp directories.

## 6. Conformance Matrix
Covers 100% of `CP-POL-001`–`CP-POL-005` with positive, negative, boundary, fault-injected, and property-based checks.

---

### CONF-002: Principal Binding, Spoofing Refusal, Descriptor Custody & Revocation Conformance Suite

- **Key:** `CONF-002` · **Type:** `conformance` · **State:** `accepted` · **Support:** `supported` · **Depth:** `5` · **Revision:** `r4` (`rev_p6v6tfmufwdmstkqotpzrs4t5q`)
- **Grounded On:** `SPEC-002`

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-002`) verifying `SPEC-002` (`CP-AUTH-001`–`CP-AUTH-004`): zero-weight ambient claims (env/CWD/args/attachment), real kernel `LOCAL_PEERCRED`/`SO_PEERCRED` UDS peer authentication, continuous descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) custody, execution-class isolation disclosure, symlink/path-traversal refusal, and immediate revocation enforcement.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_principal_custody.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** Root-privileged multi-UID OS user creation (actual multi-UID deployment acceptance remains an operator release gate).

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-002-01` | `CP-AUTH-001` | `decided` | Setting `CURATOR_PULSE_AGENT`, `A2A_AGENT`, changing CWD, or spoofing seat names in attachment JSON MUST NOT change resolved seat; no authoritative `--caller-uid` override exists on agent/delivery commands. |
| `CONF-002-02` | `CP-AUTH-002` | `decided` | Real Unix domain socketpair `LOCAL_PEERCRED`/`SO_PEERCRED` extracts exact kernel `geteuid()`; `openat` + `O_NOFOLLOW` + `fstat` refuses intermediate symlinks, final symlinks, group/world-writable files/dirs, and `>256 KiB` payloads. |
| `CONF-002-03` | `CP-AUTH-003` | `decided` | `same_uid_lead` discloses `adversarial_isolation: false` and refuses restricted cross-contour delivery (`isolation_required`); duplicate UID for `isolated_worker`/`guest` refuses `caller_ambiguous`; unmapped UID refuses `caller_unknown`. |
| `CONF-002-04` | `CP-AUTH-004` | `decided` | `../`, `/`, `\`, NUL, and symlink targets refuse before open; per-principal view dir contains zero sibling filenames or global manifests; `directory-revoked/v1` tombstones and `revocations.json` entries refuse `revoked`. |

## 3. Verdict Semantics
Every negative CLI security vector asserts exact exit code (`1` or `2`), exact stderr `ERR <code>`, and empty stdout (`0` bytes).

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Exercises real kernel Unix sockets and real filesystem symlinks/permissions inside isolated `0o700` scratch directories.

## 6. Conformance Matrix
Covers 100% of `CP-AUTH-001`–`CP-AUTH-004`.

---

### CONF-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025 & CLI Conformance Suite

- **Key:** `CONF-003` · **Type:** `conformance` · **State:** `accepted` · **Support:** `supported` · **Depth:** `6` · **Revision:** `r5` (`rev_xnoj57jh3fyfppvx33mgxjm4ha`)
- **Grounded On:** `SPEC-003`

# CONF-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025 & CLI Conformance Suite

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-003`) verifying `SPEC-003` (`CP-VIEW-001`–`CP-VIEW-004`): closed canonical-compact `directory-view/v3` schema with required-nullable key enforcement and strict `v1`/`v2`/`v3` triple-reader compatibility, explicit `preferred` channel markers and `preferred_channel` summaries, human landlord projection and 1-hop provenance wire checks, `SPEC-025` `attachment-provider/v1` (`env: {}`) non-echoing diagnostics over both `params.view` and `params.store`, Lean-verified `guide_block` (`<= 798 B <= 1024 B`, `0` subprocesses), and standalone CLI (`whoami`, `peers`, `route`, `landlord`, `guide`, `simulate-route`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_directory_cli.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** External session host rendering internals and external transport delivery daemons.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-003-01` | `CP-VIEW-001` | `decided` | Strict `v1`/`v2`/`v3` schema fixtures: omitting ANY required-nullable key on `v3` (`supervisor`, `supervisor_preferred_channel`, `supervisor_landlord`, `gateway`, `role`, `source_seat`, `preferred_channel`) vs explicit `null`, duplicate/unknown/mixed-version keys, `preferred` count != 1, `preferred_channel` mismatch, invalid 1-hop `source_seat` or inherited-vs-supervisor card mismatch, cooperative `v3` guest, and malformed non-preferred endpoints all refuse `view_invalid`. |
| `CONF-003-02` | `CP-VIEW-002` | `decided` | `attach-provider` validates `v1`/`v2`/`v3` across both `params.view` and `params.store`, rejects malformed non-preferred endpoints, inconsistent landlord cards, and missing nullable keys with `custody_failed` without echoing any channel/landlord strings in diagnostics, maintains `env: {}` and `ingress: false`, and handles `op == "check"` with `seat == "check"`. |
| `CONF-003-03` | `CP-VIEW-003` | `decided` | Prompt-injection corpus refused across labels, channels, landlord `display_name`/`role`, and all 5 contact kinds; `v3` `guide_block` includes `Landlord    <id> (<primary_contact>)\n` strictly `<= 798 B <= 1024 B` (guest `<= 384 B`), `<= 6` peers, `0` subprocesses, `0` network calls; tampered `guide_block` refused (`view_invalid`); legacy `v1`/`v2` `guide_block` verified cleanly via `render_guide_block`. |
| `CONF-003-04` | `CP-VIEW-004` | `decided` | Real binary E2E golden tests covering `whoami`, `peers` (7-col TSV with `*<kind>:<target>` & `<id>:<kind>:<target>` + JSON), `route <target>` (4-col TSV + JSON with `preferred_channel`, `channels`, `landlord`; `gateway_only` has `landlord: null`), `landlord <target>` (self, supervisor, messageable & observe-only peer, hidden/nonexistent/revoked/guest-gateway/legacy `v1`/`v2` all returning uniform `ERR access_denied`), `guide`, `simulate-route`, `--help`, `--version`. |

## 3. Verdict Semantics
Validates both library functions and compiled `curator-pulse` binary subprocess invocations across `v1`, `v2`, and `v3`.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Verifies zero forbidden `CURATOR_*` env emissions, zero channel/landlord leakage in attachment diagnostics, zero existence oracles on `landlord <target>`, and tampered view refusal.

## 6. Conformance Matrix
Covers 100% of `CP-VIEW-001`–`CP-VIEW-004`.

---

### CONF-004: Delivery Auth Seam, Ack-Only Contract, 25ms Monotonic Readiness & Perf Budget Suite

- **Key:** `CONF-004` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Depth:** `7` · **Revision:** `r5` (`rev_fbizslhqj4yiwuf62zg3hteq3q`)
- **Grounded On:** `SPEC-004`

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-004`) verifying `SPEC-004` (`CP-DELIV-001`–`CP-DELIV-004`): kernel-authenticated Host delivery authorization (`delivery-auth/v1`), acknowledgement-only cross-contour receipts (`delivery-ack/v1`), single-deadline `25 ms` advisory readiness (`readiness-probe/v1`) with `unknown` fallback and zero seat injection, and empirical release performance/RSS budgets.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_delivery_readiness.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** Live production Host daemon socket mutation.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-004-01` | `CP-DELIV-001` | `decided` | Kernel-authenticated `authorize_delivery_for_peer` evaluates live owner policy + `revocations.json`, permits granted supervisor/peer/gateway routes, and refuses revoked/hidden/ungranted/`same_uid_lead` restricted requests with closed `refusal_code`. |
| `CONF-004-02` | `CP-DELIV-002` | `decided` | `delivery-ack/v1` accepts valid `accepted` (with `correlation_id`, `refusal_code: null`) and `refused` (with `correlation_id: null`, closed `refusal_code`), rejects `accepted` without `correlation_id`, rejects arbitrary `refusal_code`, rejects any snapshot/records/hooks/goals field, and rejects `>4096` byte payloads. |
| `CONF-004-03` | `CP-DELIV-003` | `decided` | Stalled local Unix listener (sleeping 200 ms), missing socket, oversized frame (`>4096` B), malformed JSON, and extra unlisted seat keys all honor the single monotonic `25 ms` deadline, return `readiness: "unknown"` (or ignore unlisted keys), and never alter `peers` or routes. |
| `CONF-004-04` | `CP-DELIV-004` | `decided` | Empirical budgets verified on release build: incremental Host guide load+verify+render `p95 <= 5 ms`, cold CLI `p95 <= 50 ms`, 64-seat projection generation `p95 <= 10 ms`, guide `<= 1024 B` & `<= 6` peers, peak RSS `<= 16 MiB`, `0` guide subprocesses/network calls. |

## 3. Verdict Semantics
Combines deterministic integration tests (`conf_delivery_readiness.rs`) with a dedicated release benchmark (`benches/pulse_perf.rs`) executed on `<build-host>`.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Tests stalled and adversarial readiness sockets using local ephemeral `0o700` Unix sockets only.

## 6. Conformance Matrix
Covers 100% of `CP-DELIV-001`–`CP-DELIV-004`.

---


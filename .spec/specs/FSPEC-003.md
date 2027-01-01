# FSPEC-003: Pure Core Directed Routing, Guest Isolation, Local Refinement & Safe Landlord Guide Rendering

<!-- spec-sync: key=FSPEC-003 type=fspec state=accepted rev_no=2 rev_id=rev_rz5s25au7ulmqhryfypvkj5qji -->

> **Key:** `FSPEC-003` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r2` (`rev_rz5s25au7ulmqhryfypvkj5qji`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md)
> **Supports:** [PROOF-001](./PROOF-001.md), [SPEC-001](./SPEC-001.md), [SPEC-003](./SPEC-003.md), [SPEC-004](./SPEC-004.md)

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

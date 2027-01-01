# FSPEC-002: Pure Core Supervision Acyclicity, Escalation Termination & Hierarchical Landlord Accountability

<!-- spec-sync: key=FSPEC-002 type=fspec state=accepted rev_no=2 rev_id=rev_g7yvybesq2ps2es4qzjgyyypry -->

> **Key:** `FSPEC-002` · **Type:** `fspec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r2` (`rev_g7yvybesq2ps2es4qzjgyyypry`)
> **Grounded On:** [AXIOM-001](./AXIOM-001.md)
> **Supports:** [FSPEC-003](./FSPEC-003.md), [PROOF-001](./PROOF-001.md), [SPEC-001](./SPEC-001.md)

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

# SPEC-001: Topology Input, Owner-Held TOML Policy, Immutable Generation Publication & Immediate Revocation

<!-- spec-sync: key=SPEC-001 type=spec state=accepted rev_no=1 rev_id=rev_flpn7dc2nwdei235losiu4jbsy -->

> **Key:** `SPEC-001` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r1` (`rev_flpn7dc2nwdei235losiu4jbsy`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md), [FSPEC-003](./FSPEC-003.md)
> **Supports:** [CONF-001](./CONF-001.md), [SPEC-002](./SPEC-002.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-001`) defines the minimal owner-side topology export (`topology-export/v1`), private owner-held TOML policy (`pulse-policy/v1`), descriptor-anchored custody, validation over `pulse-core`, immutable generation-directory atomic publication (`curator-pulse compile`), and immediate authoritative revocation (`curator-pulse revoke`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Minimal `topology-export/v1` JSON schema (seat IDs, optional direct supervisor, closed seat class — zero workspace paths, zero legacy product-card fields).
- Private `pulse-policy/v1` TOML schema (`deny_unknown_fields`, max `256 KiB`, owner-only regular file, descriptor-anchored custody).
- Canonical lexicographic seat-ID index assignment into `pulse_core::PolicyGraph`, validated via `pulse_core::supervision::{validate_supervision, validate_policy, escalation_chain}` and `pulse_core::render::validate_label`.
- Immutable generation-directory publication (`<store>/generations/gen-<NNNNNNNN>/`) switched atomically by a single owner-only pointer (`<store>/current.json`) rejecting generation rollback (`new_gen <= prior_gen`), plus an independent authoritative revocation ledger (`<store>/revocations.json`) that takes effect immediately even when replacement policy is not yet valid/published.
- Per-principal read-only export (`<store>/principals/<seat>/view.json`) containing ZERO global `policy_generation`, ZERO sibling filenames, and ZERO hidden seat IDs.

### Non-Goals & Out-of-Scope Boundaries
- **External Environment Manager (Out of Scope):** Authoritative for seat membership and direct supervisor topology; emits `topology-export/v1`.
- **Retired Legacy Cards:** `product-card/v3|v4|v5`, `company-card/v1`, converters, and public-key decoders are permanently excluded.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-POL-001` | `decided` | `topology-export/v1` MUST enforce `deny_unknown_fields`, require `schema == "topology-export/v1"`, `1 <= seats.len() <= 64`, unique seat IDs passing `pulse_core::render::validate_label`, closed `class` in `{"operator", "lead", "worker", "guest", "gateway"}`, optional `supervisor` referencing a declared seat ID, and MUST be read through descriptor-anchored `O_NOFOLLOW` custody with bounded read `<= 262144 + 1` bytes (`topology_invalid` / `input_too_large` / `input_custody`). |
| `CP-POL-002` | `decided` | `pulse-policy/v1` TOML MUST enforce `deny_unknown_fields`, require `schema == "pulse-policy/v1"`, `policy_generation >= 1`, descriptor-anchored `O_NOFOLLOW` `0o600` regular-file custody bounded at `<= 262144` bytes, validate every contour/domain/tool/gateway-alias/seat identifier via `pulse_core::render::validate_label`, deduplicate & lexicographically sort per-seat `domains` (`<= 8`) and `tools` (`<= 8`), enforce class/execution_class consistency (`guest <-> guest`, `operator <-> owner`), and reject undeclared seat references (`policy_invalid`). |
| `CP-POL-003` | `decided` | Policy compilation MUST be strictly default-deny: contours, domains, and tools MUST NEVER synthesize implicit grants. Every directed grant MUST appear explicitly in `[[grants]]` (rejecting duplicate `(from, to)` pairs; `[[grants]]` MUST include the exact observe+message grant for each active non-root non-guest's supervisor and each active guest's designated gateway, and zero additional grants for guests). Compiled `PolicyGraph` MUST pass `pulse_core::supervision::validate_supervision`, `pulse_core::supervision::validate_policy`, and `pulse_core::supervision::escalation_chain` for all active seats before any publication occurs. |
| `CP-POL-004` | `decided` | `curator-pulse compile` MUST stage an entire immutable generation directory `<store>/generations/gen-<NNNNNNNN>.tmp.<pid>/` (`seats/<seat>.json`, owner-only `meta.json`), `fsync` every file and directory, rename into `<store>/generations/gen-<NNNNNNNN>/`, verify monotonic `policy_generation > prior_active_generation` (refusing rollback with `generation_rollback`), atomically publish per-principal `<store>/principals/<seat>/view.json`, and atomically swap `<store>/current.json` (`temp + fsync + rename + dir fsync`). Any validation or I/O error MUST leave the prior committed generation and `current.json` completely untouched and clean up uncommitted `.tmp` staging. Public `<seat>.json` MUST omit global `policy_generation` and internal gateway seat IDs (for guests) so hidden-only edits yield byte-identical projections. |
| `CP-POL-005` | `decided` | `curator-pulse revoke --store <DIR> --seat <SEAT>` MUST immediately and atomically append `<SEAT>` to `<store>/revocations.json` AND replace `<store>/principals/<seat>/view.json` with a fail-closed `directory-revoked/v1` tombstone (`{"schema":"directory-revoked/v1","seat":"<SEAT>"}`), taking effect immediately even if a pending policy edit fails validation (e.g. revoking a supervisor before dependents are re-parented). Compiling a policy with `revoked` seats MUST omit revoked seats from all peers' views, write revoked tombstones for revoked seats, and delete removed seats from new generations (with stale/missing/mixed generation refusal). |

## 3. State Machine, Verdict Semantics & Data Model

### Normative Valid Positive Example (`topology-export/v1` + `pulse-policy/v1`)
```json
{
  "schema": "topology-export/v1",
  "generation": 1,
  "seats": [
    { "id": "seat-root", "class": "operator" },
    { "id": "seat-alpha", "supervisor": "seat-root", "class": "lead" },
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
contour-core = ["seat-root", "seat-alpha", "seat-gw"]
contour-guest = ["seat-guest"]

[domains]
seat-alpha = ["domain-core"]

[tools]
seat-alpha = ["tool-cli"]

[[grants]]
from = "seat-alpha"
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
seat = "seat-gw"
execution_class = "isolated_worker"

[[principals]]
uid = 504
seat = "seat-guest"
execution_class = "guest"
```

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Owner commands:
  - `curator-pulse compile --topology <PATH> --policy <PATH> --store <DIR>`
  - `curator-pulse revoke --store <DIR> --seat <SEAT>`
- Deterministic refusal codes (exit `1`, stderr `ERR <code>`, empty stdout):
  - `input_custody`, `input_too_large`, `topology_invalid`, `policy_invalid`, `duplicate_seat`, `duplicate_grant`, `unknown_seat_ref`, `seat_count_out_of_bounds`, `self_supervision`, `supervision_cycle`, `message_without_observe`, `guest_direct_grant_forbidden`, `supervisor_not_authorized`, `label_invalid`, `render_budget_exceeded`, `generation_rollback`, `atomic_publish_failed`.
- Usage errors exit `2` (`ERR usage`).

## 5. Honest Threat Model & Security Invariants

- **Bounded Parsing:** Bounded `.take(262144 + 1)` read after `openat(..., O_NOFOLLOW)` + `fstat` prevents oversized/TOCTOU TOML/JSON DoS.
- **Crash-Safe Atomic Generation Switch:** Readers consult strictly `current.json` -> immutable `generations/gen-<N>/` + `revocations.json`; crashes mid-compile leave only ignored `.tmp` directories and preserve the last consistent generation.
- **True End-to-End Noninterference:** Omitting global `policy_generation` and internal guest gateway IDs from public `directory-view/v1` guarantees that hidden-seat edits or gateway rebinding under the same alias leave unaffected seats' projection JSON byte-identical!

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-POL-001` | `CONF-001` | `cp_pol_001_topology_schema_bounds_and_hygiene` |
| `CP-POL-002` | `CONF-001` | `cp_pol_002_policy_toml_strict_parsing_and_custody` |
| `CP-POL-003` | `CONF-001` | `cp_pol_003_complete_64x64_matrix_and_default_deny` |
| `CP-POL-004` | `CONF-001` | `cp_pol_004_atomic_generation_publish_and_reindexed_noninterference` |
| `CP-POL-005` | `CONF-001` | `cp_pol_005_immediate_revocation_tombstone_and_rollback_refusal` |

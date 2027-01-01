<!-- spec-sync: key=SPEC-001 type=spec state=accepted rev_no=6 rev_id=rev_tb5kt53cg4ytlfco7m2dq66ogu -->

> **Key:** `SPEC-001` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r6` (`rev_tb5kt53cg4ytlfco7m2dq66ogu`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md), [FSPEC-003](./FSPEC-003.md)
> **Supports:** [CONF-001](./CONF-001.md), [SPEC-002](./SPEC-002.md)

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

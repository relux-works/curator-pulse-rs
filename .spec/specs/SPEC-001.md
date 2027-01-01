# SPEC-001: Topology Input, Owner-Held TOML Policy, Configurable Channels, Immutable Publication & Revocation

<!-- spec-sync: key=SPEC-001 type=spec state=accepted rev_no=5 rev_id=rev_aifzdm4h24ku5e57ohhyx4uvhq -->

> **Key:** `SPEC-001` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r5` (`rev_aifzdm4h24ku5e57ohhyx4uvhq`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md), [FSPEC-003](./FSPEC-003.md)
> **Supports:** [CONF-001](./CONF-001.md), [SPEC-002](./SPEC-002.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-001`) defines the minimal owner-side topology export (`topology-export/v1`), private owner-held TOML policy (`pulse-policy/v1`) including configurable bounded per-seat communication channels (`curator_host` | `matrix`) and epoch-bound reinstatements, descriptor-anchored custody, validation over `pulse-core`, immutable generation-directory atomic publication (`curator-pulse compile`), and immediate authoritative revocation (`curator-pulse revoke`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Minimal `topology-export/v1` JSON schema (seat IDs, optional direct supervisor, closed seat class — zero workspace paths, zero legacy card fields).
- Private `pulse-policy/v1` TOML schema (`deny_unknown_fields`, max `256 KiB`, owner-only regular file, descriptor-anchored custody), with optional additive `[channels]`, optional `[[gateways]].channels`, and optional epoch-bound `[[reinstatements]]`.
- Closed transport channel model (`kind in {"curator_host", "matrix"}`, `<= 4` ordered unique endpoints per seat, target `<= 128 B` ASCII, `curator_host` bound strictly to owning seat ID, public gateway channels strictly `matrix` disjoint from internal seat IDs and private Matrix endpoints).
- Canonical lexicographic seat-ID index assignment into `pulse_core::PolicyGraph`, validated via `pulse_core::supervision::{validate_supervision, validate_policy, escalation_chain}` and `pulse_core::render::validate_label`.
- Immutable generation-directory publication (`<store>/generations/gen-<NNNNNNNN>/`) switched atomically by a single owner-only pointer (`<store>/current.json`) rejecting generation rollback (`new_gen <= prior_gen`), plus an independent authoritative revocation ledger (`<store>/revocations.json`) preserving revocation continuity across ordinary policy recompilations unless explicitly reinstated against the live `revocation_epoch`.
- Per-principal read-only `directory-view/v2` export (`<store>/principals/<seat>/view.json`) containing ZERO global `policy_generation`, ZERO sibling filenames, ZERO hidden seat IDs, and ZERO internal gateway seat IDs or internal gateway channels.

### Non-Goals & Out-of-Scope Boundaries
- **External Environment Manager (Out of Scope):** Authoritative for seat membership and direct supervisor topology; emits `topology-export/v1`.
- **Transport Execution (Out of Scope):** Channels are purely descriptive routing metadata conferring zero additional observe, message, delivery, or readiness privileges. Pulse performs zero Matrix network calls, DNS lookups, credential lookups, or subprocess spawns.
- **Retired Legacy Cards:** Legacy multi-version YAML card formats, converters, and public-key decoders are permanently excluded.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-POL-001` | `decided` | `topology-export/v1` MUST enforce `deny_unknown_fields`, require `schema == "topology-export/v1"`, `1 <= seats.len() <= 64`, unique seat IDs passing `pulse_core::render::validate_label`, closed `class` in `{"operator", "lead", "worker", "guest", "gateway"}`, optional `supervisor` referencing a declared seat ID, and MUST be read through descriptor-anchored `O_NOFOLLOW` custody with bounded read `<= 262144 + 1` bytes (`topology_invalid` / `input_too_large` / `input_custody`). |
| `CP-POL-002` | `decided` | `pulse-policy/v1` TOML MUST enforce `deny_unknown_fields`, require `schema == "pulse-policy/v1"`, `policy_generation >= 1`, descriptor-anchored `O_NOFOLLOW` `0o600` regular-file custody bounded at `<= 262144` bytes, validate every contour/domain/tool/gateway-alias/seat identifier via `pulse_core::render::validate_label`, deduplicate & lexicographically sort per-seat `domains` (`<= 8`) and `tools` (`<= 8`), enforce class/execution_class consistency (`guest <-> guest`, `operator <-> owner`), and reject undeclared seat references (`unknown_seat_ref`), with the sole ledger-reference exception that `[[reinstatements]]` entries MAY name valid seat labels currently absent from `topology` so persistent revocations in `revocations.json` can be cleared against the live `revocation_epoch` under `.store.lock` (compile refuses any reinstatement seat absent from live `revocations.json` with `policy_invalid`; offline `simulate-route` validates label/duplicate/revoked-conflict hygiene without store state). Optional `[channels]` maps declared seat IDs to ordered priority lists (`1..=4` endpoints, rejecting explicit empty `[]`, `> 4`, or duplicate `(kind, target)` with `policy_invalid`; omitted seat defaults cleanly to `[curator_host(seat_id)]`). Each `ChannelEndpoint` enforces closed `kind in {"curator_host", "matrix"}` and strict ASCII target `<= 128 B`: `curator_host` MUST pass `validate_label` AND equal the owning `seat_id` (`policy_invalid`); `matrix` MUST match MXID `@[a-z0-9][a-z0-9._=-]{0,63}:<fqdn>[:port]` or Room ID `![A-Za-z0-9][A-Za-z0-9._-]{0,63}:<fqdn>[:port]` with no `..`, control chars, whitespace, URL delimiters, or numeric IPv4 TLD (final DNS label starts with `[a-z]`, port `1..=65535` without leading zero). Optional `[[gateways]].channels` (`0..=4`, default `[]`) MUST contain strictly `matrix` endpoints whose ASCII-lowercased full target contains NO internal non-guest seat ID substring (covering both localpart and DNS name) and is disjoint from every internal non-guest seat Matrix endpoint (`policy_invalid`, atomic global refusal). |
| `CP-POL-003` | `decided` | Policy compilation MUST be strictly default-deny: contours, domains, tools, and channels MUST NEVER synthesize implicit grants. Every directed grant MUST appear explicitly in `[[grants]]` (rejecting duplicate `(from, to)` pairs; `[[grants]]` MUST include the exact observe+message grant for each active non-root non-guest supervisor and each active guest designated gateway, and zero additional grants for guests). Cooperative seats (both explicit `same_uid_lead` and unbound non-operator non-guest fallback seats classified as `same_uid_cooperative`) MUST withhold restricted cross-contour, OS-isolated, guest, and gateway targets from compiled grants and projections. Compiled `PolicyGraph` MUST pass `pulse_core::supervision::validate_supervision`, `pulse_core::supervision::validate_policy`, and `pulse_core::supervision::escalation_chain` for all active seats before any publication occurs. |
| `CP-POL-004` | `decided` | `curator-pulse compile` MUST stage an entire immutable generation directory `<store>/generations/gen-<NNNNNNNN>.tmp.<pid>/` (`seats/<seat>.json` as `directory-view/v2`, owner-only bitmask `meta.json` `<= 262144 B`, and `revocations.json`), `fsync` every file and directory, rename into `<store>/generations/gen-<NNNNNNNN>/`, verify monotonic `policy_generation > prior_active_generation` (refusing rollback with `generation_rollback`), commit `<store>/current.json` atomically under exclusive `.store.lock`, and atomically replace `<store>/revocations.json` and per-principal `<store>/principals/<seat>/view.json`. Mode A store readers acquire shared `.store.lock` (`LOCK_SH`) for torn-free snapshots. Any pre-commit validation or I/O error MUST leave the prior committed generation and `current.json` completely untouched and discard uncommitted `.tmp` staging. Serialized noninterference MUST hold over admitted same-version projections with identical public facts and ordered visible channel lists: hidden seat insertion/deletion/channel mutation/revocation, observe-only peer channel mutation, `policy_generation` bumps, and guest gateway rebinding on either lexical side of the guest under identical public alias and public gateway channels MUST yield byte-identical `seats/<seat>.json` and `principals/<seat>/view.json`. |
| `CP-POL-005` | `decided` | `curator-pulse revoke --store <DIR> --seat <SEAT>` MUST immediately and atomically append `<SEAT>` to `<store>/revocations.json` (advancing `revocation_epoch`), replace `<store>/principals/<seat>/view.json` with a fail-closed `directory-revoked/v1` tombstone (`{"schema":"directory-revoked/v1","seat":"<SEAT>"}`), and scrub the revoked seat (and its supervisor/peer/gateway channels) from every active managed peer export while preserving legacy `v1` format on pre-migration stores and reapplying cooperative withholding. Compiling a replacement policy MUST preserve all outstanding live revocations in `revocations.json` independently of topology membership unless an explicit epoch-bound `[[reinstatements]]` entry (`{ seat, expected_revocation_epoch }`) matches the live `revocation_epoch` under `.store.lock` (refusing omitted live revocations, unrevoked reinstatement targets, or stale/reused reinstatement epochs with `policy_invalid`), MUST enforce the serialized revocation-ledger size bound with reserved headroom (`8192` bytes below `262144` bytes) so emergency `revoke` operations cannot exceed the reader cap (`input_too_large`), and MUST durably mark affected/removed managed exports fail-closed before commit and remove stale views durably before clearing markers. Missing `revocations.json` or missing `current.json` with existing finalized history MUST fail closed (`input_custody`) without deleting history. |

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

[channels]
seat-root = [
  { kind = "curator_host", target = "seat-root" },
  { kind = "matrix", target = "@seat-root:fleet.example" },
]
seat-remote = [
  { kind = "matrix", target = "!remote-room:fleet.example" },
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
  { kind = "matrix", target = "!public-lobby:gateway.example" },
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
  - `input_custody`, `input_too_large`, `topology_invalid`, `policy_invalid`, `duplicate_seat`, `duplicate_grant`, `unknown_seat_ref`, `seat_count_out_of_bounds`, `self_supervision`, `supervision_cycle`, `message_without_observe`, `guest_direct_grant_forbidden`, `supervisor_not_authorized`, `label_invalid`, `render_budget_exceeded`, `generation_rollback`, `atomic_publish_failed`.
- Usage errors exit `2` (`ERR usage`).

## 5. Honest Threat Model & Security Invariants

- **Bounded Parsing & Approved Public Channel Metadata:** Bounded `.take(262144 + 1)` read after `openat(..., O_NOFOLLOW)` + `fstat` prevents oversized/TOCTOU TOML/JSON DoS. Strict channel grammar prevents control-char/ANSI/newline prompt injection, traversal, and URL credentials; operators remain responsible for keeping Matrix targets strictly public routing metadata (zero embedded secrets).
- **Exact Host Identity Binding & Public/Private Matrix Disjointness:** Requiring `curator_host.target == owning_seat_id` eliminates alias spoofing, hidden-seat leakage, and stale references after revocation. Full-target ASCII-folded substring exclusion and private-endpoint disjointness prevent internal seat disclosure to guests.
- **Epoch-Bound Revocation Continuity:** Binding `[[reinstatements]]` to `expected_revocation_epoch` under `.store.lock` prevents accidental un-revocation during ordinary channel migrations or stale reinstatement replay.
- **True End-to-End Shell Noninterference:** Omitting global `policy_generation` and internal guest gateway identities/channels from `directory-view/v2` guarantees that hidden-seat edits, hidden/observe-only channel changes, or gateway rebinding on either lexical side of a guest leave unaffected seats byte-identical.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-POL-001` | `CONF-001` | `cp_pol_001_topology_schema_bounds_and_hygiene` |
| `CP-POL-002` | `CONF-001` | `cp_pol_002_policy_toml_strict_parsing_and_custody` |
| `CP-POL-003` | `CONF-001` | `cp_pol_003_complete_64x64_matrix_and_default_deny` |
| `CP-POL-004` | `CONF-001` | `cp_pol_004_atomic_generation_publish_and_reindexed_noninterference` |
| `CP-POL-005` | `CONF-001` | `cp_pol_005_immediate_revocation_tombstone_and_rollback_refusal` |

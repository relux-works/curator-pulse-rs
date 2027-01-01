# SPEC-003: directory-view/v2 (v1 Dual-Reader), Channel Projection, SPEC-025 Integration, Guide & CLI

<!-- spec-sync: key=SPEC-003 type=spec state=accepted rev_no=4 rev_id=rev_u5xdkzpea7cka75ow7vvk7was4 -->

> **Key:** `SPEC-003` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r4` (`rev_u5xdkzpea7cka75ow7vvk7was4`)
> **Grounded On:** [FSPEC-003](./FSPEC-003.md), [SPEC-002](./SPEC-002.md)
> **Supports:** [CONF-003](./CONF-003.md), [SPEC-004](./SPEC-004.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-003`) defines the closed noninterfering `directory-view/v2` projection schema (with strict dual-reader `directory-view/v1` backward compatibility), configurable per-seat communication channel projection (`curator_host` | `matrix`), optional `SPEC-025` `attachment-provider/v1` (`slot=directory`, `provider=curator-pulse`, `env: {}`) integration, canonical Lean-verified Host guide rendering, and the standalone `curator-pulse` CLI (`whoami`, `peers`, `route <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Closed, noninterfering `directory-view/v2` JSON document (`deny_unknown_fields`, mandatory channel arrays, ZERO global `policy_generation`, ZERO hidden seats, ZERO internal guest gateway seat IDs or internal gateway channels), plus strict legacy `directory-view/v1` decoding for reader-first migration and emergency revocation on existing stores.
- Exact `SPEC-025` `attachment-provider/v1` parity (`curator-pulse attach-provider`): all 8 `AttachmentRequest` fields, strictly closed 7-field `AttachmentResponse` with **`env: {}`**, stdout `<= 65536` bytes, non-empty diagnostic `code`/`message` containing ZERO channel endpoint strings, mandatory `error` on `status == "unavailable"`, valid-reply exit `0`, and unbound health check (`op == "check"`, placeholder `seat == "check"`).
- Unchanged canonical guide rendering (`curator-pulse guide`) backed strictly by Lean-verified `pulse_core::render::render_guide_block` (`<= 590` bytes, `<= 6` peers, `0` subprocesses, `0` network calls), identical across `v1`/`v2`, CLI, and Host consumers.
- Standalone CLI (`whoami`, `peers`, `route <target>`, `guide`) calling `pulse_core::routing::check_local_route`, `pulse_core::render::validate_label`, and `pulse_core::render::render_guide_block` on every read, surfacing ordered transport channels in `whoami`, `peers`, `route`, and `simulate-route`.

### Non-Goals & Out-of-Scope Boundaries
- **External Supervised Session Host (Out of Scope):** Consumes `directory-view/v2` or `guide` locally and enforces delivery independently (`SPEC-004`).
- **External Transport Clients (Out of Scope):** Agents invoke an external session host or Matrix client using projected channels; Pulse performs zero network or messaging calls.
- **External Environment Manager (Out of Scope):** Registers `/attachments/directory` per `SPEC-025` and enforces the S4 env denylist.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-VIEW-001` | `decided` | **`directory-view/v2` Closed Noninterfering Schema & Strict Dual-Reader `v1` Compatibility:** Newly compiled per-seat projections MUST serialize with `deny_unknown_fields` as `schema = "directory-view/v2"` containing strictly `schema`, `caller` (`seat`, `class`, `trust_boundary`, `adversarial_isolation`), `supervisor` (`Option<String>`, ALWAYS `null` for guests), `supervisor_channels` (`Vec<ChannelEndpoint>`, mandatory: `1..=4` when `supervisor` is `Some`, strictly `[]` when `supervisor` is `None` or caller is guest; any `curator_host` target MUST equal `supervisor`), `gateway` (`Option<{alias, route_mode, channels}>`, present ONLY for guests; `alias` is the public gateway alias, `channels` is `0..=4` strictly `matrix` endpoints sourced solely from `GatewayBinding.channels`, NEVER the internal gateway seat ID or internal channels), `peers` (canonical ascending `seat` order, strictly `peer_mask` seats excluding self and supervisor, empty `[]` for guests; each peer has `seat`, sorted unique `domains`, sorted unique `tools`, `can_message`, `readiness`, and mandatory `channels` preserving priority order: `1..=4` when `can_message == true` with any `curator_host` target == `peer.seat`, strictly `[]` when `can_message == false`), `visible_peer_count` (`== peers.len()`), `guide_peers_truncated` (`== peers.len() > 6`), and `guide_block`. Readers MUST dispatch strictly on `schema`: accepting closed `directory-view/v1` (zero channel fields, mapped in memory with empty channel arrays) AND closed `directory-view/v2` (mandatory channel arrays), rejecting mixed-version payloads, unknown fields, `policy_generation`, or invalid channel cardinality/grammar with `view_invalid`. Serialized noninterference MUST hold over admitted same-version projections with identical public facts and ordered visible channel lists. |
| `CP-VIEW-002` | `decided` | **Strict `SPEC-025` `slot=directory` Attachment Provider (`env: {}`):** `curator-pulse attach-provider` MUST parse all 8 closed fields of `AttachmentRequest` (`protocol`, `op`, `slot`, `seat`, `profile`, `workspace`, `session_dir`, `params`) with `deny_unknown_fields`, require `protocol == "attachment-provider/v1"`, `slot == "directory"`, and `op in {"prepare", "check"}`, validate referenced `v1`/`v2` view files or store views (rejecting malformed channels with `custody_failed` without echoing endpoint data in diagnostics), emit strictly closed 7-field `AttachmentResponse` (`protocol`, `provider: "curator-pulse"`, `status: "ok"|"degraded"|"unavailable"`, `env: {}` ALWAYS empty so S4 `CURATOR_*` denylist is never tripped, `warnings`, `error`, `ingress: false`) capped at `<= 65536` bytes on stdout with exit `0` for valid protocol replies, require non-empty `code` and `message` on every `AttachmentDiagnostic` and `error: Some(...)` whenever `status == "unavailable"`. For `op == "check"` with placeholder `seat == "check"`, return `status: "ok"` (binary/provider health only) without asserting seat authorization. |
| `CP-VIEW-003` | `decided` | **Canonical Lean-Verified Guide Rendering (`guide`):** `curator-pulse guide --view <PATH>` (or `--store <DIR>`) MUST load the `v1` or `v2` view via descriptor-anchored custody (`SPEC-002`), validate every label via `pulse_core::render::validate_label`, re-render strictly via Lean-verified `pulse_core::render::render_guide_block`, refuse tampered/mismatched `guide_block` (`view_invalid`), emit strictly `<= 1024` bytes (max `590` bytes) and `<= 6` peers, and perform `0` subprocess spawns and `0` network calls. Channel metadata MUST NOT alter `guide_block`. |
| `CP-VIEW-004` | `decided` | **Standalone CLI (`whoami`, `peers`, `route <target>`, `simulate-route`):** `curator-pulse` MUST expose `whoami`, `peers`, `route <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`, `--help`, and `--version`. `whoami`, `peers`, `route`, and `guide` MUST require an explicit `--view <PATH>` (or owner-store `--store <DIR>` under kernel UID lookup; zero ambient env seat spoofing!), validate `<target>` via `pulse_core::render::validate_label`, adjudicate `route <target>` strictly through `pulse_core::routing::check_local_route`, and surface ordered `channels` strictly from the verified caller projection (`supervisor_channels` for `ask_supervisor`, `peer.channels` for `ask_peer`, `gateway.channels` for `gateway_only`; shared identically with `simulate-route`, returning `channels: []` on refused simulation). Output contracts: `whoami --format json` includes `supervisor_channels` and `gateway.channels` (`text` appends `supervisor_channels:` / `gateway_channels:` when non-empty); `peers --format json` includes `channels` per peer (`text` emits 6 tab-separated columns `seat\tperm\treadiness\tdomains\ttools\tchannels` with `-` when empty — explicit breaking migration from 5 columns); `route --format json` includes `channels` (`text` emits `<mode>\t<kind>:<target>,...` when non-empty or `<mode>` when empty). Exit `0` on success (and for typed JSON protocol replies from `attach-provider` and `simulate-route`), `1` on refusal (`ERR <code>` on stderr, empty stdout), `2` on usage error. |

## 3. State Machine, Verdict Semantics & Data Model

### `directory-view/v2` Example (Non-Guest Lead — Dual-Channel Supervisor, Remote Peer, Observe-Only Peer)
```json
{
  "schema": "directory-view/v2",
  "caller": {
    "seat": "seat-alpha",
    "class": "lead",
    "trust_boundary": "os_uid_isolated",
    "adversarial_isolation": true
  },
  "supervisor": "seat-root",
  "supervisor_channels": [
    { "kind": "curator_host", "target": "seat-root" },
    { "kind": "matrix", "target": "@seat-root:fleet.example" }
  ],
  "gateway": null,
  "peers": [
    {
      "seat": "seat-obs",
      "domains": [],
      "tools": [],
      "can_message": false,
      "readiness": "unknown",
      "channels": []
    },
    {
      "seat": "seat-remote",
      "domains": ["domain-remote"],
      "tools": [],
      "can_message": true,
      "readiness": "unknown",
      "channels": [
        { "kind": "matrix", "target": "!remote-room:fleet.example" }
      ]
    }
  ],
  "visible_peer_count": 2,
  "guide_peers_truncated": false,
  "guide_block": "## Fleet Surroundings\nMe          seat-alpha\nSupervisor  seat-root\nPeers       seat-obs, seat-remote\n"
}
```

### `directory-view/v2` Example (OS-Isolated Guest — 0 Peers, Public Matrix Gateway Only)
```json
{
  "schema": "directory-view/v2",
  "caller": {
    "seat": "seat-guest",
    "class": "guest",
    "trust_boundary": "os_uid_guest",
    "adversarial_isolation": true
  },
  "supervisor": null,
  "supervisor_channels": [],
  "gateway": {
    "alias": "gw-public",
    "route_mode": "gateway_only",
    "channels": [
      { "kind": "matrix", "target": "!public-lobby:gateway.example" }
    ]
  },
  "peers": [],
  "visible_peer_count": 0,
  "guide_peers_truncated": false,
  "guide_block": "## Fleet Surroundings\nMe          seat-guest\nGateway     gw-public\n"
}
```

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- `attach-provider` closed diagnostic codes: `invalid_request`, `unsupported_slot`, `view_missing`, `view_revoked`, `custody_failed`, `principal_mismatch`.
- CLI flags:
  - `curator-pulse whoami (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]`
  - `curator-pulse peers (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]`
  - `curator-pulse route <TARGET> (--view PATH | --store DIR) [--format json|text]`
  - `curator-pulse guide (--view PATH | --store DIR)`
  - `curator-pulse compile --topology PATH --policy PATH --store DIR`
  - `curator-pulse revoke --store DIR --seat SEAT`
  - `curator-pulse attach-provider`
  - `curator-pulse simulate-route --topology PATH --policy PATH --caller SEAT --target SEAT` (non-authorizing owner diagnostic, outputs `"authoritative": false`)
  - `curator-pulse --help | --version`

## 5. Honest Threat Model & Security Invariants

- **Structural Validation vs Authenticity & Offline Copies:** `verify_directory_view` enforces structural integrity, strict channel grammar, exact Host identity binding, cardinality, and canonical `guide_block` equality, NOT cryptographic authentication of untrusted static files. Authoritative channel reads and immediate revocation require owner-controlled store custody (`--store` / Host Mode A) or managed exports under `<store>/principals/<seat>/view.json` regenerated by `compile`/`revoke`/`reconcile_store`; arbitrary copied offline `--view` files are not revoked instantaneously.
- **SPEC-025 S4 Compliance:** Returning `env: {}` from `attach-provider` prevents S4 `env_key_refused` rejections while keeping attachment lifecycle cleanly decoupled from authorization and leaking zero endpoint metadata in diagnostics.
- **Tamper Detection on Read:** Re-running `pulse_core::render::render_guide_block` and channel grammar/cardinality checks on every view load rejects tampered `guide_block` or forged channel entries (`view_invalid`).

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-VIEW-001` | `CONF-003` | `cp_view_001_directory_view_v1_closed_schema_and_guest_isolation` |
| `CP-VIEW-002` | `CONF-003` | `cp_view_002_spec025_attach_provider_slot_directory_parity` |
| `CP-VIEW-003` | `CONF-003` | `cp_view_003_guide_block_bounded_safe_and_zero_subprocesses` |
| `CP-VIEW-004` | `CONF-003` | `cp_view_004_cli_whoami_peers_route_and_tampered_view_refusal` |

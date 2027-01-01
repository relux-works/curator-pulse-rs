# SPEC-003: directory-view/v1, Strict SPEC-025 slot=directory Integration, Guide Rendering & Standalone CLI

<!-- spec-sync: key=SPEC-003 type=spec state=accepted rev_no=1 rev_id=rev_4imfak3cozxr63hpy7k66xmgeq -->

> **Key:** `SPEC-003` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r1` (`rev_4imfak3cozxr63hpy7k66xmgeq`)
> **Grounded On:** [FSPEC-003](./FSPEC-003.md), [SPEC-002](./SPEC-002.md)
> **Supports:** [CONF-003](./CONF-003.md), [SPEC-004](./SPEC-004.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-003`) defines the noninterfering `directory-view/v1` projection schema, optional `SPEC-025` `attachment-provider/v1` (`slot=directory`, `provider=curator-pulse`, `env: {}`) integration, fixed bounded Host guide rendering, and the standalone `curator-pulse` CLI (`whoami`, `peers`, `route <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Closed, noninterfering `directory-view/v1` JSON document (`deny_unknown_fields`, ZERO global `policy_generation`, ZERO hidden seats, ZERO internal guest gateway seat IDs).
- Exact `SPEC-025` `attachment-provider/v1` parity (`curator-pulse attach-provider`): all 8 `AttachmentRequest` fields, strictly closed 7-field `AttachmentResponse` with **`env: {}`** (never emitting forbidden `CURATOR_*` env keys under S4!), stdout `<= 65536` bytes, non-empty diagnostic `code`/`message`, mandatory `error` on `status == "unavailable"`, valid-reply exit `0`, and unbound health check (`op == "check"`, placeholder `seat == "check"`).
- Fixed canonical guide rendering (`curator-pulse guide`) backed directly by `pulse_core::render::render_guide_block` (`<= 1024` bytes, `<= 6` peers, `0` subprocesses, `0` network calls), identical across CLI and Host consumers.
- Standalone CLI (`whoami`, `peers`, `route <target>`, `guide`) calling `pulse_core::routing::check_local_route`, `pulse_core::render::validate_label`, and `pulse_core::render::render_guide_block` on every read.

### Non-Goals & Out-of-Scope Boundaries
- **External Supervised Session Host (Out of Scope):** Consumes `directory-view/v1` or `guide` locally and enforces delivery independently (`SPEC-004`).
- **External Environment Manager (Out of Scope):** Registers `/attachments/directory` per `SPEC-025` and enforces the S4 env denylist.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-VIEW-001` | `decided` | **`directory-view/v1` Closed Noninterfering Schema:** Every per-seat projection MUST serialize and validate with `deny_unknown_fields` as `schema = "directory-view/v1"` containing strictly `schema`, `caller` (`seat`, `class`, `trust_boundary`, `adversarial_isolation`), `supervisor` (`Option<String>`, ALWAYS `null` for guests), `gateway` (`Option<{alias, route_mode}>`, present ONLY for guests; `alias` is the public gateway alias, NEVER the internal gateway seat ID), `peers` (canonical ascending `seat` order, strictly `peer_mask` seats excluding self and supervisor, empty `[]` for guests; each peer has `seat`, sorted unique `domains`, sorted unique `tools`, `can_message`, `readiness`), `visible_peer_count` (`== peers.len()`), `guide_peers_truncated` (`== peers.len() > 6`), and `guide_block`. Global `policy_generation` MUST NOT appear in `directory-view/v1`. |
| `CP-VIEW-002` | `decided` | **Strict `SPEC-025` `slot=directory` Attachment Provider (`env: {}`):** `curator-pulse attach-provider` MUST parse all 8 closed fields of `AttachmentRequest` (`protocol`, `op`, `slot`, `seat`, `profile`, `workspace`, `session_dir`, `params`) with `deny_unknown_fields`, require `protocol == "attachment-provider/v1"`, `slot == "directory"`, and `op in {"prepare", "check"}`, emit strictly closed 7-field `AttachmentResponse` (`protocol`, `provider: "curator-pulse"`, `status: "ok"|"degraded"|"unavailable"`, `env: {}` ALWAYS empty so S4 `CURATOR_*` denylist is never tripped, `warnings`, `error`, `ingress: false`) capped at `<= 65536` bytes on stdout with exit `0` for valid protocol replies, require non-empty `code` and `message` on every `AttachmentDiagnostic` and `error: Some(...)` whenever `status == "unavailable"`. For `op == "check"` with placeholder `seat == "check"`, return `status: "ok"` (binary/provider health only) without asserting seat authorization. |
| `CP-VIEW-003` | `decided` | **Fixed Bounded Guide Rendering (`guide`):** `curator-pulse guide --view <PATH>` MUST load the view via descriptor-anchored custody (`SPEC-002`), validate every label via `pulse_core::render::validate_label`, re-render via `pulse_core::render::render_guide_block`, refuse tampered/mismatched `guide_block` (`view_invalid`), emit strictly `<= 1024` bytes and `<= 6` peers, and perform `0` subprocess spawns and `0` network calls. |
| `CP-VIEW-004` | `decided` | **Standalone CLI (`whoami`, `peers`, `route <target>`):** `curator-pulse` MUST expose `whoami`, `peers`, `route <target>`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`, `--help`, and `--version`. `whoami`, `peers`, `route`, and `guide` MUST require an explicit `--view <PATH>` (or owner-store `--store <DIR>` under kernel UID lookup; zero ambient env seat spoofing!), validate `<target>` via `pulse_core::render::validate_label`, adjudicate `route <target>` strictly through `pulse_core::routing::check_local_route` (returning `access_denied` for hidden/nonexistent targets, `route_denied` for observe-only targets, and exact `RouteMode` on permit), and exit `0` on success, `1` on CLI/custody/route refusal (`ERR <code>` on stderr, empty stdout), or `2` on usage error. `--help` and `--version` exit `0` without filesystem access. |

## 3. State Machine, Verdict Semantics & Data Model

### `directory-view/v1` Example (Non-Guest Lead — 1 Peer + 1 Supervisor)
```json
{
  "schema": "directory-view/v1",
  "caller": {
    "seat": "seat-alpha",
    "class": "lead",
    "trust_boundary": "os_uid_isolated",
    "adversarial_isolation": true
  },
  "supervisor": "seat-root",
  "gateway": null,
  "peers": [
    {
      "seat": "seat-beta",
      "domains": ["domain-core"],
      "tools": ["tool-cli"],
      "can_message": true,
      "readiness": "unknown"
    }
  ],
  "visible_peer_count": 1,
  "guide_peers_truncated": false,
  "guide_block": "## Fleet Surroundings\nMe          seat-alpha\nSupervisor  seat-root\nPeers       seat-beta\n"
}
```

### `directory-view/v1` Example (OS-Isolated Guest — 0 Peers, Gateway Alias Only)
```json
{
  "schema": "directory-view/v1",
  "caller": {
    "seat": "seat-guest",
    "class": "guest",
    "trust_boundary": "os_uid_guest",
    "adversarial_isolation": true
  },
  "supervisor": null,
  "gateway": {
    "alias": "gw-public",
    "route_mode": "gateway_only"
  },
  "peers": [],
  "visible_peer_count": 0,
  "guide_peers_truncated": false,
  "guide_block": "## Fleet Surroundings\nMe          seat-guest\nGateway     gw-public\n"
}
```

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- `attach-provider` closed diagnostic codes: `invalid_request`, `unsupported_slot`, `view_missing`, `view_revoked`, `custody_failed`.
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

- **SPEC-025 S4 Compliance:** Returning `env: {}` from `attach-provider` prevents S4 `env_key_refused` rejections while keeping attachment lifecycle cleanly decoupled from authorization.
- **Tamper Detection on Read:** Re-running `pulse_core::render::render_guide_block` on every view load guarantees that even a corrupted or tampered on-disk `guide_block` is caught (`view_invalid`) before reaching an agent prompt.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-VIEW-001` | `CONF-003` | `cp_view_001_directory_view_v1_closed_schema_and_guest_isolation` |
| `CP-VIEW-002` | `CONF-003` | `cp_view_002_spec025_attach_provider_slot_directory_parity` |
| `CP-VIEW-003` | `CONF-003` | `cp_view_003_guide_block_bounded_safe_and_zero_subprocesses` |
| `CP-VIEW-004` | `CONF-003` | `cp_view_004_cli_whoami_peers_route_and_tampered_view_refusal` |

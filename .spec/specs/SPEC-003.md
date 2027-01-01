<!-- spec-sync: key=SPEC-003 type=spec state=accepted rev_no=6 rev_id=rev_ooksrg7ouidzign2ps2dyo26g4 -->

> **Key:** `SPEC-003` · **Type:** `spec` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r6` (`rev_ooksrg7ouidzign2ps2dyo26g4`)
> **Grounded On:** [FSPEC-003](./FSPEC-003.md), [SPEC-002](./SPEC-002.md)
> **Supports:** [CONF-003](./CONF-003.md), [SPEC-004](./SPEC-004.md)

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

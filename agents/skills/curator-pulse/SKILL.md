---
name: curator-pulse
description: Query verified read-only fleet directory visibility, peer routes, preferred communication channels (`curator_host` | `matrix`), accountable human landlord contacts, and bounded surroundings using the `curator-pulse` RS CLI.
---

# Curator Pulse (`curator-pulse`)

`curator-pulse` is the formally verified, read-only directory visibility, routing policy, preferred transport-channel, and accountable human-landlord metadata CLI for multi-agent fleets (`directory-view/v3`, with strict triple-reader `directory-view/v1` and `directory-view/v2` compatibility). Visibility and messaging are **default deny**: hidden seats are indistinguishable from nonexistent seats.

## Agent Commands (Read-Only)

All agent commands require `--view <PATH>` or `--store <DIR>` (resolved strictly by kernel invoking UID). Ambient env vars (`CURATOR_PULSE_AGENT`, `A2A_AGENT`, `USER`) and CWD carry **zero authorization weight**.

- **Inspect your seat, accountable landlord, escalation target, and channels:**
  ```sh
  curator-pulse whoami (--view <VIEW_PATH> | --store <STORE_DIR>) [--format json|text]
  ```
  `json`: `caller`, `landlord`, `supervisor`, `supervisor_preferred_channel`, `supervisor_channels`, `supervisor_landlord`, `gateway` (public `preferred_channel` + `channels`, zero landlord field), `visible_peer_count`, `guide_peers_truncated`. `text`: labeled lines (`*` marks preferred channel).
- **List visible peers (ascending order), preferred channels, and human landlords:**
  ```sh
  curator-pulse peers (--view <VIEW_PATH> | --store <STORE_DIR>) [--format json|text] [--with-readiness --host-sock <HOST_SOCK>]
  ```
  - `json`: `preferred_channel` and `channels` on messageable peers (`null`/`[]` on observe-only & legacy `v1`; `null` preferred on `v2`), plus mandatory `landlord` on every visible `v3` peer (messageable and observe-only).
  - `text` (7-col TSV): `<seat>\t<message|observe>\t<readiness>\t<domains>\t<tools>\t<channels_or_dash>\t<landlord_or_dash>` (`*<kind>:<target>` on preferred; `<id>:<kind>:<target>` for landlord; `-` when absent).
  - `--with-readiness --host-sock <PATH>` probes a local Unix socket under one monotonic `25 ms` deadline, degrading to `unknown` without altering peers, routes, channels, or landlords.
- **Check directed route authorization, preferred/ordered channels, and target landlord:**
  ```sh
  curator-pulse route <TARGET> (--view <VIEW_PATH> | --store <STORE_DIR>) [--format json|text]
  ```
  - Returns `ask_supervisor`, `ask_peer`, or `gateway_only` with `preferred_channel`, `channels`, and `landlord` (`supervisor_landlord`, `peer.landlord`, or `null` for `gateway_only` / `v1` / `v2`).
  - `text` (always 4-col TSV): `<mode>\t<preferred_or_dash>\t<channels_or_dash>\t<landlord_or_dash>` (bare `<kind>:<target>` in preferred, `*<kind>:<target>` in channels, `<id>:<kind>:<target>` in landlord, `-` when absent).
  - Guests route exclusively via their public gateway alias (`gateway_only`) and never see internal gateway seat IDs, channels, or landlords.
- **Look up the accountable human landlord for a visible seat:**
  ```sh
  curator-pulse landlord <TARGET> (--view <VIEW_PATH> | --store <STORE_DIR>) [--format json|text]
  ```
  - Resolves strictly against your verified `v3` view for self, direct supervisor, or any visible peer (messageable or observe-only). `json`: `caller`, `target`, `landlord` (`id`, `display_name`, `role`, `preferred_channel`, `channels`, `inherited`, 1-hop `source_seat`). `text`: `seat`, `landlord_id`, `display_name`, optional `role`, `preferred_channel`, `channels`, `inherited`, optional `source_seat`.
  - Hidden, nonexistent, revoked, guest-gateway, and legacy `v1`/`v2` queries refuse uniformly with `ERR access_denied` (exit `1`, empty stdout — zero existence oracle).
- **Emit the Lean-verified fixed-template guide block:**
  ```sh
  curator-pulse guide (--view <VIEW_PATH> | --store <STORE_DIR>)
  ```
  `<= 798` B on `v3` (`<= 1024` B budget; guest `<= 384` B), `<= 6` peers, `0` subprocesses, `0` network calls. Inserts `Landlord    <id> (<preferred_channel.target>)` after `Me`; `v1`/`v2` verify via the pre-landlord template.

## Consuming Preferred Channels & Human Landlords

Channels (`curator_host` | `matrix`, `<= 4` unique endpoints, exact 1 `preferred: true` on `v3`) and human landlord contacts (`matrix` | `email` | `phone` | `handle` | `note`, `<= 4` unique contacts, exact 1 `preferred: true`) are descriptive metadata only; `curator-pulse` makes **zero** network calls or sends.

> **Authority Boundary (`CP-DELIV-001` / `CP-DELIV-002`):** `curator-pulse route` is **advisory local discovery** — NOT authoritative delivery authorization. The delivery contour (`curator-host` / `SPEC-004` `delivery-auth/v1`) independently enforces live kernel peer identity, active generation, and revocations. On any refusal (`route_denied`, `access_denied`, `revoked`, `isolation_required`, `delivery_rejected`), **STOP**: never retry via another transport or cached endpoint.

Start with `preferred_channel` (`*`) and try remaining `channels` only for transient transport outages:
1. **`curator_host` (`target` = owning seat ID):** `curator-host enqueue --execution <TARGET> --prompt "<message>" [--id <ID>]`
2. **`matrix` (`target` = MXID `@local:fqdn[:port]` or Room `!id:fqdn[:port]`):** `voxloom send <TARGET> "<message>" [--key <KEY>]`
3. **Human escalation (`landlord`):** `curator-pulse landlord <TARGET>` returns the accountable human owner and preferred contact (works for observe-only peers even when `route` returns `ERR route_denied`).

## Owner & Integration Commands

- **Compile (`topology-export/v1` + `0o600` `pulse-policy/v1` with `[landlords.<id>]`, `[seat_landlords]`, `[channels]` + `preferred`, `[[gateways]].channels`, mandatory `guest` principal bindings for active guests, epoch-bound `[[reinstatements]]`) into compact `directory-view/v3`:**
  ```sh
  curator-pulse compile --topology <TOPO_JSON> --policy <POLICY_TOML> --store <STORE_DIR>
  ```
- **Revoke an AI seat immediately** (advances `revocation_epoch`, writes `directory-revoked/v1` tombstone, clears revoked supervisor tuple including `supervisor_preferred_channel` and `supervisor_landlord`, scrubs revoked `source_seat` to `null`, retains surviving accountable landlords, preserves legacy `v1`/`v2` stores; human contact updates go through `compile`):
  ```sh
  curator-pulse revoke --store <STORE_DIR> --seat <SEAT_ID>
  ```
- **Route diagnostic (`"authoritative": false`, includes `preferred_channel`, `channels`, `landlord`):**
  ```sh
  curator-pulse simulate-route --topology <TOPO_JSON> --policy <POLICY_TOML> --caller <SEAT> --target <SEAT>
  ```
- **`SPEC-025` attachment provider (`slot=directory`, `env: {}`, `ingress: false`):**
  ```sh
  curator-pulse attach-provider < request.json
  ```
  Validates `v1`/`v2`/`v3` via `params.view` and `params.store`, mapping malformed endpoints, inconsistent landlords, and missing required-nullable keys to `custody_failed` with fixed non-echoing messages.

## Exit Codes & Trust Boundaries

- **`0`:** Success, or typed JSON reply from `attach-provider` / `simulate-route`. **`1`:** Refusal (`ERR <code>` on stderr, empty stdout: `access_denied`, `route_denied`, `revoked`, `view_invalid`, `input_custody`, `policy_invalid`, `landlord_missing`, `landlord_unknown`, `landlord_invalid`). **`2`:** `ERR usage`.
- **`os_uid_isolated` / `os_uid_guest` (`adversarial_isolation: true`):** 1:1 OS UIDs via `LOCAL_PEERCRED`/`SO_PEERCRED`; required for cross-contour access and all active `v3` guests.
- **`same_uid_cooperative` (`adversarial_isolation: false`):** Shares owner UID; restricted targets and unshared landlords withheld (explicit `cooperative_shared = true` required to share across boundaries).
- **Static-View Custody:** `verify_directory_view` verifies closed required-nullable fields, exact-1 preferred consistency, grammar, 1-hop provenance, and Lean-verified `guide_block` equality — not signatures on offline copies. Authoritative reads and instant revocation require `--store` or managed `<store>/principals/<seat>/view.json`.

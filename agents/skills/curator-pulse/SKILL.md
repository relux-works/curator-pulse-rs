---
name: curator-pulse
description: Query verified read-only fleet directory visibility, peer routes, per-seat communication channels (`curator_host` | `matrix`), and bounded surroundings using the `curator-pulse` RS CLI.
---

# Curator Pulse (`curator-pulse`)

`curator-pulse` is the formally verified, read-only directory visibility, routing policy, and transport-channel metadata CLI for multi-agent fleets (`directory-view/v2`, with strict dual-reader `directory-view/v1` compatibility). Visibility and messaging are strictly **default deny**: a seat only discovers and contacts explicitly granted targets, and hidden seats are indistinguishable from nonexistent seats.

## Agent Commands (Read-Only)

All agent commands require an explicit precomputed projection (`--view <PATH>`) or owner store (`--store <DIR>` resolved strictly by kernel invoking UID). Ambient environment variables (`CURATOR_PULSE_AGENT`, `A2A_AGENT`, `USER`) and working directory carry **zero authorization weight**.

- **Inspect your own seat, escalation target, and supervisor/gateway channels:**
  ```sh
  curator-pulse whoami --view <VIEW_PATH> [--format json|text]
  curator-pulse whoami --store <STORE_DIR> [--format json|text]
  ```
  - `--format json`: emits `caller`, `supervisor`, `supervisor_channels`, `gateway` (including public `gateway.channels` for guests), `visible_peer_count`, and `guide_peers_truncated`.
  - `--format text`: appends `supervisor_channels: <kind>:<target>,...` and `gateway_channels: <kind>:<target>,...` when non-empty.
- **List authorized visible peers (canonical ascending order) and their ordered channels:**
  ```sh
  curator-pulse peers --view <VIEW_PATH> [--format json|text]
  curator-pulse peers --view <VIEW_PATH> --with-readiness --host-sock <HOST_SOCK>
  ```
  - `--format json`: includes ordered `channels` on every messageable peer (`[]` on observe-only peers and legacy `directory-view/v1` views).
  - `--format text` (6 tab-separated columns):
    ```text
    <seat>\t<message|observe>\t<readiness>\t<domains>\t<tools>\t<channels_or_dash>
    ```
    where `<channels_or_dash>` is `-` when empty, or `<kind>:<target>,...` in priority order.
  - Optional `--with-readiness --host-sock <PATH>` probes a local Unix socket under one monotonic `25 ms` wall-clock deadline and degrades to `unknown` on timeout or error without altering peers, routes, or channels.
- **Check directed route authorization and resolved delivery channels for a target:**
  ```sh
  curator-pulse route <TARGET> --view <VIEW_PATH> [--format json|text]
  curator-pulse route <TARGET> --store <STORE_DIR> [--format json|text]
  ```
  - Returns `ask_supervisor`, `ask_peer`, or `gateway_only` on permit alongside ordered `channels` strictly from your verified projection (`supervisor_channels` for `ask_supervisor`, `peer.channels` for `ask_peer`, `gateway.channels` for `gateway_only`).
  - `--format text`: emits `<mode>\t<kind>:<target>,...` when `channels` is non-empty, or `<mode>` when empty (e.g., legacy `v1` view or guest gateway without public channels).
  - Guests route exclusively via their public gateway alias (`gateway_only`) and never see internal gateway seat IDs or internal gateway channels.
- **Emit the canonical Lean-verified fixed-template guide block:**
  ```sh
  curator-pulse guide --view <VIEW_PATH>
  ```
  Strictly `<= 590` bytes max (`<= 1024` byte budget), `<= 6` peers, `0` subprocesses, and `0` network calls. Channel metadata never alters `guide_block`; discover transport endpoints via `whoami`, `peers`, or `route`.

## Consuming Communication Channels (`curator_host` vs `matrix`)

Channels are purely descriptive routing metadata (`<= 4` ordered unique endpoints per seat, ordered from highest to lowest preference). `curator-pulse` performs **zero** network calls, DNS lookups, credential reads, or message sends.

> **Authority Boundary (`CP-DELIV-001` / `CP-DELIV-002`):** `curator-pulse route <TARGET>` is **advisory local discovery** over your verified projection — it is **NOT** authoritative delivery authorization. The delivery contour (`curator-host` / `SPEC-004` `delivery-auth/v1`) independently evaluates live kernel peer identity, active generation, and live revocations on every send. If a route lookup or live delivery ask is refused (`route_denied`, `access_denied`, `revoked`, `isolation_required`, or `delivery_rejected`), **STOP immediately**: do **NOT** retry through another transport, do **NOT** fall back to a privileged/operator channel, and do **NOT** attempt direct contact via cached endpoints.

After discovering ordered `channels` from `curator-pulse route <TARGET> --view <VIEW_PATH>` (or `--store <STORE_DIR>`), try the returned endpoints in declared priority order:

1. **`curator_host` (`target` is the exact owning seat execution ID):**
   Use the local Curator Host CLI to enqueue a message to a local supervised seat (subject to independent Host delivery enforcement):
   ```sh
   curator-host enqueue --execution <TARGET> --prompt "<message>" [--id <ID> | --coalesce-key <KEY>]
   # Or via stdin for structured/multi-line payloads:
   curator-host enqueue --execution <TARGET> --prompt-stdin < payload.txt
   ```
2. **`matrix` (`target` is a validated Matrix MXID `@localpart:fqdn[:port]` or Room ID `!id:fqdn[:port]`):**
   Use Voxloom (zero-secret Matrix IPC client) to contact a remote seat or public guest gateway room:
   ```sh
   voxloom send <TARGET> "<message>" [--key <IDEMPOTENCY_KEY>]
   # Prefix positional text starting with '-' using '--':
   voxloom send <TARGET> -- "<message>"
   ```
3. **Priority & Observe-Only Boundaries:** Iterate `channels` strictly in the order returned by `curator-pulse route` when a transport is transiently unreachable — never to bypass a policy refusal. Observe-only peers always have `channels: []` and fail `route` with `ERR route_denied`.

## Owner & Integration Commands

- **Compile topology (`topology-export/v1`) and private owner policy (`pulse-policy/v1`, `0o600`, with optional `[channels]`, `[[gateways]].channels`, and epoch-bound `[[reinstatements]]`) into an immutable generation store (`directory-view/v2`):**
  ```sh
  curator-pulse compile --topology <TOPO_JSON> --policy <POLICY_TOML> --store <STORE_DIR>
  ```
- **Immediately revoke a seat (advances `revocation_epoch`, writes `directory-revoked/v1` tombstone, and scrubs revoked supervisor/peer/gateway channels across managed exports while preserving legacy `v1` format on pre-migration stores):**
  ```sh
  curator-pulse revoke --store <STORE_DIR> --seat <SEAT_ID>
  ```
- **Non-authorizing owner diagnostic route simulation (`"authoritative": false`, includes projected `channels` or `[]` on refusal):**
  ```sh
  curator-pulse simulate-route --topology <TOPO_JSON> --policy <POLICY_TOML> --caller <SEAT> --target <SEAT>
  ```
- **Optional `SPEC-025` attachment provider (`slot=directory`, `env: {}`, `ingress: false`):**
  ```sh
  curator-pulse attach-provider < request.json
  ```
  Validates both `directory-view/v1` and `directory-view/v2` projections, refusing malformed channels with `custody_failed` without echoing endpoint data in diagnostics.

## Exit Codes & Refusal Contract

- `0`: Success, or a valid closed typed JSON protocol reply from `attach-provider` (including `"status": "unavailable"`) or `simulate-route` (including `"authoritative": false, "permitted": false, "channels": []`).
- `1`: Policy, custody, revocation, or route refusal (`ERR <code>` on stderr, empty stdout — e.g. `ERR access_denied`, `ERR route_denied`, `ERR revoked`, `ERR view_invalid`, `ERR input_custody`, `ERR policy_invalid`).
- `2`: Invalid CLI invocation or forbidden flag (`ERR usage` on stderr, empty stdout).

## Honest Trust Boundaries

- **`os_uid_isolated` / `os_uid_guest` (`adversarial_isolation: true`):** Distinct 1:1 OS UIDs with kernel `LOCAL_PEERCRED`/`SO_PEERCRED` verification and per-principal view custody. Required for restricted cross-contour confidentiality and delivery.
- **`same_uid_cooperative` (`adversarial_isolation: false`):** Cooperative seats (explicit `same_uid_lead` and unbound non-operator non-guest fallbacks) sharing an owner UID. Restricted cross-contour, isolated, guest, and gateway targets (and their channels) are withheld until real OS UID isolation is deployed.
- **`owner_admin`:** Administrative policy compilation and revocation only; kept disjoint from OS-isolated agent UIDs.
- **Static-View Authenticity & Offline-Copy Revocation Boundary:** `verify_directory_view` enforces structural integrity, strict channel grammar, exact Host seat-ID binding, cardinality, and canonical `guide_block` equality — not cryptographic signatures on arbitrary untrusted files. Authoritative reads and immediate revocation require owner-controlled store custody (`--store` / Host Mode A) or managed exports under `<store>/principals/<seat>/view.json` maintained by `compile`/`revoke`; arbitrary copied offline `--view` files are not revoked instantaneously.

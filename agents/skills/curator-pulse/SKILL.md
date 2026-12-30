---
name: curator-pulse
description: Query verified read-only fleet directory visibility, peer routes, and bounded surroundings using the `curator-pulse` RS CLI.
---

# Curator Pulse (`curator-pulse`)

`curator-pulse` is the formally verified, read-only directory visibility and routing policy CLI for multi-agent fleets. Visibility and messaging are strictly **default deny**: a seat only discovers and contacts explicitly granted targets, and hidden seats are indistinguishable from nonexistent seats.

## Agent Commands (Read-Only)

All agent commands require an explicit precomputed projection (`--view <PATH>`) or owner store (`--store <DIR>` resolved strictly by kernel invoking UID). Ambient environment variables (`CURATOR_PULSE_AGENT`, `A2A_AGENT`, `USER`) and working directory carry **zero authorization weight**.

- **Inspect your own seat & escalation target:**
  ```sh
  curator-pulse whoami --view <VIEW_PATH> [--format json|text]
  curator-pulse whoami --store <STORE_DIR> [--format json|text]
  ```
- **List authorized visible peers (canonical ascending order):**
  ```sh
  curator-pulse peers --view <VIEW_PATH> [--format json|text]
  curator-pulse peers --view <VIEW_PATH> --with-readiness --host-sock <HOST_SOCK>
  ```
  Optional `--with-readiness --host-sock <PATH>` probes a local Unix socket under one monotonic `25 ms` wall-clock deadline and degrades to `unknown` on timeout or error without altering peers or routes.
- **Check directed route authorization for a target:**
  ```sh
  curator-pulse route <TARGET> --view <VIEW_PATH> [--format json|text]
  ```
  Returns `ask_supervisor`, `ask_peer`, or `gateway_only` on permit. Guests route exclusively via their public gateway alias (`gateway_only`) and never see internal gateway seat IDs.
- **Emit the bounded fixed-template guide block (`<= 1024` bytes, `<= 6` peers, `0` subprocesses, `0` network calls):**
  ```sh
  curator-pulse guide --view <VIEW_PATH>
  ```

## Owner & Integration Commands

- **Compile topology (`topology-export/v1`) and private owner policy (`pulse-policy/v1`, `0o600`) into an immutable generation store:**
  ```sh
  curator-pulse compile --topology <TOPO_JSON> --policy <POLICY_TOML> --store <STORE_DIR>
  ```
- **Immediately revoke a seat (updates `revocations.json` and writes a `directory-revoked/v1` tombstone):**
  ```sh
  curator-pulse revoke --store <STORE_DIR> --seat <SEAT_ID>
  ```
- **Non-authorizing owner diagnostic route simulation (`"authoritative": false`):**
  ```sh
  curator-pulse simulate-route --topology <TOPO_JSON> --policy <POLICY_TOML> --caller <SEAT> --target <SEAT>
  ```
- **Optional `SPEC-025` attachment provider (`slot=directory`, `env: {}`, `ingress: false`):**
  ```sh
  curator-pulse attach-provider < request.json
  ```

## Exit Codes & Refusal Contract

- `0`: Success (or valid typed protocol reply from `attach-provider`).
- `1`: Policy, custody, revocation, or route refusal (`ERR <code>` on stderr, empty stdout — e.g. `ERR access_denied`, `ERR route_denied`, `ERR revoked`, `ERR view_invalid`, `ERR input_custody`).
- `2`: Invalid CLI invocation or forbidden flag (`ERR usage` on stderr, empty stdout).

## Honest Trust Boundaries

- **`os_uid_isolated` / `os_uid_guest` (`adversarial_isolation: true`):** Distinct 1:1 OS UIDs with kernel `LOCAL_PEERCRED`/`SO_PEERCRED` verification and per-principal view custody. Required for restricted cross-contour confidentiality and delivery.
- **`same_uid_cooperative` (`adversarial_isolation: false`):** Cooperative seats sharing an owner UID. Disclosed honestly as convenience-only; restricted cross-contour delivery refuses with `isolation_required` until real OS UID isolation is deployed.
- **`owner_admin`:** Administrative policy compilation and revocation only; kept disjoint from OS-isolated agent UIDs.

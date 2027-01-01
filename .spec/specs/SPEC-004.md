# SPEC-004: Independent Host Delivery Auth, Ack-Only Contract, 25ms Advisory Readiness & Perf Budgets

<!-- spec-sync: key=SPEC-004 type=spec state=accepted rev_no=2 rev_id=rev_3z3kgozele67ua367xawdim7zy -->

> **Key:** `SPEC-004` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r2` (`rev_3z3kgozele67ua367xawdim7zy`)
> **Grounded On:** [FSPEC-003](./FSPEC-003.md), [SPEC-002](./SPEC-002.md), [SPEC-003](./SPEC-003.md)
> **Supports:** [CONF-004](./CONF-004.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-004`) defines the independent Host delivery-authorization seam (`delivery-auth/v1`), the acknowledgement-only cross-contour messaging contract (`delivery-ack/v1`), optional bounded advisory readiness collection (`readiness-probe/v1`, single monotonic `25 ms` total deadline, fallback `unknown`), and mandatory release performance budgets.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Kernel-authenticated delivery authorization seam (`authorize_delivery_for_peer` taking a sealed `VerifiedPeerUid` from `LOCAL_PEERCRED`/`SO_PEERCRED` + current owner store/policy + `revocations.json` + exact target), returning closed tagged `delivery-auth/v1` JSON (never reading argv `--caller-uid`, never trusting cached guide text).
- Closed acknowledgement-only cross-contour receipt schema (`delivery-ack/v1`, `<= 4096` bytes, mandatory opaque `correlation_id` on `accepted`, enumerated closed `refusal_code` on `refused`, zero target snapshot fields, zero privileged fallback).
- Opt-in advisory readiness (`readiness-probe/v1`) enforcing a single monotonic `25 ms` wall-clock deadline started BEFORE socket custody/connect/write/read, discarding late replies and returning `unknown`.
- Empirical release performance and RSS budgets verified on `<build-host>`, measuring added Host guide latency separately from standalone core projection and CLI cold start.

### Non-Goals & Out-of-Scope Boundaries
- **External Supervised Session Host (Out of Scope):** Owns notice queuing, `--ask` IPC transport, correlation-ID tracking, and authorized reply routing. Pulse NEVER acquires session-control privileges.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-DELIV-001` | `decided` | **Independent Kernel-Authenticated Delivery Authorization (`delivery-auth/v1`):** Host delivery authorization MUST accept ONLY a kernel-authenticated `VerifiedPeerUid` (never argv `--caller-uid`, env vars, or cached guide text), load current owner policy and authoritative `revocations.json`, reject revoked/unknown/ambiguous callers and `same_uid_lead` restricted contour attempts fail-closed, invoke `pulse_core::routing::check_route`, and emit closed tagged `delivery-auth/v1` JSON (`schema`, `permitted`, `mode`, `refusal_code`, `bound_generation`). Denied decisions MUST carry closed enumerated `refusal_code` in `{"caller_unknown", "caller_ambiguous", "revoked", "access_denied", "route_denied", "isolation_required"}`. |
| `CP-DELIV-002` | `decided` | **Acknowledgement-Only Cross-Contour Contract (`delivery-ack/v1`):** Every cross-contour ask receipt MUST obey closed `delivery-ack/v1` (`deny_unknown_fields`, `<= 4096` bytes): `status == "accepted"` MUST carry `correlation_id` matching `^[a-z0-9_-]{8,64}$` and `refusal_code: null`; `status == "refused"` MUST carry `correlation_id: null` and a closed enumerated `refusal_code`; target status snapshots, session records, WakeHooks, goals, and pending deliveries MUST be rejected; refused `--ask` requests MUST NEVER fall back to privileged enqueue. Replies MUST be independently authorized. |
| `CP-DELIV-003` | `decided` | **Single-Deadline 25 ms Advisory Readiness (`readiness-probe/v1`):** Opt-in readiness (`--with-readiness --host-sock <PATH>`) MUST NEVER run during `curator-pulse guide` (`0` subprocesses, `0` network calls). It MUST capture `deadline = Instant::now() + 25ms` BEFORE all probe work (socket custody, connect, write, read), apply remaining time (`deadline - now`) to every socket/poll step, authenticate the local Unix socket endpoint (never TCP/network or subprocesses), send closed `{"protocol":"readiness-probe/v1","targets":[...]}` capped at `<= 4096` bytes, bound response frames at `<= 4096` bytes, discard any response arriving past `deadline`, and return `readiness: "unknown"` on timeout, missing socket, custody failure, or malformed reply without ever modifying `peers` or route authorization. |
| `CP-DELIV-004` | `decided` | **Release Performance & Resource Budgets:** Release builds MUST empirically meet ALL budgets on target arm64 hardware: (a) incremental Host guide load+verify+render latency `p95 <= 5 ms`, (b) cold standalone CLI (`whoami`/`peers`/`route`) `p95 <= 50 ms`, (c) 64-seat full projection generation (`pulse_core` + JSON view serialization, excl. disk I/O) `p95 <= 10 ms`, (d) rendered guide block `<= 1024` bytes and `<= 6` peers, (e) CLI peak RSS `<= 16 MiB`, (f) guide subprocesses = `0` and network calls = `0`, (g) optional readiness total deadline `<= 25 ms`. |

## 3. State Machine, Verdict Semantics & Data Model

### `delivery-auth/v1` (Tagged Protocol Decision)
```json
{
  "schema": "delivery-auth/v1",
  "permitted": true,
  "mode": "ask_supervisor",
  "refusal_code": null,
  "bound_generation": 1
}
```

### `delivery-ack/v1` (Ack-Only Cross-Contour Receipt)
```json
{
  "schema": "delivery-ack/v1",
  "status": "accepted",
  "correlation_id": "ask-9f8e7d6c5b4a3210",
  "refusal_code": null
}
```

### `readiness-probe/v1` (Local UDS Advisory Protocol)
- Request (single newline-terminated JSON line, `<= 4096` bytes): `{"protocol":"readiness-probe/v1","targets":["seat-beta"]}\n`
- Response (single newline-terminated JSON line, `<= 4096` bytes): `{"protocol":"readiness-probe/v1","statuses":{"seat-beta":"ready"}}\n` (unknown/missing keys default to `"unknown"`, extra unlisted keys ignored — never adding seats!).

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Closed `delivery-auth/v1` / `delivery-ack/v1` refusal codes:
  - `caller_unknown`, `caller_ambiguous`, `revoked`, `access_denied`, `route_denied`, `isolation_required`, `policy_unavailable`, `delivery_rejected`.
- Non-authorizing owner diagnostic CLI (`curator-pulse simulate-route --topology PATH --policy PATH --caller SEAT --target SEAT`) emits `"authoritative": false` and MUST NEVER be invoked by Host for enforcement.

## 5. Honest Threat Model & Security Invariants

- **Zero Snapshot Leakage:** Rejecting any unknown field in `delivery-ack/v1` guarantees target state snapshots cannot leak across contours.
- **Zero Readiness Amplification:** Ignoring any seat key in `readiness-probe/v1` responses not already present in the caller's authorized `peers` list guarantees a compromised readiness responder CANNOT inject unauthorized seats into `peers`.
- **Monotonic Deadline Enforcement:** Starting the `25 ms` timer prior to socket custody and discarding post-deadline responses bounds CLI latency even under OS scheduling jitter or stalled peer sockets.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-DELIV-001` | `CONF-004` | `cp_deliv_001_independent_delivery_auth_and_revocation` |
| `CP-DELIV-002` | `CONF-004` | `cp_deliv_002_ack_only_schema_rejects_snapshot_fields` |
| `CP-DELIV-003` | `CONF-004` | `cp_deliv_003_advisory_readiness_25ms_deadline_and_unknown_fallback` |
| `CP-DELIV-004` | `CONF-004` | `cp_deliv_004_release_latency_rss_and_zero_subprocess_budgets` |

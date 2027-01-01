# CONF-004: Delivery Auth Seam, Ack-Only Contract, 25ms Monotonic Readiness & Perf Budget Suite

<!-- spec-sync: key=CONF-004 type=conformance state=accepted rev_no=2 rev_id=rev_uoagwwdlskakyshz37invmf74e -->

> **Key:** `CONF-004` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r2` (`rev_uoagwwdlskakyshz37invmf74e`)
> **Grounded On:** [SPEC-004](./SPEC-004.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-004`) verifying `SPEC-004` (`CP-DELIV-001`–`CP-DELIV-004`): kernel-authenticated Host delivery authorization (`delivery-auth/v1`), acknowledgement-only cross-contour receipts (`delivery-ack/v1`), single-deadline `25 ms` advisory readiness (`readiness-probe/v1`) with `unknown` fallback and zero seat injection, and empirical release performance/RSS budgets.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_delivery_readiness.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** Live production Host daemon socket mutation.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-004-01` | `CP-DELIV-001` | `decided` | Kernel-authenticated `authorize_delivery_for_peer` evaluates live owner policy + `revocations.json`, permits granted supervisor/peer/gateway routes, and refuses revoked/hidden/ungranted/`same_uid_lead` restricted requests with closed `refusal_code`. |
| `CONF-004-02` | `CP-DELIV-002` | `decided` | `delivery-ack/v1` accepts valid `accepted` (with `correlation_id`, `refusal_code: null`) and `refused` (with `correlation_id: null`, closed `refusal_code`), rejects `accepted` without `correlation_id`, rejects arbitrary `refusal_code`, rejects any snapshot/records/hooks/goals field, and rejects `>4096` byte payloads. |
| `CONF-004-03` | `CP-DELIV-003` | `decided` | Stalled local Unix listener (sleeping 200 ms), missing socket, oversized frame (`>4096` B), malformed JSON, and extra unlisted seat keys all honor the single monotonic `25 ms` deadline, return `readiness: "unknown"` (or ignore unlisted keys), and never alter `peers` or routes. |
| `CONF-004-04` | `CP-DELIV-004` | `decided` | Empirical budgets verified on release build: incremental Host guide load+verify+render `p95 <= 5 ms`, cold CLI `p95 <= 50 ms`, 64-seat projection generation `p95 <= 10 ms`, guide `<= 1024 B` & `<= 6` peers, peak RSS `<= 16 MiB`, `0` guide subprocesses/network calls. |

## 3. Verdict Semantics
Combines deterministic integration tests (`conf_delivery_readiness.rs`) with a dedicated release benchmark (`benches/pulse_perf.rs`) executed on `<build-host>`.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Tests stalled and adversarial readiness sockets using local ephemeral `0o700` Unix sockets only.

## 6. Conformance Matrix
Covers 100% of `CP-DELIV-001`–`CP-DELIV-004`.

# CONF-001: 64x64 Authorization & Channel Matrix, Noninterference, Policy & Revocation Conformance Suite

<!-- spec-sync: key=CONF-001 type=conformance state=accepted rev_no=2 rev_id=rev_424g6ty5uetto4dsh6l2fpuqfa -->

> **Key:** `CONF-001` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r2` (`rev_424g6ty5uetto4dsh6l2fpuqfa`)
> **Grounded On:** [SPEC-001](./SPEC-001.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-001`) verifying `SPEC-001` (`CP-POL-001`–`CP-POL-005`): `topology-export/v1` and `pulse-policy/v1` strict parsing including closed communication channels (`curator_host` | `matrix`), complete 64×64 authorization and channel-projection matrix verification, differential re-indexed hidden-graph and channel noninterference across opposite-side gateway rebinding, atomic immutable generation-directory publication, generation-rollback refusal, and immediate epoch-bound revocation/reinstatement continuity.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_policy_matrix.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002` (`rust-test test` / `rust-test prop`)
- **Out of Scope:** Live multi-UID OS user administration and external environment manager binaries.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-001-01` | `CP-POL-001` | `decided` | Positive `topology-export/v1` (incl. normative `SPEC-001` example, `N=1`, multi-root, `N=64` chain) + negative unknown fields, `N=0`, `N=65`, duplicate IDs, invalid classes, `>256 KiB` cap. |
| `CONF-001-02` | `CP-POL-002` | `decided` | Positive `pulse-policy/v1` TOML (default `[curator_host(seat_id)]`, remote `matrix`, dual-channel priority order, `4` endpoints, port boundaries `1`/`65535`, public gateway Matrix channels) + negative explicit empty `[]`, `5` endpoints, duplicates, unknown seat keys, `curator_host` target != owning seat ID, `65`-byte Host label, `129`-byte Matrix target, IPv4 literal `127.0.0.1`, port `0`/`65536`/`08448`, control chars/ANSI/newlines/URL creds, guest `curator_host` gateway channel, public Matrix localpart/DNS-name internal-seat substring collision, and private/public Matrix endpoint overlap. |
| `CONF-001-03` | `CP-POL-003` | `decided` | **Complete 64×64 Authorization & Channel Matrix:** Exhaustively verify all `64 × 64 = 4,096` `(caller, target)` pairs across multi-contour, guest, gateway, unbound cooperative fallback, and hierarchy topologies confirming default deny, `message => observe`, observe-only `channels: []`, exact channel selection on permitted routes, and zero contour/sibling leakage. |
| `CONF-001-04` | `CP-POL-004` | `decided` | Differential re-indexed and channel noninterference: inserting/deleting hidden seats before/between/after authorized seats, mutating hidden/revoked/observe-only seat channels, bumping `policy_generation`, and rebinding a guest gateway across opposite lexical sides (`seat-a-gw < seat-guest < seat-z-gw`) under identical public alias + public Matrix channels MUST yield byte-identical `seats/<seat>.json` and `principals/<seat>/view.json`; failed compiles leave `current.json` untouched; rollback (`gen <= prior`) refuses `generation_rollback`; concurrent readers observe consistent `LOCK_SH` snapshots. |
| `CONF-001-05` | `CP-POL-005` | `decided` | `revoke` immediately updates `revocations.json`, writes `directory-revoked/v1` tombstone, and scrubs revoked supervisor/peer/gateway channels across all active views (preserving `v1` format and reapplying cooperative withholding on legacy stores); policy recompilation refuses omitted live revocations or stale/reused `expected_revocation_epoch` reinstatements (`policy_invalid`) while accepting exact live-epoch reinstatement under `.store.lock`. |

## 3. Verdict Semantics & Matrix Oracle
All tests run in isolated `0o700` temporary directories using strictly neutral synthetic seat IDs (`seat-00`..`seat-63`, `contour-0`..`contour-7`) and `.example` domains.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
rust-test --project . --remote <build-host> prop
```

## 5. Security & Hygiene Invariants
Zero real fleet names, zero hardcoded personal paths, and zero residual uncommitted temp directories.

## 6. Conformance Matrix
Covers 100% of `CP-POL-001`–`CP-POL-005` with positive, negative, boundary, and property-based checks.

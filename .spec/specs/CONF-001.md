# CONF-001: 64x64 Authorization Matrix, Re-Indexed Noninterference, Policy & Revocation Conformance Suite

<!-- spec-sync: key=CONF-001 type=conformance state=accepted rev_no=1 rev_id=rev_6327qtpxdnvpk3ae2asrqcrv3i -->

> **Key:** `CONF-001` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r1` (`rev_6327qtpxdnvpk3ae2asrqcrv3i`)
> **Grounded On:** [SPEC-001](./SPEC-001.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-001`) verifying `SPEC-001` (`CP-POL-001`–`CP-POL-005`): `topology-export/v1` and `pulse-policy/v1` strict parsing, complete 64×64 authorization matrix verification, differential re-indexed hidden-graph noninterference checks across actual index reassignment and hidden policy-generation bumps, atomic immutable generation-directory publication, generation-rollback refusal, and immediate revocation ledger enforcement.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_policy_matrix.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002` (`rust-test test` / `rust-test prop`)
- **Out of Scope:** Live multi-UID OS user administration and external environment manager binaries.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-001-01` | `CP-POL-001` | `decided` | Positive `topology-export/v1` (incl. normative `SPEC-001` example, `N=1`, multi-root, `N=64` chain) + negative unknown fields, `N=0`, `N=65`, duplicate IDs, invalid classes, `>256 KiB` cap. |
| `CONF-001-02` | `CP-POL-002` | `decided` | Positive `pulse-policy/v1` TOML + negative unknown fields, malformed/oversized TOML, `>8` domains/tools, invalid labels, class/execution_class mismatch, group-writable/symlink files. |
| `CONF-001-03` | `CP-POL-003` | `decided` | **Complete 64×64 Authorization Matrix:** Exhaustively verify all `64 × 64 = 4,096` `(caller, target)` pairs across multi-contour, guest, gateway, and hierarchy topologies confirming default deny, `message => observe`, guest supervision prohibition, exact grant matching, and zero contour/sibling leakage. |
| `CONF-001-04` | `CP-POL-004` | `decided` | Differential re-indexed noninterference: inserting/deleting hidden seats before/between/after authorized seats, bumping `policy_generation`, and rebinding a guest's gateway under the same alias MUST yield byte-identical `<seat>.json` for unaffected callers; failed compiles leave `current.json` untouched; rollback (`gen <= prior`) refuses `generation_rollback`. |
| `CONF-001-05` | `CP-POL-005` | `decided` | `revoke` immediately updates `revocations.json` + writes `directory-revoked/v1` tombstone even when a replacement policy is invalid; deleted seats vanish from new generations. |

## 3. Verdict Semantics & Matrix Oracle
All tests run in isolated `0o700` temporary directories using strictly neutral synthetic seat IDs (`seat-00`..`seat-63`, `contour-0`..`contour-7`).

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
rust-test --project . --remote <build-host> prop
```

## 5. Security & Hygiene Invariants
Zero real fleet names, zero hardcoded personal paths, and zero residual uncommitted temp directories.

## 6. Conformance Matrix
Covers 100% of `CP-POL-001`–`CP-POL-005` with positive, negative, boundary, and property-based checks.

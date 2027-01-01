<!-- spec-sync: key=CONF-001 type=conformance state=accepted rev_no=4 rev_id=rev_gdq3nwz55xaby3qfwvi34oqksy -->

> **Key:** `CONF-001` · **Type:** `conformance` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r4` (`rev_gdq3nwz55xaby3qfwvi34oqksy`)
> **Grounded On:** [SPEC-001](./SPEC-001.md)

# CONF-001: 64x64 Matrix, Landlords, Preferred Channels, Noninterference & Revocation Conformance Suite

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-001`) verifying `SPEC-001` (`CP-POL-001`–`CP-POL-005`): `topology-export/v1` and `pulse-policy/v1` strict parsing including closed communication channels (`curator_host` | `matrix`) with explicit `preferred` markers, the human `landlords` registry (`[landlords.<id>]`, `[seat_landlords]`) with mandatory upward inheritance, universal/guest/cooperative confidentiality checks, complete 64×64 authorization/channel/landlord matrix verification, max-density 64-seat compact `v3` publish/readback/emergency-revoke, differential re-indexed noninterference across opposite-side gateway rebinding and hidden intermediate assignment toggles, atomic publication, and epoch-bound revocation/reinstatement continuity.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_policy_matrix.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002` (`rust-test test` / `rust-test prop`)
- **Out of Scope:** Live multi-UID OS user administration and external environment manager binaries.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-001-01` | `CP-POL-001` | `decided` | Positive `topology-export/v1` (`N=1`, multi-root, `N=64` chain) + negative unknown fields, `N=0`, `N=65`, duplicate IDs, invalid classes, `>256 KiB` cap. |
| `CONF-001-02` | `CP-POL-002` | `decided` | Positive `pulse-policy/v1` TOML (preferred-channel normalization 0->[0] & explicit non-zero preferred index, `[landlords.<id>]` across all 5 contact kinds `matrix|email|phone|handle|note`, 64-byte handle incl. `@`, upward inheritance, explicit guest binding & disjoint guest landlord) + negative `landlord_missing` (root/orphan/guest without direct landlord), `landlord_unknown`, `landlord_invalid` (unknown kind, `>64` landlords, `>4` contacts, `>1` preferred, bad email/phone/handle/note/display_name), `>1` preferred on seat/gateway channels, unbound active guest on `v3`, universal seat-ID/agent-endpoint leakage in any landlord text/channel kind (incl. observe-only `handle`), cross-kind guest contact/text/gateway-alias/gateway-channel overlap (incl. revoked assignments). |
| `CONF-001-03` | `CP-POL-003` | `decided` | **Complete 64×64 Authorization, Channel & Landlord Matrix:** Exhaustively verify all `64 × 64 = 4,096` pairs across multi-contour, guest, gateway, unbound cooperative fallback, and multi-hop landlord inheritance confirming default deny, `message => observe`, observe-only `channels: []` + non-overlapping landlord, cooperative transitive inheritance refusal, cooperative shared-card refusal without `cooperative_shared = true` (including free-text substring exclusion), and max-density 64-seat compact `v3` publish/readback/reconcile/emergency-revoke under `262144 B`. |
| `CONF-001-04` | `CP-POL-004` | `decided` | Differential re-indexed noninterference under equal `PublicFacts_v3`: hidden non-ancestor insertions/deletions/mutations/revocations, `c -> s -> h -> r` hidden intermediate landlord assignment toggle preserving effective landlord (1-hop `source_seat` stays `None`), unused `[landlords]` edits, observe-only peer channel/`preferred` mutations, opposite-side guest gateway rebinding (`seat-a-gw < seat-guest < seat-z-gw`) with different internal gateway landlords/channels, and `policy_generation` bumps yield byte-identical `directory-view/v3` JSON and `guide_block`; failed compiles leave `current.json` untouched; rollback refuses `generation_rollback`; concurrent readers observe consistent `LOCK_SH` snapshots. |
| `CONF-001-05` | `CP-POL-005` | `decided` | `revoke` updates `revocations.json` (respecting `253952 B` compile cap and `8192 B` emergency headroom), writes `directory-revoked/v1` tombstone, clears the full supervisor tuple (`supervisor`, `supervisor_preferred_channel`, `supervisor_channels`, `supervisor_landlord`), scrubs revoked `source_seat` to `None`, retains surviving accountable landlord cards, revalidates via `verify_directory_view`, preserves legacy `v1`/`v2` format on pre-migration stores, enforces fail-closed `.view.pending` + view-first/marker-last stale removal, and enforces epoch-bound `[[reinstatements]]` continuity across topology changes and `v1`/`v2`->`v3` upgrades. |

## 3. Verdict Semantics & Matrix Oracle
All tests run in isolated `0o700` temporary directories using strictly neutral synthetic IDs (`seat-00`..`seat-63`, `owner-alice`, `.example`/`.invalid` domains).

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
rust-test --project . --remote <build-host> prop
```

## 5. Security & Hygiene Invariants
Zero real fleet names, zero real personal contacts/PII, and zero residual uncommitted temp directories.

## 6. Conformance Matrix
Covers 100% of `CP-POL-001`–`CP-POL-005` with positive, negative, boundary, fault-injected, and property-based checks.

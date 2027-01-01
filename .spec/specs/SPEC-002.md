# SPEC-002: Kernel Principal Binding, Descriptor-Anchored Custody & Fail-Closed Authority Separation

<!-- spec-sync: key=SPEC-002 type=spec state=accepted rev_no=3 rev_id=rev_r56dg232yp3sezfew4kyzxvok4 -->

> **Key:** `SPEC-002` · **Type:** `spec` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r3` (`rev_r56dg232yp3sezfew4kyzxvok4`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [SPEC-001](./SPEC-001.md)
> **Supports:** [CONF-002](./CONF-002.md), [SPEC-003](./SPEC-003.md), [SPEC-004](./SPEC-004.md)

## 1. Abstract, Scope & Non-Goals

This specification (`SPEC-002`) defines kernel principal authentication (`LOCAL_PEERCRED` on macOS, `SO_PEERCRED` on Linux, and verified invoking UID custody for standalone CLI execution), continuous descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) projection custody, execution-class authority separation, owner-store vs per-principal isolation, and fail-closed refusal semantics.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Kernel peer credential extraction (`peer_uid` via `LOCAL_PEERCRED` / `SO_PEERCRED`) returning a sealed `VerifiedPeerUid` type for UDS-authenticated seams.
- Standalone CLI identity verification requiring `getuid() == geteuid()` (refusing setuid mismatches with `os_principal`).
- Owner store (`0o700`, owner-only `current.json`, `revocations.json`, `generations/`, policy) strictly separated from isolated per-principal read-only delivery (Mode A: trusted Host reading owner store after `LOCAL_PEERCRED`/`SO_PEERCRED`; Mode B: per-principal read-only directory `<store>/principals/<seat>/view.json` containing zero sibling filenames or global manifests).
- Honest four-class authority matrix (`owner`, `same_uid_lead`, `isolated_worker`, `guest`) where `same_uid_lead` is explicitly convenience-only (`adversarial_isolation: false`, never certified for strong cross-contour confidentiality).
- Continuous descriptor-anchored filesystem resolution (`openat` component-by-component with `O_NOFOLLOW`, `fstat` per descriptor, bounded `take(cap + 1)` read).

### Non-Goals & Out-of-Scope Boundaries
- OS user creation, macOS sandbox profiles, Linux namespaces, and Session Host control-socket ACLs are deployment/host obligations outside Pulse.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-AUTH-001` | `decided` | **Zero-Weight Ambient Claims:** Environment variables (`CURATOR_PULSE_AGENT`, `A2A_AGENT`, `USER`, etc.), working directory, profile names, CLI flags, and `AttachmentRequest.seat` MUST carry **zero authorization weight**. Authoritative delivery checks MUST NEVER accept a caller-supplied `--caller-uid` from argv; principal identity MUST derive strictly from a kernel-authenticated `VerifiedPeerUid` (`LOCAL_PEERCRED`/`SO_PEERCRED` or verified invoking `getuid() == geteuid()`). |
| `CP-AUTH-002` | `decided` | **Continuous Descriptor-Anchored Custody & Peercred:** `peercred.rs` (the sole narrow audited platform FFI module in `crates/pulse-cli`, keeping `crates/pulse-core` strictly `#![forbid(unsafe_code)]`) MUST extract kernel peer UID via `LOCAL_PEERCRED` (macOS) / `SO_PEERCRED` (Linux) with strict return/length checks. All file opens (topology, policy, store, `current.json`, `revocations.json`, views) MUST anchor at a trusted root directory descriptor, walk relative components via `openat(..., O_NOFOLLOW | O_CLOEXEC)`, verify `fstat` on each opened descriptor (regular file/directory, non-group/world-writable, expected ownership), and bound reads to `MAX_POLICY_FILE_BYTES + 1` bytes (`input_custody` / `input_too_large`). |
| `CP-AUTH-003` | `decided` | **Execution-Class & Administrative Authority Separation:** `isolated_worker` and `guest` principals MUST bind injectively (`1:1` `uid -> seat`, refusing duplicate UID binding with `caller_ambiguous`), MUST NOT share a UID with `owner` administrative authority, and report `adversarial_isolation: true` ONLY under OS-isolated UID custody. `same_uid_lead` (cooperative leads sharing an owner UID) MUST report `trust_boundary: "same_uid_cooperative"` and `adversarial_isolation: false`, treated strictly as convenience with restricted cross-contour access withheld until real cross-UID isolation is deployed. Unmapped UIDs MUST refuse `caller_unknown`. |
| `CP-AUTH-004` | `decided` | **Path-Traversal, Symlink, Isolated-Reader & Revocation Enforcement:** Seat/target identifiers MUST pass `pulse_core::render::validate_label` before any path construction (rejecting `..`, `/`, `\`, NUL, control bytes). Isolated readers MUST NEVER require read access to the owner's global manifest, sibling projection filenames, or policy file; loading a `directory-revoked/v1` tombstone or any seat listed in `revocations.json` MUST fail closed (`revoked`, exit `1`, empty stdout). |

## 3. State Machine, Verdict Semantics & Data Model

### Principal Execution Classes
| Execution Class | Topology Class Allowed | Identity Source | Trust Boundary | Restricted Contour Access |
| --- | --- | --- | --- | --- |
| `owner` | `operator` | Owner UID + explicit admin CLI (`compile`, `revoke`, `simulate-route`) | `owner_admin` | Administrative only; disjoint from agent views |
| `same_uid_lead` | `lead`, `worker`, `gateway` | Cooperative owner-provisioned seat view | `same_uid_cooperative` (`adversarial_isolation: false`) | **Withheld** (convenience only) |
| `isolated_worker` | `lead`, `worker`, `gateway` | Kernel `VerifiedPeerUid` (1:1 UID -> seat) | `os_uid_isolated` (`adversarial_isolation: true`) | Permitted per verified `pulse-core` policy |
| `guest` | `guest` | Kernel `VerifiedPeerUid` (1:1 UID -> guest) | `os_uid_guest` (`adversarial_isolation: true`) | Gateway-only per `FSPEC-003` |
| Unknown / Ambiguous | none | Unmapped / duplicate isolated UID | none | **DENY ALL** (`caller_unknown` / `caller_ambiguous`) |

## 4. Closed Wire / CLI / Config Contract & Deterministic Refusal Codes

- Refusal codes (exit `1`, stderr `ERR <code>`, empty stdout):
  - `os_principal`, `caller_unknown`, `caller_ambiguous`, `principal_mismatch`, `input_custody`, `input_too_large`, `view_invalid`, `revoked`, `access_denied`.
- `crates/pulse-core` enforces `#![forbid(unsafe_code)]`; `crates/pulse-cli` enforces `#![deny(unsafe_code)]` with narrow `#[allow(unsafe_code)]` confined strictly to `crates/pulse-cli/src/peercred.rs` and `crates/pulse-cli/src/custody.rs` (`openat`/`O_NOFOLLOW`/`fstat` syscalls).

## 5. Honest Threat Model & Security Invariants

- **TOCTOU & Symlink Resistance:** Descriptor-anchored `openat` with `O_NOFOLLOW` + `fstat` on the actual opened FD + bounded `.take(cap + 1)` eliminates pathname-swap TOCTOU and symlink-chain traversal races.
- **Zero-Leak Isolated Custody:** In Mode A (Host-mediated) and Mode B (per-principal read-only directory), an isolated guest or worker cannot list sibling seat filenames, read the owner's `current.json` generation counter, or read `pulse-policy/v1`.
- **Honest Test Boundary:** Same-UID unit/socketpair tests verify kernel `LOCAL_PEERCRED`/`SO_PEERCRED` extraction and UID-mapping logic; certifying real cross-contour isolation in production requires actual multi-UID OS deployment acceptance.

## 6. Conformance Matrix & Verification Gates

| Rule ID | Conformance Suite | Test Symbol (`crates/pulse-cli`) |
| --- | --- | --- |
| `CP-AUTH-001` | `CONF-002` | `cp_auth_001_ambient_env_cwd_arg_spoofing_ignored_and_refused` |
| `CP-AUTH-002` | `CONF-002` | `cp_auth_002_peercred_uds_and_dirfd_custody_checks` |
| `CP-AUTH-003` | `CONF-002` | `cp_auth_003_execution_class_isolation_and_ambiguous_denial` |
| `CP-AUTH-004` | `CONF-002` | `cp_auth_004_symlink_traversal_and_revocation_fail_closed` |

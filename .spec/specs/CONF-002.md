# CONF-002: Principal Binding, Spoofing Refusal, Descriptor Custody & Revocation Conformance Suite

<!-- spec-sync: key=CONF-002 type=conformance state=accepted rev_no=3 rev_id=rev_7j567co4ae7iajv5hem47k2sdq -->

> **Key:** `CONF-002` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r3` (`rev_7j567co4ae7iajv5hem47k2sdq`)
> **Grounded On:** [SPEC-002](./SPEC-002.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-002`) verifying `SPEC-002` (`CP-AUTH-001`–`CP-AUTH-004`): zero-weight ambient claims (env/CWD/args/attachment), real kernel `LOCAL_PEERCRED`/`SO_PEERCRED` UDS peer authentication, continuous descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) custody, execution-class isolation disclosure, symlink/path-traversal refusal, and immediate revocation enforcement.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_principal_custody.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** Root-privileged multi-UID OS user creation (actual multi-UID deployment acceptance remains an operator release gate).

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-002-01` | `CP-AUTH-001` | `decided` | Setting `CURATOR_PULSE_AGENT`, `A2A_AGENT`, changing CWD, or spoofing seat names in attachment JSON MUST NOT change resolved seat; no authoritative `--caller-uid` override exists on agent/delivery commands. |
| `CONF-002-02` | `CP-AUTH-002` | `decided` | Real Unix domain socketpair `LOCAL_PEERCRED`/`SO_PEERCRED` extracts exact kernel `geteuid()`; `openat` + `O_NOFOLLOW` + `fstat` refuses intermediate symlinks, final symlinks, group/world-writable files/dirs, and `>256 KiB` payloads. |
| `CONF-002-03` | `CP-AUTH-003` | `decided` | `same_uid_lead` discloses `adversarial_isolation: false` and refuses restricted cross-contour delivery (`isolation_required`); duplicate UID for `isolated_worker`/`guest` refuses `caller_ambiguous`; unmapped UID refuses `caller_unknown`. |
| `CONF-002-04` | `CP-AUTH-004` | `decided` | `../`, `/`, `\`, NUL, and symlink targets refuse before open; per-principal view dir contains zero sibling filenames or global manifests; `directory-revoked/v1` tombstones and `revocations.json` entries refuse `revoked`. |

## 3. Verdict Semantics
Every negative CLI security vector asserts exact exit code (`1` or `2`), exact stderr `ERR <code>`, and empty stdout (`0` bytes).

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Exercises real kernel Unix sockets and real filesystem symlinks/permissions inside isolated `0o700` scratch directories.

## 6. Conformance Matrix
Covers 100% of `CP-AUTH-001`–`CP-AUTH-004`.

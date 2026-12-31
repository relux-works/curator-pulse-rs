# AXIOM-001: Curator Pulse RS — Verified Directory Visibility, Noninterference & Authority Boundaries

<!-- spec-sync: key=AXIOM-001 type=axiom state=accepted rev_no=1 rev_id=rev_xzg2ymmwe56aovgcvw6yih6jri -->

> **Key:** `AXIOM-001` · **Type:** `axiom` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r1` (`rev_xzg2ymmwe56aovgcvw6yih6jri`)
> **Supports:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md)

## 1. Abstract, Scope & Non-Goals

Curator Pulse RS (`curator-pulse`) defines the formally verified, read-only directory policy engine and bounded projection boundary for multi-agent fleets. It answers exactly one organizational question for an authenticated principal: **who else am I permitted to discover and contact, through which authorized route, and with what bounded metadata?**

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document and all derived specifications are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174) when, and only when, they appear in all capitals.

### Activation & Deployment Gate
Building `curator-pulse-rs` is authorized as a clean-room verified foundation superseding the deprecated Go implementation. Verified policy compilation and actual cross-contour confidentiality enforcement remain **independent release gates**: restricted cross-contour confidentiality MUST be withheld unless actual OS-isolated principal boundaries (`SPEC-002`) are deployed and verified.

### Scope
- **Pure Verified Core (`crates/pulse-core`):** Zero-I/O, `#![no_std]`, `#![forbid(unsafe_code)]`, panic-free Rust Edition 2024 policy engine over bounded indexed sets (`MAX_SEATS = 64`), extracted via Charon + Aeneas to Lean 4 (`lean/PulseCore/`) and machine-verified with zero `sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Directory Visibility, Supervision & Routing (`FSPEC-001`, `FSPEC-002`, `FSPEC-003`):** Default-deny directed visibility, strong index-independent hidden-graph noninterference (`LowEq` across arbitrary hidden-seat insertions, deletions, mutations, and re-embeddings), supervision acyclicity (biconditional `iff` well-formedness), bounded escalation termination, directed messaging/gateway isolation, local-view route refinement, strict safe identifier validation, and bounded fixed-template guide rendering (`<= 1024` bytes, `<= 6` peers).
- **Thin OS Shell & CLI (`crates/pulse-cli`, `SPEC-001`–`SPEC-004`):** Minimal owner-side topology export (`topology-export/v1`), private owner-held TOML policy (`pulse-policy/v1`), immutable generation-directory publication with atomic pointer switch and authoritative immediate revocation ledger, descriptor-anchored (`dirfd`/`openat`/`O_NOFOLLOW`) custody, kernel peer authentication (`LOCAL_PEERCRED`/`SO_PEERCRED`), `directory-view/v1`, optional `SPEC-025` `slot=directory` attachment (`env: {}`), standalone CLI (`whoami`, `peers`, `route`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`), independent Host delivery-authorization seam, and bounded optional `25 ms` advisory readiness.

### Permanently Out-of-Scope & Retired Surfaces
- **Retired Legacy Surfaces:** Legacy `product-card/v3|v4|v5` and `company-card/v1` YAML formats, card converters, atomic card publishers, rollback checkers, public-key curve decoders (`secp256k1`/`curve25519`), DNS naming registries, room registries, `--local-unsigned --card ABS --revision sha256:` ceremony, and resident directory/presence daemons are **permanently retired** and MUST NOT be implemented.
- **External Supervised Session Host (Out of Scope)** (e.g., an external session host): Owns process lifecycles, session IPC, notice delivery, `--ask` acknowledgement-only routing enforcement, authenticated peer connections, and guide composition. Pulse NEVER launches, mutates, or controls sessions.
- **External Environment Manager & Topology Authority (Out of Scope)** (e.g., an external environment manager): Remains authoritative for seat membership and direct supervisor configuration; supplies minimal `topology-export/v1` input to trusted owner-side compilation.
- **OS Sandboxing & Kernel Identity Isolation (Out of Scope):** OS UID separation, socket permissions, and sandbox enforcement are host/deployment obligations; where multiple cooperative seats share one OS UID, Pulse MUST disclose `adversarial_isolation: false` honestly and MUST NOT certify strong cross-contour isolation.

## 2. Terminology & Numbered Rule Inventory

| Rule ID | State | Normative Requirement |
| --- | --- | --- |
| `CP-AXIOM-001` | `decided` | Directory visibility and messaging MUST be **default deny**: sibling relationships, shared supervisors, and shared contour membership MUST NEVER grant implicit observe or message rights. |
| `CP-AXIOM-002` | `decided` | Directory projections MUST satisfy **strong hidden-graph noninterference**: any two admitted graphs differing solely in facts hidden from caller `c` (including hidden seat count, index re-embedding, hidden policy generation bumps, and guest gateway rebinding under an unchanged public alias) MUST produce bit-for-bit identical decoded `directory-view/v1` projections, peer counts, orderings, truncation flags, guide blocks, and route outcomes for `c`. |
| `CP-AXIOM-003` | `decided` | Ambient caller claims (environment variables, working directory, CLI flags, profile names, attachment request fields) MUST carry **zero authorization weight**; authorization MUST derive strictly from kernel-authenticated identity (`LOCAL_PEERCRED`/`SO_PEERCRED` or verified invoking UID) bound to owner-controlled configuration and protected precomputed projections. |
| `CP-AXIOM-004` | `decided` | Pure zero-I/O visibility, supervision, routing, identifier hygiene, and bounded guide-rendering invariants MUST reside exclusively in `crates/pulse-core` (`FSPEC-001`–`FSPEC-003`) and be 100% machine-proven in Lean 4 (`0` `conformance_only`, `0` `gap`); OS/filesystem/IPC/CLI contracts MUST reside in `SPEC-001`–`SPEC-004` grounded on `FSPEC-001`–`FSPEC-003`. |
| `CP-AXIOM-005` | `decided` | Pulse MUST operate without a resident daemon or network service; guide reads MUST perform `0` subprocesses and `0` network calls, and optional advisory readiness MUST enforce one monotonic `25 ms` wall-clock deadline failing closed to `unknown` without ever broadening visibility. |

## 3. State Machine, Verdict Semantics & Data Model

Pulse separates three distinct outcome classes so CLI failures never conflate with typed protocol replies:
- **CLI / Custody / Usage Failure:** Invalid flags exit `2` (`ERR usage` on stderr, empty stdout); custody, policy compilation, or unauthorized agent CLI requests exit `1` (`ERR <code>` on stderr, empty stdout).
- **Typed Protocol Replies (`delivery-auth/v1`, `attachment-provider/v1`):** Closed tagged JSON written to stdout (exit `0` for valid protocol replies including `permitted: false` or `status: "unavailable"`); framing/malformed-input transport failures exit non-zero without emitting malformed JSON.
- **Advisory Unknown (`readiness`):** Missing, stalled (`> 25 ms`), or unreadable optional readiness socket degrades strictly to `readiness = "unknown"`.

## 4. Closed Wire / CLI / Config Contract & Refusal Boundary

- Normative wire schemas: `topology-export/v1` (`SPEC-001`), `pulse-policy/v1` (`SPEC-001`), `directory-view/v1` & `directory-revoked/v1` (`SPEC-003`), `attachment-provider/v1` (`slot=directory`, `provider=curator-pulse`, `env: {}`, `SPEC-003`), `delivery-auth/v1` & `delivery-ack/v1` & `readiness-probe/v1` (`SPEC-004`).
- Bounded core limits: `MAX_SEATS = 64`, `MAX_GUIDE_PEERS = 6`, `MAX_GUIDE_BYTES = 1024`, `MAX_LABEL_BYTES = 64`, `MAX_POLICY_FILE_BYTES = 262144` (256 KiB), `MAX_ATTACH_STDOUT_BYTES = 65536` (64 KiB).

## 5. Honest Threat Model & TCB

- **Trusted Computing Base (Formal Core):** `rustc`, `Charon`, `Aeneas`, and the Lean 4.36.0 kernel (standard axioms `{propext, Classical.choice, Quot.sound}` only).
- **Honest Proof Boundary:** Lean 4 proofs establish exact mathematical correspondence between `crates/pulse-core` and `FSPEC-001`–`FSPEC-003`. Lean CANNOT certify kernel credential authenticity, filesystem permissions, deployed sandbox isolation, side-channel timing confidentiality, or LLM prompt compliance; those are enforced and tested via `SPEC-001`–`SPEC-004`, `CONF-001`–`CONF-004`, active AppSec pentesting, and cross-UID deployment acceptance.

## 6. Conformance Matrix & Verification Gates

| Pillar | Governing Specs | Verification Artifact |
| --- | --- | --- |
| Pure Core Visibility, Supervision, Routing & Safe Rendering | `FSPEC-001`, `FSPEC-002`, `FSPEC-003` | `PROOF-001` (`lean/PulseCore/`, `rust-test proof-tree --strict-fspec --strict-shell-seam`) |
| Topology, Policy, Generation Publication & Immediate Revocation | `SPEC-001` | `CONF-001` (64x64 matrix + re-indexed differential noninterference) |
| Principal Binding & Descriptor-Anchored Custody | `SPEC-002` | `CONF-002` (peercred + spoofing + `dirfd`/`O_NOFOLLOW` + revocation) |
| `directory-view/v1`, `SPEC-025` (`env:{}`) & Standalone CLI | `SPEC-003` | `CONF-003` (wire parity + prompt-injection + bounded render) |
| Host Delivery Auth Seam, Ack-Only, 25ms Readiness & Perf Budgets | `SPEC-004` | `CONF-004` (ack-only + 25ms monotonic deadline + release benchmarks) |

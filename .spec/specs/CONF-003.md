# CONF-003: directory-view/v1, SPEC-025 (env:{}) Parity, Prompt-Injection & CLI Conformance Suite

<!-- spec-sync: key=CONF-003 type=conformance state=accepted rev_no=1 rev_id=rev_oep5dmkpcha3ua6f6luw64hoou -->

> **Key:** `CONF-003` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r1` (`rev_oep5dmkpcha3ua6f6luw64hoou`)
> **Grounded On:** [SPEC-003](./SPEC-003.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-003`) verifying `SPEC-003` (`CP-VIEW-001`–`CP-VIEW-004`): noninterfering `directory-view/v1` closed JSON schema, exact `SPEC-025` `attachment-provider/v1` (`slot=directory`, `env: {}`) interoperability, prompt-injection-safe bounded guide rendering (`<= 1024` bytes, `<= 6` peers, `0` subprocesses), and standalone `curator-pulse` CLI subcommands.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_directory_cli.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** External session host rendering internals.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-003-01` | `CP-VIEW-001` | `decided` | Unknown fields or `policy_generation` in `directory-view/v1` refuse `view_invalid`; guest views assert `supervisor == null`, `peers == []`, `visible_peer_count == 0`, and `gateway.route_mode == "gateway_only"`. |
| `CONF-003-02` | `CP-VIEW-002` | `decided` | `attach-provider` parses all 8 `AttachmentRequest` fields, emits strictly closed 7-field `AttachmentResponse` (`provider: "curator-pulse"`, `env: {}`, `ingress: false`, `<= 65536` bytes stdout, exit `0`), handles `op == "check"` with `seat == "check"`, requires non-empty diagnostic `code`/`message` and `error: Some(...)` on `unavailable`, and verifies S4 zero-`CURATOR_*`-env compliance. |
| `CONF-003-03` | `CP-VIEW-003` | `decided` | Prompt-injection corpus (ANSI `\x1b[31m`, OSC `\x1b]`, CR `\r`, LF `\n`, NUL `\0`, `..`, quotes, backticks, `## System` injection) refused across all label slots; `guide` output strictly `<= 1024` bytes (max 590 B) and `<= 6` peers even for 64-seat visible graphs, with tampered on-disk `guide_block` rejected (`view_invalid`). |
| `CONF-003-04` | `CP-VIEW-004` | `decided` | Real binary E2E for `whoami`, `peers`, `route <target>` (via `check_local_route` including guest gateway alias), `guide`, `simulate-route` (`authoritative: false`), `--help`, `--version`, hidden-target `access_denied`, and observe-only `route_denied`. |

## 3. Verdict Semantics
Validates both library functions and compiled `curator-pulse` binary subprocess invocations.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Verifies zero forbidden `CURATOR_*` env emissions and tampered `guide_block` re-verification refusal.

## 6. Conformance Matrix
Covers 100% of `CP-VIEW-001`–`CP-VIEW-004`.

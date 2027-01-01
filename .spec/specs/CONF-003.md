# CONF-003: directory-view/v2 (v1 Dual-Reader), Channel Projection, SPEC-025 & CLI Conformance Suite

<!-- spec-sync: key=CONF-003 type=conformance state=accepted rev_no=2 rev_id=rev_ru2kv53xwofl5ux2np7qfm5phm -->

> **Key:** `CONF-003` · **Type:** `conformance` · **State:** `accepted` · **Support:** `unsupported` · **Revision:** `r2` (`rev_ru2kv53xwofl5ux2np7qfm5phm`)
> **Grounded On:** [SPEC-003](./SPEC-003.md)

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-003`) verifying `SPEC-003` (`CP-VIEW-001`–`CP-VIEW-004`): noninterfering `directory-view/v2` closed JSON schema with strict `directory-view/v1` dual-reader migration, ordered per-seat communication channel projection (`curator_host` | `matrix`), exact `SPEC-025` `attachment-provider/v1` (`slot=directory`, `env: {}`) interoperability, unchanged Lean-verified canonical guide rendering (`<= 590` bytes, `<= 6` peers, `0` subprocesses), and standalone `curator-pulse` CLI subcommands.

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_directory_cli.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** External session host rendering internals and external transport delivery daemons.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-003-01` | `CP-VIEW-001` | `decided` | Strict `directory-view/v1` and `directory-view/v2` schema fixtures: unknown fields, nested unknown channel fields, `policy_generation`, mixed `v1`-with-channels or `v2`-missing-channels, empty channels on messageable peers/present supervisors, non-empty channels on observe-only peers/absent supervisors, `curator_host` target mismatch, and non-`matrix` guest gateway channels all refuse `view_invalid`; guest views assert `supervisor == null`, `supervisor_channels == []`, `peers == []`, `visible_peer_count == 0`, and `gateway.route_mode == "gateway_only"`. |
| `CONF-003-02` | `CP-VIEW-002` | `decided` | `attach-provider` parses all 8 `AttachmentRequest` fields across both `--view` and `--store` params, rejects malformed channel views with `custody_failed` without echoing endpoint values in diagnostics, emits strictly closed 7-field `AttachmentResponse` (`provider: "curator-pulse"`, `env: {}`, `ingress: false`, `<= 65536` bytes stdout, exit `0`), handles `op == "check"` with `seat == "check"`, requires non-empty diagnostic `code`/`message` and `error: Some(...)` on `unavailable`, and verifies S4 zero-`CURATOR_*`-env compliance. |
| `CONF-003-03` | `CP-VIEW-003` | `decided` | Prompt-injection corpus (ANSI `\x1b[31m`, OSC `\x1b]`, CR `\r`, LF `\n`, NUL `\0`, `..`, quotes, backticks, `## System` injection) refused across all label and channel target slots; canonical `guide_block` remains strictly unchanged (`<= 590` bytes max, `<= 6` peers, `0` subprocesses, `0` network calls), with tampered on-disk `guide_block` rejected (`view_invalid`). |
| `CONF-003-04` | `CP-VIEW-004` | `decided` | Real binary E2E golden tests covering `whoami`, `peers` (6-column text + JSON), `route <target>` (JSON + text `<mode>\t<kind>:<target>,...` / `<mode>` for empty channels, across local `curator_host`, remote `matrix`, dual-channel priority order, guest public gateway alias, and legacy `v1` views), `guide`, `simulate-route` (`authoritative: false`, guest public channels only, refused `channels: []`), `--help`, `--version`, hidden-target `access_denied`, and observe-only `route_denied`. |

## 3. Verdict Semantics
Validates both library functions and compiled `curator-pulse` binary subprocess invocations across `directory-view/v1` and `directory-view/v2`.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Verifies zero forbidden `CURATOR_*` env emissions, zero channel leakage in attachment diagnostics, and tampered view/channel re-verification refusal.

## 6. Conformance Matrix
Covers 100% of `CP-VIEW-001`–`CP-VIEW-004`.

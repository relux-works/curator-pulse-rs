<!-- spec-sync: key=CONF-003 type=conformance state=accepted rev_no=5 rev_id=rev_xnoj57jh3fyfppvx33mgxjm4ha -->

> **Key:** `CONF-003` · **Type:** `conformance` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r5` (`rev_xnoj57jh3fyfppvx33mgxjm4ha`)
> **Grounded On:** [SPEC-003](./SPEC-003.md)

# CONF-003: directory-view/v3 (v1/v2 Triple-Reader), Landlords, Preferred Channels, SPEC-025 & CLI Conformance Suite

## 1. Abstract, Scope & Non-Goals

Executable conformance vector suite (`CONF-003`) verifying `SPEC-003` (`CP-VIEW-001`–`CP-VIEW-004`): closed canonical-compact `directory-view/v3` schema with required-nullable key enforcement and strict `v1`/`v2`/`v3` triple-reader compatibility, explicit `preferred` channel markers and `preferred_channel` summaries, human landlord projection and 1-hop provenance wire checks, `SPEC-025` `attachment-provider/v1` (`env: {}`) non-echoing diagnostics over both `params.view` and `params.store`, Lean-verified `guide_block` (`<= 798 B <= 1024 B`, `0` subprocesses), and standalone CLI (`whoami`, `peers`, `route`, `landlord`, `guide`, `simulate-route`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Metadata
- **Vector Path (`vector_path`):** `crates/pulse-cli/tests/conf_directory_cli.rs`
- **Runner Tool (`runner_tool`):** `TOOL-002`
- **Out of Scope:** External session host rendering internals and external transport delivery daemons.

## 2. Terminology & Numbered Rule Inventory

| Vector ID | Governing Rule | State | Requirement |
| --- | --- | --- | --- |
| `CONF-003-01` | `CP-VIEW-001` | `decided` | Strict `v1`/`v2`/`v3` schema fixtures: omitting ANY required-nullable key on `v3` (`supervisor`, `supervisor_preferred_channel`, `supervisor_landlord`, `gateway`, `role`, `source_seat`, `preferred_channel`) vs explicit `null`, duplicate/unknown/mixed-version keys, `preferred` count != 1, `preferred_channel` mismatch, invalid 1-hop `source_seat` or inherited-vs-supervisor card mismatch, cooperative `v3` guest, and malformed non-preferred endpoints all refuse `view_invalid`. |
| `CONF-003-02` | `CP-VIEW-002` | `decided` | `attach-provider` validates `v1`/`v2`/`v3` across both `params.view` and `params.store`, rejects malformed non-preferred endpoints, inconsistent landlord cards, and missing nullable keys with `custody_failed` without echoing any channel/landlord strings in diagnostics, maintains `env: {}` and `ingress: false`, and handles `op == "check"` with `seat == "check"`. |
| `CONF-003-03` | `CP-VIEW-003` | `decided` | Prompt-injection corpus refused across labels, channels, landlord `display_name`/`role`, and all 5 contact kinds; `v3` `guide_block` includes `Landlord    <id> (<primary_contact>)\n` strictly `<= 798 B <= 1024 B` (guest `<= 384 B`), `<= 6` peers, `0` subprocesses, `0` network calls; tampered `guide_block` refused (`view_invalid`); legacy `v1`/`v2` `guide_block` verified cleanly via `render_guide_block`. |
| `CONF-003-04` | `CP-VIEW-004` | `decided` | Real binary E2E golden tests covering `whoami`, `peers` (7-col TSV with `*<kind>:<target>` & `<id>:<kind>:<target>` + JSON), `route <target>` (4-col TSV + JSON with `preferred_channel`, `channels`, `landlord`; `gateway_only` has `landlord: null`), `landlord <target>` (self, supervisor, messageable & observe-only peer, hidden/nonexistent/revoked/guest-gateway/legacy `v1`/`v2` all returning uniform `ERR access_denied`), `guide`, `simulate-route`, `--help`, `--version`. |

## 3. Verdict Semantics
Validates both library functions and compiled `curator-pulse` binary subprocess invocations across `v1`, `v2`, and `v3`.

## 4. Execution Contract
```text
rust-test --project . --remote <build-host> test
```

## 5. Security & Hygiene Invariants
Verifies zero forbidden `CURATOR_*` env emissions, zero channel/landlord leakage in attachment diagnostics, zero existence oracles on `landlord <target>`, and tampered view refusal.

## 6. Conformance Matrix
Covers 100% of `CP-VIEW-001`–`CP-VIEW-004`.

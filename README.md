# Curator Pulse RS (`curator-pulse`)

Formally verified, read-only directory visibility, supervision, and routing policy engine for multi-agent fleets (Rust Edition 2024 + Lean 4.36.0). Supersedes deprecated `curator-pulse-go`.

## Architecture

- **`crates/pulse-core`** — Zero-I/O, `#![no_std]`, `#![forbid(unsafe_code)]`, panic-free policy core over bounded 64-seat bitmasks, extracted via Charon + Aeneas to Lean 4 (`lean/PulseCore/`) and verified against `FSPEC-001`, `FSPEC-002`, and `FSPEC-003` (`0` `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
- **`crates/pulse-cli`** — Thin OS-custody shell (`dirfd`/`openat`/`O_NOFOLLOW`), kernel peer authentication (`LOCAL_PEERCRED`/`SO_PEERCRED`), immutable generation-directory atomic compilation, immediate revocation ledger, noninterfering `directory-view/v1`, optional `SPEC-025` `slot=directory` attachment (`env: {}`), independent Host delivery-authorization seam (`delivery-auth/v1` / `delivery-ack/v1`), bounded optional `25 ms` advisory readiness (`readiness-probe/v1`), and standalone CLI (`whoami`, `peers`, `route`, `guide`, `compile`, `revoke`, `attach-provider`, `simulate-route`).
- **No legacy bloat:** Zero v3/v4/v5 product-card YAML formats, zero converters, zero public-key curve decoders, zero `--local-unsigned` ceremony, and zero resident directory daemon.

## Verification

All heavy Rust/Lean builds, tests, `rust-test proof-tree --strict-fspec --strict-shell-seam`, and benchmarks run offloaded on `<build-host>`:

```sh
RUST_TEST_REMOTE=<build-host> make rust-verify
RUST_TEST_REMOTE=<build-host> make verify-proof-tree
```

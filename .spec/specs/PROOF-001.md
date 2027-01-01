# PROOF-001: Lean 4 Code-in-Lean Proofs for Pulse Core (FSPEC-001..003, 18 Theorems)

<!-- spec-sync: key=PROOF-001 type=proof state=accepted rev_no=2 rev_id=rev_u3d7hgslh4pah5uzntb54ug5p4 -->

> **Key:** `PROOF-001` · **Type:** `proof` · **State:** `accepted` · **Support:** `supported` · **Revision:** `r2` (`rev_u3d7hgslh4pah5uzntb54ug5p4`)
> **Grounded On:** [FSPEC-001](./FSPEC-001.md), [FSPEC-002](./FSPEC-002.md), [FSPEC-003](./FSPEC-003.md)

## 1. Scope & Non-Goals

This proof specification (`PROOF-001`) establishes machine-checked Lean 4 verification for `FSPEC-001`, `FSPEC-002`, and `FSPEC-003` over the `#![no_std]` `#![forbid(unsafe_code)]` Rust crate `crates/pulse-core` using Charon/Aeneas extraction (`lean/PulseCore/PulseCore.lean`), pure functional specification (`lean/PulseCore/SpecModel.lean`), code-in-Lean refinement (`lean/PulseCore/Refinement.lean`), exported core theorems (`lean/PulseCore/Proofs.lean`), and transitive kernel axiom verification (`lean/PulseCore/CheckAxioms.lean`).

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 (RFC 2119 and RFC 8174).

### Scope
- Extraction of 100% of `crates/pulse-core` pure decision functions (15 public core entrypoints, 0 warnings, 0 errors, 0 Aeneas drift).
- Full functional equivalence proofs (`Refinement.lean`) equating every extracted Aeneas function (`pulse_core::visibility::*`, `pulse_core::supervision::*`, `pulse_core::landlord::*`, `pulse_core::routing::*`, `pulse_core::render::*`) with its pure Lean specification in `SpecModel.lean`.
- Exported Lean 4 theorems (`Proofs.lean`) covering all 18 normative `FSPEC-001..003` rules (`CP-VIS-001..004`, `CP-SUP-001..006`, `CP-RTE-001..008`) whose elaborated types directly reference the extracted Aeneas functions (`binding_kind = "direct_call"`).
- Kernel axiom gate (`CheckAxioms.lean`) verifying that all 18 exported theorems depend strictly on Lean standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `axiom`, zero `admit`, and zero `native_decide`.
- Strict reverse-call shell-seam audit (`--strict-fspec --strict-shell-seam`) verifying that `crates/pulse-cli` calls proven `pulse_core` decision entrypoints with zero unaudited dependent crates, zero uncalled direct proofs, and zero unproven core callers.

### Non-Goals
- Operating-system FFI (`LOCAL_PEERCRED`/`SO_PEERCRED`), descriptor-anchored filesystem custody, TOML/JSON parsing, and 25 ms Unix socket readiness probing belong strictly to `SPEC-001..004` and executable conformance suites `CONF-001..004` in `crates/pulse-cli`.
- Per-commit attestation digests (`commit_sha`, `proof_tree_sha256`, `verifier_sha256`) are recorded strictly in non-cyclic `PATT-*` records and MUST NOT be cycled into `FSPEC-*`, `SPEC-*`, or `PROOF-001`.

## 2. Terminology & Rules

- **Aeneas Drift (`0` required):** Fresh Charon + Aeneas extraction of `crates/pulse-core` MUST match tracked `lean/PulseCore/PulseCore.lean` byte-for-byte.
- **Direct-Call Binding:** Every exported theorem in `lean/PulseCore/Proofs.lean` MUST name the extracted Aeneas symbol listed in `lean/proof-manifest.json` (`binding_kind = "direct_call"`).
- **Zero-Warning Lean Build:** `lake build --wfail` over `PulseCore` MUST succeed with zero errors and zero warnings across all six modules (`PulseCore.PulseCore`, `PulseCore.SpecModel`, `PulseCore.Refinement`, `PulseCore.LandlordProofs`, `PulseCore.Proofs`, `PulseCore.CheckAxioms`).
- **Standard Axioms Only:** Every transitive dependency reported by `Lean.collectAxioms` across all 18 theorems MUST lie within `[propext, Classical.choice, Quot.sound]`.

## 3. State Machine & Verification Pipeline

1. **Extract:** Charon compiles `crates/pulse-core` to LLBC; Aeneas translates LLBC into `lean/PulseCore/PulseCore.lean` (15 public core entrypoints, 0 Aeneas drift).
2. **Refine:** `lean/PulseCore/Refinement.lean` proves total termination and input/output equality (`loop_eq_of_measure`) between each extracted Aeneas function and `lean/PulseCore/SpecModel.lean`.
3. **Prove:** `lean/PulseCore/Proofs.lean` proves all 18 `FSPEC-001..003` security and liveness properties over `SpecModel.lean` and transports them across `Refinement.lean` onto the extracted Aeneas symbols.
4. **Gate Axioms:** `lean/PulseCore/CheckAxioms.lean` runs `#eval` with `Lean.collectAxioms` over all 18 exported theorems and fails closed on any non-standard axiom.
5. **Audit Shell Seam & Emit Attestation:** `TOOL-001` (`rust-test proof-tree --strict-fspec --strict-shell-seam`) verifies zero Aeneas drift, zero Lean warnings, live Axiloom `spec_rev_id` freshness, 100% FSPEC coverage (`0` gaps, `0` FSPEC `conformance_only`), reverse-call shell-seam completeness, and full `CONF-001..004` execution.

## 4. Closed Contract & Refusal Codes

Verification MUST fail closed on any of the following conditions:
- `AENEAS_DRIFT`: regenerated `PulseCore.lean` differs from tracked file.
- `LAKE_BUILD_FAILED`: any Lean compilation error, `sorry`, or linter/deprecation warning.
- `AXIOM_VIOLATION`: any transitive axiom outside `[propext, Classical.choice, Quot.sound]`.
- `FSPEC_GAP` / `STRICT_FSPEC_VIOLATION`: any `FSPEC-001..003` rule unmapped or downgraded to `conformance_only`.
- `SHELL_SEAM_VIOLATION`: any unaudited dependent crate, uncalled direct proof, unproven called `pulse_core` function, or unwaived unresolved seam call.
- `ATTESTATION_DRIFT`: re-verified proof tree fails to match committed schema v3 attestation (`lean/proof-attestation.json`).

## 5. Honest Threat Model

- **Trusted Computing Base (TCB):** Rust compiler (`rustc`), Charon + Aeneas translator (`b434e6e8`), Lean 4.36.0 kernel, and pinned `rust-test` verifier binary (verified by SHA-256).
- **Residual Boundary Risks:** Bugs in `crates/pulse-cli` I/O, kernel peercred FFI, or OS filesystem permissions fall outside the Lean proof boundary and are mitigated through `CONF-001..004`, negative-case boundary testing, and independent security review.

## 6. Conformance & Theorem Matrix

| Rule ID | Spec | Rust Symbol (`crates/pulse-core`) | Aeneas Definition | Exported Lean Theorem (`PulseCore.Proofs`) |
| --- | --- | --- | --- | --- |
| `CP-VIS-001` | `FSPEC-001` | `pulse_core::visibility::effective_observe_mask` | `visibility.effective_observe_mask` | `default_deny` |
| `CP-VIS-002` | `FSPEC-001` | `pulse_core::visibility::can_observe` | `visibility.can_observe` | `projection_sound` |
| `CP-VIS-003` | `FSPEC-001` | `pulse_core::visibility::project_view` | `visibility.project_view` | `projection_complete` |
| `CP-VIS-004` | `FSPEC-001` | `pulse_core::visibility::project_view` | `visibility.project_view` | `hidden_graph_noninterference` |
| `CP-SUP-001` | `FSPEC-002` | `pulse_core::supervision::validate_supervision` | `supervision.validate_supervision` | `no_self_supervision` |
| `CP-SUP-002` | `FSPEC-002` | `pulse_core::supervision::validate_supervision` | `supervision.validate_supervision` | `accepted_graph_acyclic` |
| `CP-SUP-003` | `FSPEC-002` | `pulse_core::supervision::validate_policy` | `supervision.validate_policy` | `nonroot_has_authorized_escalation` |
| `CP-SUP-004` | `FSPEC-002` | `pulse_core::supervision::escalation_chain` | `supervision.escalation_chain` | `escalation_terminates` |
| `CP-RTE-001` | `FSPEC-003` | `pulse_core::routing::effective_message_mask` | `routing.effective_message_mask` | `message_implies_observe` |
| `CP-RTE-002` | `FSPEC-003` | `pulse_core::routing::check_route` | `routing.check_route` | `route_requires_grant` |
| `CP-RTE-003` | `FSPEC-003` | `pulse_core::routing::check_route` | `routing.check_route` | `guest_gateway_only` |
| `CP-RTE-004` | `FSPEC-003` | `pulse_core::render::validate_label` | `render.validate_label` | `projected_label_safe` |
| `CP-RTE-005` | `FSPEC-003` | `pulse_core::render::render_guide_block` | `render.render_guide_block` | `projection_bounded` |
| `CP-RTE-006` | `FSPEC-003` | `pulse_core::routing::check_local_route` | `routing.check_local_route` | `local_route_refines_full_route` |
| `CP-SUP-005` | `FSPEC-002` | `pulse_core::landlord::validate_landlords` | `landlord.validate_landlords` | `landlord_total_accountability` |
| `CP-SUP-006` | `FSPEC-002` | `pulse_core::landlord::resolve_effective_landlord` | `landlord.resolve_effective_landlord` | `landlord_inheritance_and_noninterference` |
| `CP-RTE-007` | `FSPEC-003` | `pulse_core::render::validate_contact_ascii` | `render.validate_contact_ascii` | `contact_ascii_safe` |
| `CP-RTE-008` | `FSPEC-003` | `pulse_core::render::render_guide_block_with_landlord` | `render.render_guide_block_with_landlord` | `projection_with_landlord_bounded` |

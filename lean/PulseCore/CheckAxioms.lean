import Lean
import PulseCore.Proofs

/-!
Kernel dependency gate for `PROOF-001` (`FSPEC-001`..`FSPEC-003`).
Check the transitive dependencies of every exported theorem, including its model and refinement lemmas.
-/

namespace PulseCore.CheckAxioms

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def requiredTheorems : List Name :=
  [ ``PulseCore.Proofs.default_deny
  , ``PulseCore.Proofs.projection_sound
  , ``PulseCore.Proofs.projection_complete
  , ``PulseCore.Proofs.hidden_graph_noninterference
  , ``PulseCore.Proofs.no_self_supervision
  , ``PulseCore.Proofs.accepted_graph_acyclic
  , ``PulseCore.Proofs.nonroot_has_authorized_escalation
  , ``PulseCore.Proofs.escalation_terminates
  , ``PulseCore.Proofs.message_implies_observe
  , ``PulseCore.Proofs.route_requires_grant
  , ``PulseCore.Proofs.guest_gateway_only
  , ``PulseCore.Proofs.projected_label_safe
  , ``PulseCore.Proofs.projection_bounded
  , ``PulseCore.Proofs.local_route_refines_full_route
  , ``PulseCore.Proofs.landlord_total_accountability
  , ``PulseCore.Proofs.landlord_inheritance_and_noninterference
  , ``PulseCore.Proofs.contact_ascii_safe
  , ``PulseCore.Proofs.projection_with_landlord_bounded
  ]

#eval show MetaM Unit from do
  for thm in requiredTheorems do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "Disallowed dependency {ax} in theorem {thm}"
  logInfo m!"CheckAxioms: {requiredTheorems.length} theorems use only standard axioms"

end PulseCore.CheckAxioms

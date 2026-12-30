//! Directed messaging masks, full-graph route adjudication, and caller-local
//! route refinement (`FSPEC-003`: `CP-RTE-001`..`CP-RTE-003`, `CP-RTE-006`).

use crate::types::{CoreError, PolicyGraph, RouteDecision, RouteMode, bit_of, has_bit};
use crate::visibility::effective_observe_mask;

/// Computes the effective bitmask of active non-self seats messageable by `caller`.
///
/// Guarantees `message => observe` and `!has_bit(msg, caller)` unconditionally.
pub fn effective_message_mask(g: &PolicyGraph, caller: u8) -> Result<u64, CoreError> {
    let obs = effective_observe_mask(g, caller)?;
    let caller_idx = caller as usize;
    Ok(obs & g.message_grants[caller_idx] & !bit_of(caller))
}

/// Adjudicates a directed route from `caller` to `target` over the full policy graph.
pub fn check_route(
    g: &PolicyGraph,
    caller: u8,
    target: u8,
) -> Result<RouteDecision, CoreError> {
    let obs = effective_observe_mask(g, caller)?;
    let msg = effective_message_mask(g, caller)?;
    if target == caller || target >= g.seat_count || !has_bit(obs, target) {
        Err(CoreError::AccessDenied)
    } else if !has_bit(msg, target) {
        Err(CoreError::RouteDenied)
    } else {
        let mode = if has_bit(g.is_guest, caller) {
            RouteMode::GatewayOnly
        } else if target == g.supervisors[caller as usize] {
            RouteMode::AskSupervisor
        } else {
            RouteMode::AskPeer
        };
        Ok(RouteDecision {
            caller,
            target,
            mode,
        })
    }
}

/// Adjudicates a directed route using only caller-local projected view facts.
pub fn check_local_route(
    caller_is_guest: bool,
    target_is_self: bool,
    target_matches_gateway: bool,
    target_is_supervisor: bool,
    target_observed: bool,
    target_messageable: bool,
) -> Result<RouteMode, CoreError> {
    if target_is_self {
        Err(CoreError::AccessDenied)
    } else if caller_is_guest {
        if target_matches_gateway && target_observed && target_messageable {
            Ok(RouteMode::GatewayOnly)
        } else {
            Err(CoreError::AccessDenied)
        }
    } else if !target_observed {
        Err(CoreError::AccessDenied)
    } else if !target_messageable {
        Err(CoreError::RouteDenied)
    } else if target_is_supervisor {
        Ok(RouteMode::AskSupervisor)
    } else {
        Ok(RouteMode::AskPeer)
    }
}

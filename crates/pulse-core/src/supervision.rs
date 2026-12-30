//! Supervision-graph acyclicity, full policy validation, and bounded escalation
//! chain resolution (`FSPEC-002`: `CP-SUP-001`..`CP-SUP-004`).

use crate::types::{
    CoreError, EscalationPath, MAX_SEATS, MAX_SEATS_U8, NO_SEAT, PolicyGraph, bit_of, check_caller,
    has_bit, valid_seat_mask,
};

pub(crate) fn check_supervisor_bounds(
    seat_count: u8,
    supervisors: &[u8; 64],
) -> Result<(), CoreError> {
    if seat_count == 0 || seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let count = seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        let seat = i as u8;
        let sup = supervisors[i];
        if sup != NO_SEAT && sup >= seat_count {
            return Err(CoreError::InvalidSupervisor);
        }
        if sup == seat {
            return Err(CoreError::SelfSupervision);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn walk_to_root(
    seat_count: u8,
    supervisors: &[u8; 64],
    start: u8,
) -> Result<u8, CoreError> {
    if seat_count == 0 || seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    if start >= seat_count {
        return Err(CoreError::InvalidSupervisor);
    }
    let mut cur = start;
    let mut steps: u8 = 0;
    while steps < seat_count {
        let parent = supervisors[cur as usize];
        if parent == NO_SEAT {
            return Ok(steps + 1);
        }
        if parent >= seat_count {
            return Err(CoreError::InvalidSupervisor);
        }
        if parent == cur {
            return Err(CoreError::SelfSupervision);
        }
        cur = parent;
        steps += 1;
    }
    Err(CoreError::SupervisionCycle)
}

pub(crate) fn check_supervisor_acyclic(
    seat_count: u8,
    supervisors: &[u8; 64],
) -> Result<(), CoreError> {
    if seat_count == 0 || seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let count = seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        walk_to_root(seat_count, supervisors, i as u8)?;
        i += 1;
    }
    Ok(())
}

/// Validates supervision-graph bounds, non-self supervision, and full acyclicity.
pub fn validate_supervision(seat_count: u8, supervisors: &[u8; 64]) -> Result<(), CoreError> {
    if seat_count == 0 || seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    check_supervisor_bounds(seat_count, supervisors)?;
    check_supervisor_acyclic(seat_count, supervisors)?;
    Ok(())
}

pub(crate) fn check_grant_bounds(g: &PolicyGraph, valid: u64) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let invalid = !valid;
    let count = g.seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        if (g.observe_grants[i] & invalid) != 0 || (g.message_grants[i] & invalid) != 0 {
            return Err(CoreError::PolicyCorrupt);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn check_message_implies_observe(g: &PolicyGraph) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let count = g.seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        if (g.message_grants[i] & !g.observe_grants[i]) != 0 {
            return Err(CoreError::MessageWithoutObserve);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn check_guest_rules(g: &PolicyGraph) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    if (g.is_guest & g.is_gateway) != 0 {
        return Err(CoreError::GuestDirectGrantForbidden);
    }
    let count = g.seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        let seat = i as u8;
        let sup = g.supervisors[i];
        if sup != NO_SEAT && has_bit(g.is_guest, sup) {
            return Err(CoreError::GuestDirectGrantForbidden);
        }
        if has_bit(g.is_guest, seat) {
            let gw = g.gateway_target[i];
            let gw_bit = bit_of(gw);
            if has_bit(g.revoked_mask, seat) {
                if (g.observe_grants[i] & !gw_bit) != 0 || (g.message_grants[i] & !gw_bit) != 0 {
                    return Err(CoreError::GuestDirectGrantForbidden);
                }
            } else if gw >= g.seat_count
                || gw == seat
                || !has_bit(g.is_gateway, gw)
                || has_bit(g.revoked_mask, gw)
                || g.observe_grants[i] != gw_bit
                || g.message_grants[i] != gw_bit
            {
                return Err(CoreError::GuestDirectGrantForbidden);
            }
        } else if g.gateway_target[i] != NO_SEAT {
            return Err(CoreError::GuestDirectGrantForbidden);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn check_supervisor_auth(g: &PolicyGraph) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let count = g.seat_count as usize;
    let mut i: usize = 0;
    while i < count {
        let seat = i as u8;
        if !has_bit(g.revoked_mask, seat) && !has_bit(g.is_guest, seat) {
            let p = g.supervisors[i];
            if p != NO_SEAT
                && (has_bit(g.revoked_mask, p)
                    || !has_bit(g.observe_grants[i], p)
                    || !has_bit(g.message_grants[i], p))
            {
                return Err(CoreError::SupervisorNotAuthorized);
            }
        }
        i += 1;
    }
    Ok(())
}

/// Validates full policy integrity, supervision acyclicity, guest isolation,
/// and active non-root supervisor authorization.
pub fn validate_policy(g: &PolicyGraph) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let valid = valid_seat_mask(g.seat_count);
    let invalid = !valid;
    if (g.is_guest & invalid) != 0
        || (g.is_gateway & invalid) != 0
        || (g.revoked_mask & invalid) != 0
    {
        return Err(CoreError::PolicyCorrupt);
    }
    check_grant_bounds(g, valid)?;
    validate_supervision(g.seat_count, &g.supervisors)?;
    check_message_implies_observe(g)?;
    check_guest_rules(g)?;
    check_supervisor_auth(g)?;
    Ok(())
}

pub(crate) fn walk_escalation_chain(
    g: &PolicyGraph,
    caller: u8,
) -> Result<EscalationPath, CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    if caller >= g.seat_count {
        return Err(CoreError::CallerUnknown);
    }
    let mut hops: [u8; MAX_SEATS] = [NO_SEAT; MAX_SEATS];
    let mut cur = caller;
    let mut len: u8 = 0;
    while len < g.seat_count {
        hops[len as usize] = cur;
        len += 1;
        let cur_idx = cur as usize;
        let p = g.supervisors[cur_idx];
        if p == NO_SEAT {
            return Ok(EscalationPath {
                hops,
                len,
                terminates_at_root: true,
                terminates_at_gateway: false,
            });
        }
        if p >= g.seat_count {
            return Err(CoreError::InvalidSupervisor);
        }
        if p == cur {
            return Err(CoreError::SelfSupervision);
        }
        if has_bit(g.is_guest, p) {
            return Err(CoreError::GuestDirectGrantForbidden);
        }
        if has_bit(g.revoked_mask, p)
            || !has_bit(g.observe_grants[cur_idx], p)
            || !has_bit(g.message_grants[cur_idx], p)
        {
            return Err(CoreError::SupervisorNotAuthorized);
        }
        cur = p;
    }
    Err(CoreError::SupervisionCycle)
}

/// Computes the bounded authorized escalation path for an active `caller`.
pub fn escalation_chain(g: &PolicyGraph, caller: u8) -> Result<EscalationPath, CoreError> {
    check_caller(g, caller)?;
    let caller_idx = caller as usize;
    if has_bit(g.is_guest, caller) {
        let gw = g.gateway_target[caller_idx];
        if gw < g.seat_count
            && gw != caller
            && has_bit(g.is_gateway, gw)
            && !has_bit(g.revoked_mask, gw)
            && has_bit(g.observe_grants[caller_idx], gw)
            && has_bit(g.message_grants[caller_idx], gw)
        {
            let mut hops: [u8; MAX_SEATS] = [NO_SEAT; MAX_SEATS];
            hops[0] = caller;
            hops[1] = gw;
            Ok(EscalationPath {
                hops,
                len: 2,
                terminates_at_root: false,
                terminates_at_gateway: true,
            })
        } else {
            Err(CoreError::GuestDirectGrantForbidden)
        }
    } else {
        walk_escalation_chain(g, caller)
    }
}

//! Default-deny directed visibility and canonical per-seat view projection
//! (`FSPEC-001`: `CP-VIS-001`..`CP-VIS-004`).

use crate::routing::effective_message_mask;
use crate::types::{
    CoreError, MAX_GUIDE_PEERS, MAX_GUIDE_PEERS_U8, MAX_SEATS, NO_SEAT, PolicyGraph, ProjectedView,
    bit_of, check_caller, has_bit, valid_seat_mask,
};

/// Computes the effective bitmask of active seats observable by `caller`.
///
/// Precedence: `SeatCountOutOfBounds` > `CallerUnknown` > `Revoked`.
pub fn effective_observe_mask(g: &PolicyGraph, caller: u8) -> Result<u64, CoreError> {
    check_caller(g, caller)?;
    let active = valid_seat_mask(g.seat_count) & !g.revoked_mask;
    let self_bit = bit_of(caller);
    let caller_idx = caller as usize;
    if has_bit(g.is_guest, caller) {
        let gw = g.gateway_target[caller_idx];
        if gw < g.seat_count
            && gw != caller
            && has_bit(g.is_gateway, gw)
            && has_bit(active, gw)
            && has_bit(g.observe_grants[caller_idx], gw)
        {
            Ok(self_bit | bit_of(gw))
        } else {
            Ok(self_bit)
        }
    } else {
        Ok((g.observe_grants[caller_idx] & active) | self_bit)
    }
}

/// Returns `Ok(true)` iff `caller` is active and authorized to observe `target`.
pub fn can_observe(g: &PolicyGraph, caller: u8, target: u8) -> Result<bool, CoreError> {
    let mask = effective_observe_mask(g, caller)?;
    Ok(has_bit(mask, target))
}

pub(crate) fn collect_guide_peers(peer_mask: u64) -> ([u8; MAX_GUIDE_PEERS], u8, u8) {
    let mut guide_peers: [u8; MAX_GUIDE_PEERS] = [NO_SEAT; MAX_GUIDE_PEERS];
    let mut visible_peer_count: u8 = 0;
    let mut guide_peer_count: u8 = 0;
    let mut i: usize = 0;
    while i < MAX_SEATS {
        let seat = i as u8;
        if has_bit(peer_mask, seat) {
            visible_peer_count += 1;
            if guide_peer_count < MAX_GUIDE_PEERS_U8 {
                guide_peers[guide_peer_count as usize] = seat;
                guide_peer_count += 1;
            }
        }
        i += 1;
    }
    (guide_peers, visible_peer_count, guide_peer_count)
}

/// Projects the caller-scoped noninterfering directory view for `caller`.
pub fn project_view(g: &PolicyGraph, caller: u8) -> Result<ProjectedView, CoreError> {
    let visible_mask = effective_observe_mask(g, caller)?;
    let messageable_mask = effective_message_mask(g, caller)?;
    let caller_is_guest = has_bit(g.is_guest, caller);
    let caller_idx = caller as usize;

    let (supervisor, gateway, peer_mask) = if caller_is_guest {
        let gw = g.gateway_target[caller_idx];
        let resolved_gw = if gw < g.seat_count
            && gw != caller
            && has_bit(g.is_gateway, gw)
            && !has_bit(g.revoked_mask, gw)
            && has_bit(visible_mask, gw)
        {
            gw
        } else {
            NO_SEAT
        };
        (NO_SEAT, resolved_gw, 0)
    } else {
        let raw_sup = g.supervisors[caller_idx];
        let resolved_sup =
            if raw_sup < g.seat_count && raw_sup != caller && has_bit(visible_mask, raw_sup) {
                raw_sup
            } else {
                NO_SEAT
            };
        let peers = visible_mask & !bit_of(caller) & !bit_of(resolved_sup);
        (resolved_sup, NO_SEAT, peers)
    };

    let (guide_peers, visible_peer_count, guide_peer_count) = collect_guide_peers(peer_mask);
    let peers_truncated = visible_peer_count > MAX_GUIDE_PEERS_U8;

    Ok(ProjectedView {
        caller,
        caller_is_guest,
        supervisor,
        gateway,
        visible_mask,
        peer_mask,
        messageable_mask,
        visible_peer_count,
        peers_truncated,
        guide_peers,
        guide_peer_count,
    })
}

//! Hierarchical human landlord validation and upward supervision-chain
//! inheritance (`FSPEC-002`: `CP-SUP-005`, `CP-SUP-006`).

use crate::supervision::validate_policy;
use crate::types::{
    CoreError, LandlordResolution, MAX_LANDLORDS_U8, MAX_SEATS, NO_LANDLORD, NO_SEAT, PolicyGraph,
    check_caller, has_bit,
};

pub(crate) fn walk_landlord(
    g: &PolicyGraph,
    landlord_count: u8,
    direct_landlords: &[u8; 64],
    seat: u8,
) -> Result<LandlordResolution, CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    if seat >= g.seat_count {
        return Err(CoreError::CallerUnknown);
    }
    let mut cur = seat;
    let mut found_landlord: u8 = NO_LANDLORD;
    let mut source_seat: u8 = NO_SEAT;
    let mut status: u8 = 0;
    let mut steps: u8 = 0;
    while steps < g.seat_count {
        if status == 0 {
            let cur_idx = cur as usize;
            let dl = direct_landlords[cur_idx];
            if dl != NO_LANDLORD {
                if dl < landlord_count {
                    found_landlord = dl;
                    source_seat = cur;
                    status = 1;
                } else {
                    status = 2;
                }
            } else if has_bit(g.is_guest, cur) {
                status = 3;
            } else {
                let sup = g.supervisors[cur_idx];
                if sup == NO_SEAT {
                    status = 3;
                } else if sup >= g.seat_count {
                    status = 4;
                } else if sup == cur {
                    status = 5;
                } else if has_bit(g.revoked_mask, sup) {
                    status = 6;
                } else {
                    cur = sup;
                }
            }
        }
        steps += 1;
    }
    if status == 1 {
        Ok(LandlordResolution {
            landlord: found_landlord,
            source_seat,
            inherited: source_seat != seat,
        })
    } else if status == 2 {
        Err(CoreError::LandlordUnknown)
    } else if status == 3 {
        Err(CoreError::LandlordMissing)
    } else if status == 4 {
        Err(CoreError::InvalidSupervisor)
    } else if status == 5 {
        Err(CoreError::SelfSupervision)
    } else if status == 6 {
        Err(CoreError::SupervisorNotAuthorized)
    } else {
        Err(CoreError::SupervisionCycle)
    }
}

/// Resolves the effective human landlord for active `seat` by walking upward
/// along the supervision hierarchy (`seat -> supervisor -> ... -> root`),
/// stopping at the first explicit assignment. Active guests never inherit.
pub fn resolve_effective_landlord(
    g: &PolicyGraph,
    landlord_count: u8,
    direct_landlords: &[u8; 64],
    seat: u8,
) -> Result<LandlordResolution, CoreError> {
    check_caller(g, seat)?;
    if landlord_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::PolicyCorrupt);
    }
    walk_landlord(g, landlord_count, direct_landlords, seat)
}

pub(crate) fn check_direct_landlord_table(
    seat_count: u8,
    landlord_count: u8,
    direct_landlords: &[u8; 64],
) -> Result<(), CoreError> {
    if seat_count == 0 || seat_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    if landlord_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::PolicyCorrupt);
    }
    let count = seat_count as usize;
    let mut err_code: u8 = 0;
    let mut i: usize = 0;
    while i < MAX_SEATS {
        if err_code == 0 {
            let dl = direct_landlords[i];
            if i < count {
                if dl != NO_LANDLORD && dl >= landlord_count {
                    err_code = 1;
                }
            } else if dl != NO_LANDLORD {
                err_code = 2;
            }
        }
        i += 1;
    }
    if err_code == 1 {
        Err(CoreError::LandlordUnknown)
    } else if err_code == 2 {
        Err(CoreError::PolicyCorrupt)
    } else {
        Ok(())
    }
}

#[allow(clippy::redundant_pattern_matching)]
pub(crate) fn check_all_active_landlords(
    g: &PolicyGraph,
    landlord_count: u8,
    direct_landlords: &[u8; 64],
) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::SeatCountOutOfBounds);
    }
    let count = g.seat_count as usize;
    let mut first_err: Result<(), CoreError> = Ok(());
    let mut i: usize = 0;
    while i < count {
        if let Ok(()) = first_err {
            let seat = i as u8;
            if !has_bit(g.revoked_mask, seat)
                && let Err(e) =
                    resolve_effective_landlord(g, landlord_count, direct_landlords, seat)
            {
                first_err = Err(e);
            }
        }
        i += 1;
    }
    first_err
}

/// Validates full policy integrity, landlord-table bounds, and mandatory
/// effective landlord resolution for every active seat.
pub fn validate_landlords(
    g: &PolicyGraph,
    landlord_count: u8,
    direct_landlords: &[u8; 64],
) -> Result<(), CoreError> {
    validate_policy(g)?;
    if landlord_count > MAX_LANDLORDS_U8 {
        return Err(CoreError::PolicyCorrupt);
    }
    check_direct_landlord_table(g.seat_count, landlord_count, direct_landlords)?;
    check_all_active_landlords(g, landlord_count, direct_landlords)?;
    Ok(())
}

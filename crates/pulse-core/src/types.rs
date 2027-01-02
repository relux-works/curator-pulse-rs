//! Core closed types, bounds, sentinels, refusal codes, and total bitwise
//! helpers (`FSPEC-001`..`FSPEC-003`).

pub const MAX_SEATS: usize = 64;
pub const MAX_LANDLORDS: usize = 64;
pub const MAX_GUIDE_PEERS: usize = 6;
pub const MAX_GUIDE_BYTES: usize = 1024;
pub const MAX_LABEL_BYTES: usize = 64;
pub const MAX_CONTACT_BYTES: usize = 128;
pub const NO_SEAT: u8 = 0xFF;
pub const NO_LANDLORD: u8 = 0xFF;

pub(crate) const MAX_SEATS_U8: u8 = 64;
pub(crate) const MAX_LANDLORDS_U8: u8 = 64;
pub(crate) const MAX_GUIDE_PEERS_U8: u8 = 6;
pub(crate) const MAX_U64: u64 = 0xFFFF_FFFF_FFFF_FFFF;

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub enum CoreError {
    SeatCountOutOfBounds,
    CallerUnknown,
    Revoked,
    InvalidSupervisor,
    SelfSupervision,
    SupervisionCycle,
    PolicyCorrupt,
    MessageWithoutObserve,
    GuestDirectGrantForbidden,
    SupervisorNotAuthorized,
    AccessDenied,
    RouteDenied,
    LabelInvalid,
    RenderBudgetExceeded,
    LandlordMissing,
    LandlordUnknown,
    ContactInvalid,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub enum RouteMode {
    AskSupervisor,
    AskPeer,
    GatewayOnly,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct PolicyGraph {
    pub seat_count: u8,
    pub supervisors: [u8; 64],
    pub is_guest: u64,
    pub is_gateway: u64,
    pub observe_grants: [u64; 64],
    pub message_grants: [u64; 64],
    pub gateway_target: [u8; 64],
    pub revoked_mask: u64,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct ProjectedView {
    pub caller: u8,
    pub caller_is_guest: bool,
    pub supervisor: u8,
    pub gateway: u8,
    pub visible_mask: u64,
    pub peer_mask: u64,
    pub messageable_mask: u64,
    pub visible_peer_count: u8,
    pub peers_truncated: bool,
    pub guide_peers: [u8; 6],
    pub guide_peer_count: u8,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct EscalationPath {
    pub hops: [u8; 64],
    pub len: u8,
    pub terminates_at_root: bool,
    pub terminates_at_gateway: bool,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct RouteDecision {
    pub caller: u8,
    pub target: u8,
    pub mode: RouteMode,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct LabelBuf {
    pub bytes: [u8; 64],
    pub len: u8,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct ContactBuf {
    pub bytes: [u8; 128],
    pub len: u8,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct LandlordResolution {
    pub landlord: u8,
    pub source_seat: u8,
    pub inherited: bool,
}

#[cfg_attr(feature = "debug", derive(Debug, PartialEq, Eq))]
#[derive(Clone, Copy)]
pub struct RenderedGuide {
    pub buf: [u8; 1024],
    pub len: u16,
    pub peer_count: u8,
}

pub(crate) fn bit_of(idx: u8) -> u64 {
    if idx >= MAX_SEATS_U8 {
        0
    } else {
        1u64 << idx
    }
}

pub(crate) fn has_bit(mask: u64, idx: u8) -> bool {
    if idx >= MAX_SEATS_U8 {
        false
    } else {
        ((mask >> idx) & 1) != 0
    }
}

pub(crate) fn valid_seat_mask(count: u8) -> u64 {
    if count == 0 {
        0
    } else if count >= MAX_SEATS_U8 {
        MAX_U64
    } else {
        (1u64 << count) - 1
    }
}

pub(crate) fn check_caller(g: &PolicyGraph, caller: u8) -> Result<(), CoreError> {
    if g.seat_count == 0 || g.seat_count > MAX_SEATS_U8 {
        Err(CoreError::SeatCountOutOfBounds)
    } else if caller >= g.seat_count {
        Err(CoreError::CallerUnknown)
    } else if has_bit(g.revoked_mask, caller) {
        Err(CoreError::Revoked)
    } else {
        Ok(())
    }
}

use std::fmt;

use pulse_core::CoreError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AppError {
    Usage,
    InputCustody,
    InputTooLarge,
    TopologyInvalid,
    PolicyInvalid,
    LandlordMissing,
    LandlordUnknown,
    LandlordInvalid,
    DuplicateSeat,
    DuplicateGrant,
    UnknownSeatRef,
    SeatCountOutOfBounds,
    SelfSupervision,
    SupervisionCycle,
    MessageWithoutObserve,
    GuestDirectGrantForbidden,
    SupervisorNotAuthorized,
    LabelInvalid,
    RenderBudgetExceeded,
    GenerationRollback,
    AtomicPublishFailed,
    OsPrincipal,
    CallerUnknown,
    CallerAmbiguous,
    PrincipalMismatch,
    ViewInvalid,
    Revoked,
    AccessDenied,
    RouteDenied,
    IsolationRequired,
    DeliveryInvalid,
    AttachInvalid,
    IoFailed,
}

impl AppError {
    pub const fn code(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::InputCustody => "input_custody",
            Self::InputTooLarge => "input_too_large",
            Self::TopologyInvalid => "topology_invalid",
            Self::PolicyInvalid => "policy_invalid",
            Self::LandlordMissing => "landlord_missing",
            Self::LandlordUnknown => "landlord_unknown",
            Self::LandlordInvalid => "landlord_invalid",
            Self::DuplicateSeat => "duplicate_seat",
            Self::DuplicateGrant => "duplicate_grant",
            Self::UnknownSeatRef => "unknown_seat_ref",
            Self::SeatCountOutOfBounds => "seat_count_out_of_bounds",
            Self::SelfSupervision => "self_supervision",
            Self::SupervisionCycle => "supervision_cycle",
            Self::MessageWithoutObserve => "message_without_observe",
            Self::GuestDirectGrantForbidden => "guest_direct_grant_forbidden",
            Self::SupervisorNotAuthorized => "supervisor_not_authorized",
            Self::LabelInvalid => "label_invalid",
            Self::RenderBudgetExceeded => "render_budget_exceeded",
            Self::GenerationRollback => "generation_rollback",
            Self::AtomicPublishFailed => "atomic_publish_failed",
            Self::OsPrincipal => "os_principal",
            Self::CallerUnknown => "caller_unknown",
            Self::CallerAmbiguous => "caller_ambiguous",
            Self::PrincipalMismatch => "principal_mismatch",
            Self::ViewInvalid => "view_invalid",
            Self::Revoked => "revoked",
            Self::AccessDenied => "access_denied",
            Self::RouteDenied => "route_denied",
            Self::IsolationRequired => "isolation_required",
            Self::DeliveryInvalid => "delivery_invalid",
            Self::AttachInvalid => "attach_invalid",
            Self::IoFailed => "io_failed",
        }
    }

    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Usage => 2,
            _ => 1,
        }
    }
}

impl fmt::Display for AppError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ERR {}", self.code())
    }
}

impl std::error::Error for AppError {}

impl From<CoreError> for AppError {
    fn from(err: CoreError) -> Self {
        match err {
            CoreError::SeatCountOutOfBounds => Self::SeatCountOutOfBounds,
            CoreError::CallerUnknown => Self::CallerUnknown,
            CoreError::Revoked => Self::Revoked,
            CoreError::InvalidSupervisor => Self::TopologyInvalid,
            CoreError::SelfSupervision => Self::SelfSupervision,
            CoreError::SupervisionCycle => Self::SupervisionCycle,
            CoreError::PolicyCorrupt => Self::PolicyInvalid,
            CoreError::MessageWithoutObserve => Self::MessageWithoutObserve,
            CoreError::GuestDirectGrantForbidden => Self::GuestDirectGrantForbidden,
            CoreError::SupervisorNotAuthorized => Self::SupervisorNotAuthorized,
            CoreError::AccessDenied => Self::AccessDenied,
            CoreError::RouteDenied => Self::RouteDenied,
            CoreError::LabelInvalid => Self::LabelInvalid,
            CoreError::RenderBudgetExceeded => Self::RenderBudgetExceeded,
            CoreError::LandlordMissing => Self::LandlordMissing,
            CoreError::LandlordUnknown => Self::LandlordUnknown,
            CoreError::ContactInvalid => Self::LandlordInvalid,
        }
    }
}

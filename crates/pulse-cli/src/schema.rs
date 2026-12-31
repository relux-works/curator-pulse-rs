use std::collections::BTreeMap;

use pulse_core::{LabelBuf, MAX_LABEL_BYTES, RouteMode};
use serde::{Deserialize, Serialize};

use crate::error::AppError;

pub const SCHEMA_TOPOLOGY_EXPORT: &str = "topology-export/v1";
pub const SCHEMA_PULSE_POLICY: &str = "pulse-policy/v1";
pub const SCHEMA_DIRECTORY_VIEW: &str = "directory-view/v1";
pub const SCHEMA_DIRECTORY_REVOKED: &str = "directory-revoked/v1";
pub const SCHEMA_STORE_CURRENT: &str = "store-current/v1";
pub const SCHEMA_REVOCATIONS: &str = "revocations/v1";
pub const SCHEMA_GENERATION_META: &str = "generation-meta/v1";
pub const SCHEMA_DELIVERY_AUTH: &str = "delivery-auth/v1";
pub const SCHEMA_DELIVERY_ACK: &str = "delivery-ack/v1";
pub const PROTOCOL_READINESS_PROBE: &str = "readiness-probe/v1";
pub const PROTOCOL_ATTACHMENT_PROVIDER: &str = "attachment-provider/v1";
pub const PROVIDER_NAME: &str = "curator-pulse";
pub const SLOT_DIRECTORY: &str = "directory";
pub const ROUTE_MODE_GATEWAY_ONLY: &str = "gateway_only";

pub const MAX_POLICY_FILE_BYTES: usize = 262_144;
pub const MAX_ATTACH_STDIN_BYTES: usize = 65_536;
pub const MAX_ATTACH_STDOUT_BYTES: usize = 65_536;
pub const MAX_DELIVERY_ACK_BYTES: usize = 4_096;
pub const MAX_READINESS_FRAME_BYTES: usize = 4_096;
pub const MAX_READINESS_TARGETS: usize = 16;
pub const MAX_DOMAINS_PER_SEAT: usize = 8;
pub const MAX_TOOLS_PER_SEAT: usize = 8;

/// Convert a UTF-8 label string into a validated `pulse_core::LabelBuf`.
/// Enforces `s.len() <= 64` BEFORE copying bytes into `LabelBuf` and
/// delegates grammar enforcement strictly to `pulse_core::render::validate_label`.
pub fn label_from_str(s: &str) -> Result<LabelBuf, AppError> {
    let raw = s.as_bytes();
    if raw.len() > MAX_LABEL_BYTES {
        return Err(AppError::LabelInvalid);
    }
    let mut bytes = [0u8; MAX_LABEL_BYTES];
    bytes[..raw.len()].copy_from_slice(raw);
    let len = u8::try_from(raw.len()).map_err(|_| AppError::LabelInvalid)?;
    let buf = LabelBuf { bytes, len };
    pulse_core::render::validate_label(&buf).map_err(AppError::from)?;
    Ok(buf)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SeatClass {
    Operator,
    Lead,
    Worker,
    Guest,
    Gateway,
}

impl SeatClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Operator => "operator",
            Self::Lead => "lead",
            Self::Worker => "worker",
            Self::Guest => "guest",
            Self::Gateway => "gateway",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TopologySeat {
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub supervisor: Option<String>,
    pub class: SeatClass,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TopologyExport {
    pub schema: String,
    pub generation: u64,
    pub seats: Vec<TopologySeat>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionClass {
    Owner,
    SameUidLead,
    IsolatedWorker,
    Guest,
}

impl ExecutionClass {
    pub const fn trust_boundary(self) -> &'static str {
        match self {
            Self::Owner => "owner_admin",
            Self::SameUidLead => "same_uid_cooperative",
            Self::IsolatedWorker => "os_uid_isolated",
            Self::Guest => "os_uid_guest",
        }
    }

    pub const fn adversarial_isolation(self) -> bool {
        matches!(self, Self::IsolatedWorker | Self::Guest)
    }

    pub const fn matches_seat_class(self, seat_class: SeatClass) -> bool {
        match self {
            Self::Owner => matches!(seat_class, SeatClass::Operator),
            Self::SameUidLead | Self::IsolatedWorker => {
                matches!(
                    seat_class,
                    SeatClass::Lead | SeatClass::Worker | SeatClass::Gateway
                )
            }
            Self::Guest => matches!(seat_class, SeatClass::Guest),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrantEntry {
    pub from: String,
    pub to: String,
    pub observe: bool,
    pub message: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayBinding {
    pub guest: String,
    pub gateway: String,
    pub alias: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrincipalBinding {
    pub uid: u32,
    pub seat: String,
    pub execution_class: ExecutionClass,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PulsePolicy {
    pub schema: String,
    pub policy_generation: u64,
    #[serde(default)]
    pub revoked: Vec<String>,
    #[serde(default)]
    pub contours: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub domains: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub tools: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub grants: Vec<GrantEntry>,
    #[serde(default)]
    pub gateways: Vec<GatewayBinding>,
    #[serde(default)]
    pub principals: Vec<PrincipalBinding>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Readiness {
    Unknown,
    Ready,
    Busy,
    Offline,
}

impl Readiness {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::Ready => "ready",
            Self::Busy => "busy",
            Self::Offline => "offline",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallerSummary {
    pub seat: String,
    pub class: SeatClass,
    pub trust_boundary: String,
    pub adversarial_isolation: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayView {
    pub alias: String,
    pub route_mode: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerEntry {
    pub seat: String,
    pub domains: Vec<String>,
    pub tools: Vec<String>,
    pub can_message: bool,
    pub readiness: Readiness,
}

/// Noninterfering per-seat projection (`directory-view/v1`).
/// Strictly omits global `policy_generation` and internal gateway seat IDs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryView {
    pub schema: String,
    pub caller: CallerSummary,
    pub supervisor: Option<String>,
    pub gateway: Option<GatewayView>,
    pub peers: Vec<PeerEntry>,
    pub visible_peer_count: usize,
    pub guide_peers_truncated: bool,
    pub guide_block: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryRevoked {
    pub schema: String,
    pub seat: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreCurrent {
    pub schema: String,
    pub active_generation: u64,
    pub generation_dir: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RevocationLedger {
    pub schema: String,
    pub revocation_epoch: u64,
    pub revoked_seats: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetaSeatRecord {
    pub id: String,
    pub index: u8,
    pub class: SeatClass,
    pub supervisor: Option<String>,
    pub revoked: bool,
    pub gateway_alias: Option<String>,
    pub gateway_target: Option<String>,
    pub contours: Vec<String>,
}

/// Owner-only global generation metadata (`0o600`), never exposed to agent views.
/// Stores pre-withholding policy grant bitmasks per seat index so worst-case
/// 64-seat x 4,032-grant generations fit comfortably within `MAX_POLICY_FILE_BYTES` (256 KiB).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GenerationMeta {
    pub schema: String,
    pub policy_generation: u64,
    pub topology_generation: u64,
    pub seats: Vec<MetaSeatRecord>,
    pub raw_observe_masks: Vec<u64>,
    pub raw_message_masks: Vec<u64>,
    pub principals: Vec<PrincipalBinding>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WireRouteMode {
    AskSupervisor,
    AskPeer,
    GatewayOnly,
}

impl From<RouteMode> for WireRouteMode {
    fn from(mode: RouteMode) -> Self {
        match mode {
            RouteMode::AskSupervisor => Self::AskSupervisor,
            RouteMode::AskPeer => Self::AskPeer,
            RouteMode::GatewayOnly => Self::GatewayOnly,
        }
    }
}

impl WireRouteMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AskSupervisor => "ask_supervisor",
            Self::AskPeer => "ask_peer",
            Self::GatewayOnly => "gateway_only",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DeliveryRefusalCode {
    CallerUnknown,
    CallerAmbiguous,
    Revoked,
    AccessDenied,
    RouteDenied,
    IsolationRequired,
    PolicyUnavailable,
    DeliveryRejected,
}

impl DeliveryRefusalCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CallerUnknown => "caller_unknown",
            Self::CallerAmbiguous => "caller_ambiguous",
            Self::Revoked => "revoked",
            Self::AccessDenied => "access_denied",
            Self::RouteDenied => "route_denied",
            Self::IsolationRequired => "isolation_required",
            Self::PolicyUnavailable => "policy_unavailable",
            Self::DeliveryRejected => "delivery_rejected",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeliveryAuthDecision {
    pub schema: String,
    pub caller: Option<String>,
    pub target: String,
    pub request_id: String,
    pub bound_generation: u64,
    pub revocation_epoch: u64,
    pub permitted: bool,
    pub mode: Option<WireRouteMode>,
    pub refusal_code: Option<DeliveryRefusalCode>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DeliveryAckStatus {
    Accepted,
    Refused,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeliveryAck {
    pub schema: String,
    pub status: DeliveryAckStatus,
    pub correlation_id: Option<String>,
    pub refusal_code: Option<DeliveryRefusalCode>,
}

pub fn is_valid_correlation_id(id: &str) -> bool {
    let bytes = id.as_bytes();
    (8..=64).contains(&bytes.len())
        && bytes
            .iter()
            .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'-'))
}

pub fn parse_and_validate_delivery_ack(bytes: &[u8]) -> Result<DeliveryAck, AppError> {
    if bytes.len() > MAX_DELIVERY_ACK_BYTES {
        return Err(AppError::InputTooLarge);
    }
    let ack: DeliveryAck = serde_json::from_slice(bytes).map_err(|_| AppError::DeliveryInvalid)?;
    if ack.schema != SCHEMA_DELIVERY_ACK {
        return Err(AppError::DeliveryInvalid);
    }
    match ack.status {
        DeliveryAckStatus::Accepted => {
            if ack.refusal_code.is_some() {
                return Err(AppError::DeliveryInvalid);
            }
            let Some(cid) = ack.correlation_id.as_deref() else {
                return Err(AppError::DeliveryInvalid);
            };
            if !is_valid_correlation_id(cid) {
                return Err(AppError::DeliveryInvalid);
            }
        }
        DeliveryAckStatus::Refused => {
            if ack.correlation_id.is_some() || ack.refusal_code.is_none() {
                return Err(AppError::DeliveryInvalid);
            }
        }
    }
    Ok(ack)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReadinessProbeRequest {
    pub protocol: String,
    pub targets: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReadinessProbeResponse {
    pub protocol: String,
    pub statuses: BTreeMap<String, Readiness>,
}

/// Exact `SPEC-025` `attachment-provider/v1` status enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum AttachmentStatus {
    Ok,
    Degraded,
    Unavailable,
}

impl AttachmentStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::Degraded => "degraded",
            Self::Unavailable => "unavailable",
        }
    }
}

/// Exact `SPEC-025` `attachment-provider/v1` diagnostic payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttachmentDiagnostic {
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
}

impl AttachmentDiagnostic {
    pub fn new(
        code: impl Into<String>,
        message: impl Into<String>,
        hint: Option<String>,
    ) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            hint,
        }
    }

    pub fn is_valid(&self) -> bool {
        let code_ok = !self.code.trim().is_empty() && self.code.trim() == self.code;
        let msg_ok = !self.message.trim().is_empty() && self.message.trim() == self.message;
        let hint_ok = self
            .hint
            .as_deref()
            .is_none_or(|h| !h.trim().is_empty() && h.trim() == h);
        code_ok && msg_ok && hint_ok
    }
}

/// Exact `SPEC-025` 8-field closed `AttachmentRequest`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttachmentRequest {
    pub protocol: String,
    pub op: String,
    pub slot: String,
    pub seat: String,
    pub profile: String,
    pub workspace: String,
    pub session_dir: String,
    pub params: BTreeMap<String, String>,
}

/// Exact `SPEC-025` 7-field closed `AttachmentResponse` (`env` ALWAYS `{}`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttachmentResponse {
    pub protocol: String,
    pub provider: String,
    pub status: AttachmentStatus,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    #[serde(default)]
    pub warnings: Vec<AttachmentDiagnostic>,
    #[serde(default)]
    pub error: Option<AttachmentDiagnostic>,
    #[serde(default)]
    pub ingress: bool,
}

impl AttachmentResponse {
    pub fn validate(&self) -> Result<(), AppError> {
        if self.protocol != PROTOCOL_ATTACHMENT_PROVIDER
            || self.provider != PROVIDER_NAME
            || !self.env.is_empty()
            || self.ingress
        {
            return Err(AppError::AttachInvalid);
        }
        if self.warnings.iter().any(|w| !w.is_valid()) {
            return Err(AppError::AttachInvalid);
        }
        if let Some(err) = &self.error
            && !err.is_valid()
        {
            return Err(AppError::AttachInvalid);
        }
        if self.status == AttachmentStatus::Unavailable && self.error.is_none() {
            return Err(AppError::AttachInvalid);
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LocalRouteOutput {
    pub caller: String,
    pub target: String,
    pub permitted: bool,
    pub mode: WireRouteMode,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SimulateRouteOutput {
    pub authoritative: bool,
    pub caller: String,
    pub target: String,
    pub permitted: bool,
    pub mode: Option<WireRouteMode>,
    pub refusal_code: Option<String>,
}

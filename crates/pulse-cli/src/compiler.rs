use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use pulse_core::{
    ContactBuf, LabelBuf, LandlordResolution, MAX_GUIDE_BYTES, MAX_GUIDE_PEERS, MAX_LABEL_BYTES,
    MAX_SEATS, NO_LANDLORD, NO_SEAT, PolicyGraph, ProjectedView,
};
use serde::{Deserialize, Serialize};

use crate::custody::{
    DirHandle, read_regular_file_anchored, read_view_file_anchored, validate_single_component,
};
use crate::error::AppError;
use crate::peercred::VerifiedPeerUid;
use crate::schema::{
    CallerSummary, ChannelEndpoint, ChannelKind, DeliveryAuthDecision, DeliveryRefusalCode,
    DirectoryRevoked, DirectoryView, DirectoryViewV1, DirectoryViewV2, DirectoryViewV3,
    ExecutionClass, GatewayView, GenerationMeta, LandlordCardInput, LandlordChannel,
    LandlordQueryOutput, LandlordView, LocalRouteOutput, MAX_CHANNELS_PER_SEAT,
    MAX_COMPILE_REVOCATIONS_BYTES, MAX_DOMAINS_PER_SEAT, MAX_LANDLORDS, MAX_LANDLORD_NAME_BYTES,
    MAX_LANDLORD_ROLE_BYTES, MAX_POLICY_FILE_BYTES, MAX_TOOLS_PER_SEAT, MetaSeatRecord, PeerEntry,
    PrincipalBinding, PulsePolicy, ROUTE_MODE_GATEWAY_ONLY, Readiness, ReinstatementEntry,
    RevocationLedger, SCHEMA_DELIVERY_AUTH, SCHEMA_DIRECTORY_REVOKED, SCHEMA_DIRECTORY_VIEW_V1,
    SCHEMA_DIRECTORY_VIEW_V2, SCHEMA_DIRECTORY_VIEW_V3, SCHEMA_GENERATION_META,
    SCHEMA_PULSE_POLICY, SCHEMA_REVOCATIONS, SCHEMA_STORE_CURRENT, SCHEMA_TOPOLOGY_EXPORT,
    SeatClass, SimulateRouteOutput, StoreCurrent, TopologyExport, WireRouteMode, contact_from_str,
    from_json_slice_strict, label_from_str, normalize_gateway_channels,
    normalize_landlord_channels, normalize_seat_channels, validate_channel_list_order_unique,
    validate_gateway_channel_endpoint, validate_landlord_display_text,
    validate_seat_channel_endpoint, validate_wire_gateway_channels_v3, validate_wire_landlord_view,
    validate_wire_seat_channels_v3,
};

static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);
const VIEW_PENDING_MARKER: &str = ".view.pending";

const EMPTY_LABEL: LabelBuf = LabelBuf {
    bytes: [0u8; MAX_LABEL_BYTES],
    len: 0,
};

/// Determine whether a seat executes in the cooperative same-UID boundary
/// (either explicitly bound as `SameUidLead`, or an unbound non-Operator
/// non-Guest fallback seat classified as `same_uid_cooperative`).
fn is_cooperative_seat(seat_class: SeatClass, binding: Option<&PrincipalBinding>) -> bool {
    match binding {
        Some(b) => b.execution_class == ExecutionClass::SameUidLead,
        None => matches!(
            seat_class,
            SeatClass::Lead | SeatClass::Worker | SeatClass::Gateway
        ),
    }
}

/// Shared restricted-target predicate for cooperative seats (`SameUidLead` and
/// unbound cooperative fallback seats) used across projection compilation,
/// delivery authorization, and legacy `v1` store reconciliation/revocation.
fn is_restricted_for_cooperative_seat(
    caller_class: SeatClass,
    caller_binding: Option<&PrincipalBinding>,
    caller_contours: &BTreeSet<&str>,
    target_contours: &BTreeSet<&str>,
    target_class: SeatClass,
    target_isolated: bool,
) -> bool {
    if !is_cooperative_seat(caller_class, caller_binding) {
        return false;
    }
    let explicit_same_uid_lead =
        caller_binding.is_some_and(|p| p.execution_class == ExecutionClass::SameUidLead);
    let crosses_contour = (explicit_same_uid_lead
        || !caller_contours.is_empty()
        || !target_contours.is_empty())
        && (caller_contours.is_empty()
            || target_contours.is_empty()
            || !target_contours.is_subset(caller_contours));
    target_isolated
        || crosses_contour
        || matches!(target_class, SeatClass::Guest | SeatClass::Gateway)
}

#[derive(Debug, Clone)]
pub struct CompiledSeat {
    pub id: String,
    pub index: u8,
    pub class: SeatClass,
    pub supervisor: Option<String>,
    pub revoked: bool,
    pub gateway_alias: Option<String>,
    pub gateway_target: Option<String>,
    pub contours: Vec<String>,
    pub view: Option<DirectoryView>,
}

#[derive(Debug, Clone)]
pub struct CompiledPolicy {
    pub policy_generation: u64,
    pub topology_generation: u64,
    pub graph: PolicyGraph,
    pub seats: Vec<CompiledSeat>,
    pub seat_index: BTreeMap<String, u8>,
    pub raw_observe_masks: Vec<u64>,
    pub raw_message_masks: Vec<u64>,
    pub principals: Vec<PrincipalBinding>,
    pub revoked_seats: Vec<String>,
    pub reinstatements: Vec<ReinstatementEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CompileSummary {
    pub status: &'static str,
    pub active_generation: u64,
    pub seat_count: usize,
    pub revoked_count: usize,
}

fn bit_of(idx: u8) -> u64 {
    if usize::from(idx) >= MAX_SEATS {
        0
    } else {
        1u64 << idx
    }
}

fn has_bit(mask: u64, idx: u8) -> bool {
    usize::from(idx) < MAX_SEATS && ((mask >> idx) & 1) != 0
}

fn render_guide_string(
    proj: &ProjectedView,
    caller_label: &LabelBuf,
    escalation_label: &LabelBuf,
    peer_labels: &[LabelBuf; MAX_GUIDE_PEERS],
) -> Result<String, AppError> {
    let rendered =
        pulse_core::render::render_guide_block(proj, caller_label, escalation_label, peer_labels)
            .map_err(AppError::from)?;
    let len = usize::from(rendered.len);
    if len > MAX_GUIDE_BYTES {
        return Err(AppError::RenderBudgetExceeded);
    }
    let text = std::str::from_utf8(&rendered.buf[..len]).map_err(|_| AppError::ViewInvalid)?;
    Ok(text.to_string())
}

fn render_guide_string_with_landlord(
    proj: &ProjectedView,
    caller_label: &LabelBuf,
    escalation_label: &LabelBuf,
    peer_labels: &[LabelBuf; MAX_GUIDE_PEERS],
    landlord_label: &LabelBuf,
    primary_contact: &ContactBuf,
) -> Result<String, AppError> {
    let rendered = pulse_core::render::render_guide_block_with_landlord(
        proj,
        caller_label,
        escalation_label,
        peer_labels,
        landlord_label,
        primary_contact,
    )
    .map_err(AppError::from)?;
    let len = usize::from(rendered.len);
    if len > MAX_GUIDE_BYTES {
        return Err(AppError::RenderBudgetExceeded);
    }
    let text = std::str::from_utf8(&rendered.buf[..len]).map_err(|_| AppError::ViewInvalid)?;
    Ok(text.to_string())
}

struct CompiledLandlord {
    id: String,
    id_label: LabelBuf,
    display_name: String,
    role: Option<String>,
    cooperative_shared: bool,
    preferred_channel: LandlordChannel,
    primary_contact_buf: ContactBuf,
    channels: Vec<LandlordChannel>,
}

fn landlord_text_fields_lower(card: &CompiledLandlord) -> Vec<String> {
    let mut fields = Vec::with_capacity(3 + card.channels.len());
    fields.push(card.id.to_ascii_lowercase());
    fields.push(card.display_name.to_ascii_lowercase());
    if let Some(role) = &card.role {
        fields.push(role.to_ascii_lowercase());
    }
    for ch in &card.channels {
        fields.push(ch.target.to_ascii_lowercase());
    }
    fields
}

fn build_landlord_view(
    card: &CompiledLandlord,
    inherited: bool,
    source_seat: Option<String>,
) -> LandlordView {
    LandlordView {
        id: card.id.clone(),
        display_name: card.display_name.clone(),
        role: card.role.clone(),
        preferred_channel: card.preferred_channel.clone(),
        channels: card.channels.clone(),
        inherited,
        source_seat,
    }
}

fn landlord_cards_equal(a: &LandlordView, b: &LandlordView) -> bool {
    a.id == b.id
        && a.display_name == b.display_name
        && a.role == b.role
        && a.preferred_channel == b.preferred_channel
        && a.channels == b.channels
}

fn record_landlord_card<'a>(
    seen: &mut BTreeMap<&'a str, &'a LandlordView>,
    lv: &'a LandlordView,
) -> Result<(), AppError> {
    if let Some(prev) = seen.insert(lv.id.as_str(), lv)
        && !landlord_cards_equal(prev, lv)
    {
        return Err(AppError::ViewInvalid);
    }
    Ok(())
}

/// Contextual TOML parser for `pulse-policy/v1`: validates `[landlords]` before
/// full policy deserialization so any malformed landlord definition or unknown
/// contact kind returns deterministic `AppError::LandlordInvalid`.
pub fn parse_policy_toml(policy_str: &str) -> Result<PulsePolicy, AppError> {
    let raw: toml::Value = toml::from_str(policy_str).map_err(|_| AppError::PolicyInvalid)?;
    if let Some(lv) = raw.get("landlords") {
        let _landlords: BTreeMap<String, LandlordCardInput> =
            lv.clone().try_into().map_err(|_| AppError::LandlordInvalid)?;
    }
    toml::from_str(policy_str).map_err(|_| AppError::PolicyInvalid)
}

fn normalize_attr_map(
    raw: &BTreeMap<String, Vec<String>>,
    seat_index: &BTreeMap<String, u8>,
    max_per_seat: usize,
) -> Result<BTreeMap<String, Vec<String>>, AppError> {
    let mut out = BTreeMap::new();
    for (seat, items) in raw {
        let _ = label_from_str(seat)?;
        if !seat_index.contains_key(seat) {
            return Err(AppError::UnknownSeatRef);
        }
        let mut unique = BTreeSet::new();
        for item in items {
            let _ = label_from_str(item)?;
            unique.insert(item.clone());
        }
        if unique.len() > max_per_seat {
            return Err(AppError::PolicyInvalid);
        }
        out.insert(seat.clone(), unique.into_iter().collect());
    }
    Ok(out)
}

/// Pure in-memory compiler turning `topology-export/v1` + `pulse-policy/v1` into
/// a verified `PolicyGraph`, validated landlord accountability table, and canonical
/// per-seat `directory-view/v3` projections.
pub fn build_compiled_policy(
    topology: &TopologyExport,
    policy: &PulsePolicy,
) -> Result<CompiledPolicy, AppError> {
    if topology.schema != SCHEMA_TOPOLOGY_EXPORT {
        return Err(AppError::TopologyInvalid);
    }
    if topology.seats.is_empty() || topology.seats.len() > MAX_SEATS {
        return Err(AppError::SeatCountOutOfBounds);
    }
    if policy.schema != SCHEMA_PULSE_POLICY || policy.policy_generation < 1 {
        return Err(AppError::PolicyInvalid);
    }

    let mut raw_seats = BTreeMap::new();
    for seat in &topology.seats {
        let _ = label_from_str(&seat.id)?;
        if let Some(sup) = &seat.supervisor {
            let _ = label_from_str(sup)?;
        }
        if raw_seats.insert(seat.id.clone(), seat.clone()).is_some() {
            return Err(AppError::DuplicateSeat);
        }
    }

    let sorted_seats: Vec<_> = raw_seats.into_values().collect();
    let seat_count = u8::try_from(sorted_seats.len()).map_err(|_| AppError::SeatCountOutOfBounds)?;
    let mut seat_index = BTreeMap::new();
    let mut seat_labels = Vec::with_capacity(sorted_seats.len());
    for (idx, seat) in sorted_seats.iter().enumerate() {
        let idx_u8 = u8::try_from(idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        seat_index.insert(seat.id.clone(), idx_u8);
        seat_labels.push(label_from_str(&seat.id)?);
    }

    let mut supervisors = [NO_SEAT; MAX_SEATS];
    let mut is_guest: u64 = 0;
    let mut is_gateway: u64 = 0;
    for (idx, seat) in sorted_seats.iter().enumerate() {
        let idx_u8 = u8::try_from(idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        if seat.class == SeatClass::Guest {
            is_guest |= bit_of(idx_u8);
        }
        if seat.class == SeatClass::Gateway {
            is_gateway |= bit_of(idx_u8);
        }
        if let Some(sup_id) = &seat.supervisor {
            let Some(&sup_idx) = seat_index.get(sup_id) else {
                return Err(AppError::UnknownSeatRef);
            };
            supervisors[idx] = sup_idx;
        }
    }

    let mut revoked_set = BTreeSet::new();
    let mut revoked_mask: u64 = 0;
    for seat in &policy.revoked {
        let _ = label_from_str(seat)?;
        let Some(&idx) = seat_index.get(seat) else {
            return Err(AppError::UnknownSeatRef);
        };
        revoked_set.insert(seat.clone());
        revoked_mask |= bit_of(idx);
    }

    let mut reinstatement_seats = BTreeSet::new();
    for entry in &policy.reinstatements {
        let _ = label_from_str(&entry.seat)?;
        if !reinstatement_seats.insert(entry.seat.clone()) {
            return Err(AppError::PolicyInvalid);
        }
        if revoked_set.contains(&entry.seat) {
            return Err(AppError::PolicyInvalid);
        }
    }

    let mut seat_contours: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (contour, members) in &policy.contours {
        let _ = label_from_str(contour)?;
        for member in members {
            let _ = label_from_str(member)?;
            if !seat_index.contains_key(member) {
                return Err(AppError::UnknownSeatRef);
            }
            seat_contours
                .entry(member.clone())
                .or_default()
                .insert(contour.clone());
        }
    }

    let domains_map = normalize_attr_map(&policy.domains, &seat_index, MAX_DOMAINS_PER_SEAT)?;
    let tools_map = normalize_attr_map(&policy.tools, &seat_index, MAX_TOOLS_PER_SEAT)?;

    // Validate `[landlords.<id>]` (`<= 64` entries).
    if policy.landlords.len() > MAX_LANDLORDS {
        return Err(AppError::LandlordInvalid);
    }
    let mut landlord_index: BTreeMap<String, u8> = BTreeMap::new();
    let mut landlord_cards: Vec<CompiledLandlord> = Vec::with_capacity(policy.landlords.len());
    for (landlord_id, card) in &policy.landlords {
        let id_label = label_from_str(landlord_id).map_err(|_| AppError::LandlordInvalid)?;
        validate_landlord_display_text(&card.display_name, MAX_LANDLORD_NAME_BYTES)?;
        if let Some(role) = &card.role {
            validate_landlord_display_text(role, MAX_LANDLORD_ROLE_BYTES)?;
        }
        let (channels, preferred_channel) = normalize_landlord_channels(&card.channels)?;
        let primary_contact_buf = contact_from_str(&preferred_channel.target)?;
        let idx_u8 = u8::try_from(landlord_cards.len()).map_err(|_| AppError::LandlordInvalid)?;
        landlord_index.insert(landlord_id.clone(), idx_u8);
        landlord_cards.push(CompiledLandlord {
            id: landlord_id.clone(),
            id_label,
            display_name: card.display_name.clone(),
            role: card.role.clone(),
            cooperative_shared: card.cooperative_shared,
            preferred_channel,
            primary_contact_buf,
            channels,
        });
    }
    let landlord_count =
        u8::try_from(landlord_cards.len()).map_err(|_| AppError::LandlordInvalid)?;

    // Validate `[seat_landlords]` direct assignments.
    let mut direct_landlords = [NO_LANDLORD; MAX_SEATS];
    for (seat_id, landlord_id) in &policy.seat_landlords {
        let _ = label_from_str(seat_id)?;
        let Some(&s_idx) = seat_index.get(seat_id) else {
            return Err(AppError::UnknownSeatRef);
        };
        let _ = label_from_str(landlord_id)?;
        let Some(&l_idx) = landlord_index.get(landlord_id) else {
            return Err(AppError::LandlordUnknown);
        };
        direct_landlords[usize::from(s_idx)] = l_idx;
    }

    // Validate & normalize `[channels]` per seat.
    for (seat_id, endpoints) in &policy.channels {
        let _ = label_from_str(seat_id)?;
        if !seat_index.contains_key(seat_id) {
            return Err(AppError::UnknownSeatRef);
        }
        let _ = normalize_seat_channels(endpoints, seat_id)?;
    }
    let mut effective_channels: BTreeMap<String, (Vec<ChannelEndpoint>, ChannelEndpoint)> =
        BTreeMap::new();
    for seat in &sorted_seats {
        let normalized = if let Some(configured) = policy.channels.get(&seat.id) {
            normalize_seat_channels(configured, &seat.id)?
        } else {
            let default_ep = ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: seat.id.clone(),
                preferred: true,
            };
            (vec![default_ep.clone()], default_ep)
        };
        effective_channels.insert(seat.id.clone(), normalized);
    }

    // Validate & normalize `[[gateways]]`.
    let mut gateway_target = [NO_SEAT; MAX_SEATS];
    let mut guest_alias_map: BTreeMap<
        u8,
        (String, String, Vec<ChannelEndpoint>, Option<ChannelEndpoint>),
    > = BTreeMap::new();
    for gw in &policy.gateways {
        let _ = label_from_str(&gw.guest)?;
        let _ = label_from_str(&gw.gateway)?;
        let _ = label_from_str(&gw.alias)?;
        if gw.alias == gw.guest || gw.alias == gw.gateway || seat_index.contains_key(&gw.alias) {
            return Err(AppError::PolicyInvalid);
        }
        let Some(&guest_idx) = seat_index.get(&gw.guest) else {
            return Err(AppError::UnknownSeatRef);
        };
        let Some(&gw_idx) = seat_index.get(&gw.gateway) else {
            return Err(AppError::UnknownSeatRef);
        };
        let (gw_channels, gw_preferred) = normalize_gateway_channels(&gw.channels)?;
        if guest_alias_map
            .insert(
                guest_idx,
                (
                    gw.alias.clone(),
                    gw.gateway.clone(),
                    gw_channels,
                    gw_preferred,
                ),
            )
            .is_some()
        {
            return Err(AppError::PolicyInvalid);
        }
        gateway_target[usize::from(guest_idx)] = gw_idx;
    }

    let mut seat_principal: BTreeMap<String, PrincipalBinding> = BTreeMap::new();
    let mut owner_uids = BTreeSet::new();
    let mut isolated_uids = BTreeSet::new();
    let mut same_uid_lead_uids = BTreeSet::new();
    for binding in &policy.principals {
        let _ = label_from_str(&binding.seat)?;
        let Some(&idx) = seat_index.get(&binding.seat) else {
            return Err(AppError::UnknownSeatRef);
        };
        let seat_class = sorted_seats[usize::from(idx)].class;
        if !binding.execution_class.matches_seat_class(seat_class) {
            return Err(AppError::PolicyInvalid);
        }
        if seat_principal
            .insert(binding.seat.clone(), binding.clone())
            .is_some()
        {
            return Err(AppError::PolicyInvalid);
        }
        match binding.execution_class {
            ExecutionClass::Owner => {
                if isolated_uids.contains(&binding.uid) {
                    return Err(AppError::PolicyInvalid);
                }
                owner_uids.insert(binding.uid);
            }
            ExecutionClass::SameUidLead => {
                if isolated_uids.contains(&binding.uid) {
                    return Err(AppError::PolicyInvalid);
                }
                same_uid_lead_uids.insert(binding.uid);
            }
            ExecutionClass::IsolatedWorker | ExecutionClass::Guest => {
                if !isolated_uids.insert(binding.uid) {
                    return Err(AppError::CallerAmbiguous);
                }
                if owner_uids.contains(&binding.uid) || same_uid_lead_uids.contains(&binding.uid) {
                    return Err(AppError::PolicyInvalid);
                }
            }
        }
    }

    // Active guest seats MUST carry an explicit `execution_class = "guest"` principal binding on v3.
    for (idx, seat) in sorted_seats.iter().enumerate() {
        let idx_u8 = u8::try_from(idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        if seat.class == SeatClass::Guest
            && !has_bit(revoked_mask, idx_u8)
            && !seat_principal
                .get(&seat.id)
                .is_some_and(|b| b.execution_class == ExecutionClass::Guest)
        {
            return Err(AppError::PolicyInvalid);
        }
    }

    let mut raw_observe_masks = vec![0u64; sorted_seats.len()];
    let mut raw_message_masks = vec![0u64; sorted_seats.len()];
    let mut observe_grants = [0u64; MAX_SEATS];
    let mut message_grants = [0u64; MAX_SEATS];
    let mut seen_grants = BTreeSet::new();
    for grant in &policy.grants {
        let _ = label_from_str(&grant.from)?;
        let _ = label_from_str(&grant.to)?;
        let Some(&from_idx) = seat_index.get(&grant.from) else {
            return Err(AppError::UnknownSeatRef);
        };
        let Some(&to_idx) = seat_index.get(&grant.to) else {
            return Err(AppError::UnknownSeatRef);
        };
        if !seen_grants.insert((from_idx, to_idx)) {
            return Err(AppError::DuplicateGrant);
        }

        if grant.observe {
            raw_observe_masks[usize::from(from_idx)] |= bit_of(to_idx);
        }
        if grant.message {
            raw_message_masks[usize::from(from_idx)] |= bit_of(to_idx);
        }

        let caller_class = sorted_seats[usize::from(from_idx)].class;
        let caller_binding = seat_principal.get(&grant.from);
        let withhold_restricted = if is_cooperative_seat(caller_class, caller_binding)
            && !(grant.message && !grant.observe)
        {
            let caller_contours: BTreeSet<&str> = seat_contours
                .get(&grant.from)
                .map(|s| s.iter().map(String::as_str).collect())
                .unwrap_or_default();
            let target_contours: BTreeSet<&str> = seat_contours
                .get(&grant.to)
                .map(|s| s.iter().map(String::as_str).collect())
                .unwrap_or_default();
            let target_class = sorted_seats[usize::from(to_idx)].class;
            let target_isolated = seat_principal
                .get(&grant.to)
                .is_some_and(|p| p.execution_class.adversarial_isolation());
            is_restricted_for_cooperative_seat(
                caller_class,
                caller_binding,
                &caller_contours,
                &target_contours,
                target_class,
                target_isolated,
            )
        } else {
            false
        };

        if !withhold_restricted {
            if grant.observe {
                observe_grants[usize::from(from_idx)] |= bit_of(to_idx);
            }
            if grant.message {
                message_grants[usize::from(from_idx)] |= bit_of(to_idx);
            }
        }
    }

    let graph = PolicyGraph {
        seat_count,
        supervisors,
        is_guest,
        is_gateway,
        observe_grants,
        message_grants,
        gateway_target,
        revoked_mask,
    };

    pulse_core::supervision::validate_supervision(graph.seat_count, &graph.supervisors)
        .map_err(AppError::from)?;
    pulse_core::supervision::validate_policy(&graph).map_err(AppError::from)?;
    pulse_core::landlord::validate_landlords(&graph, landlord_count, &direct_landlords)
        .map_err(AppError::from)?;

    // Resolve effective human landlords for all active seats via verified `pulse_core`.
    let mut resolved_landlords: Vec<Option<LandlordResolution>> = vec![None; sorted_seats.len()];
    for (idx, slot) in resolved_landlords.iter_mut().enumerate() {
        let idx_u8 = u8::try_from(idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        if !has_bit(graph.revoked_mask, idx_u8) {
            let res = pulse_core::landlord::resolve_effective_landlord(
                &graph,
                landlord_count,
                &direct_landlords,
                idx_u8,
            )
            .map_err(AppError::from)?;
            *slot = Some(res);
        }
    }

    // 1. Universal zero seat-ID / agent-endpoint hygiene across ALL landlord cards
    //    (active, revoked, and unused).
    let mut all_agent_tokens_lower: BTreeSet<String> = BTreeSet::new();
    for seat in &sorted_seats {
        all_agent_tokens_lower.insert(seat.id.to_ascii_lowercase());
        if let Some((chans, _)) = effective_channels.get(&seat.id) {
            for ep in chans {
                if ep.kind == ChannelKind::Matrix {
                    all_agent_tokens_lower.insert(ep.target.to_ascii_lowercase());
                }
            }
        }
    }
    for card in &landlord_cards {
        let fields = landlord_text_fields_lower(card);
        for field in &fields {
            if all_agent_tokens_lower
                .iter()
                .any(|tok| field.contains(tok.as_str()))
            {
                return Err(AppError::PolicyInvalid);
            }
        }
    }

    // 2. Guest & public gateway disjointness from ALL internal protected values
    //    (non-guest seat IDs, non-guest Matrix targets, internal landlord IDs, and
    //    ALL 5 kinds of internal landlord contact targets across active & revoked seats).
    let mut internal_landlord_indices: BTreeSet<u8> = BTreeSet::new();
    let mut guest_landlord_indices: BTreeSet<u8> = BTreeSet::new();
    for (idx, seat) in sorted_seats.iter().enumerate() {
        let dl = direct_landlords[idx];
        if seat.class == SeatClass::Guest {
            if dl != NO_LANDLORD {
                guest_landlord_indices.insert(dl);
            }
        } else {
            if dl != NO_LANDLORD {
                internal_landlord_indices.insert(dl);
            }
            if let Some(res) = resolved_landlords[idx] {
                internal_landlord_indices.insert(res.landlord);
            }
        }
    }
    if !guest_landlord_indices.is_disjoint(&internal_landlord_indices) {
        return Err(AppError::PolicyInvalid);
    }
    let mut internal_protected_values: BTreeSet<String> = BTreeSet::new();
    for seat in &sorted_seats {
        if seat.class == SeatClass::Guest {
            continue;
        }
        internal_protected_values.insert(seat.id.to_ascii_lowercase());
        if let Some((chans, _)) = effective_channels.get(&seat.id) {
            for ep in chans {
                if ep.kind == ChannelKind::Matrix {
                    internal_protected_values.insert(ep.target.to_ascii_lowercase());
                }
            }
        }
    }
    for &l_idx in &internal_landlord_indices {
        let card = &landlord_cards[usize::from(l_idx)];
        internal_protected_values.insert(card.id.to_ascii_lowercase());
        for ch in &card.channels {
            internal_protected_values.insert(ch.target.to_ascii_lowercase());
        }
    }
    for &gl_idx in &guest_landlord_indices {
        let fields = landlord_text_fields_lower(&landlord_cards[usize::from(gl_idx)]);
        for field in &fields {
            if internal_protected_values
                .iter()
                .any(|tok| field.contains(tok.as_str()))
            {
                return Err(AppError::PolicyInvalid);
            }
        }
    }
    for (alias, _gw_seat, gw_channels, _gw_pref) in guest_alias_map.values() {
        let alias_lower = alias.to_ascii_lowercase();
        if internal_protected_values
            .iter()
            .any(|tok| alias_lower.contains(tok.as_str()))
        {
            return Err(AppError::PolicyInvalid);
        }
        for ep in gw_channels {
            let target_lower = ep.target.to_ascii_lowercase();
            if internal_protected_values
                .iter()
                .any(|tok| target_lower.contains(tok.as_str()))
            {
                return Err(AppError::PolicyInvalid);
            }
        }
    }

    // 3. Cooperative withholding: transitive inheritance & shared-card confidentiality.
    for (c_idx, c_seat) in sorted_seats.iter().enumerate() {
        let c_u8 = u8::try_from(c_idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        if has_bit(graph.revoked_mask, c_u8) {
            continue;
        }
        let c_binding = seat_principal.get(&c_seat.id);
        if !is_cooperative_seat(c_seat.class, c_binding) {
            continue;
        }
        let c_contours: BTreeSet<&str> = seat_contours
            .get(&c_seat.id)
            .map(|s| s.iter().map(String::as_str).collect())
            .unwrap_or_default();

        let mut restricted_seats_mask: u64 = 0;
        let mut restricted_landlord_indices: BTreeSet<u8> = BTreeSet::new();
        for (r_idx, r_seat) in sorted_seats.iter().enumerate() {
            if r_idx == c_idx {
                continue;
            }
            let r_u8 = u8::try_from(r_idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
            let r_contours: BTreeSet<&str> = seat_contours
                .get(&r_seat.id)
                .map(|s| s.iter().map(String::as_str).collect())
                .unwrap_or_default();
            let r_isolated = seat_principal
                .get(&r_seat.id)
                .is_some_and(|p| p.execution_class.adversarial_isolation());
            if is_restricted_for_cooperative_seat(
                c_seat.class,
                c_binding,
                &c_contours,
                &r_contours,
                r_seat.class,
                r_isolated,
            ) {
                restricted_seats_mask |= bit_of(r_u8);
                if direct_landlords[r_idx] != NO_LANDLORD {
                    restricted_landlord_indices.insert(direct_landlords[r_idx]);
                }
                if let Some(res) = resolved_landlords[r_idx] {
                    restricted_landlord_indices.insert(res.landlord);
                } else if r_seat.class != SeatClass::Guest {
                    // Revoked non-guest seat without direct landlord: walk ancestors for inherited card.
                    let mut cur = r_u8;
                    for _ in 0..graph.seat_count {
                        let dl = direct_landlords[usize::from(cur)];
                        if dl != NO_LANDLORD {
                            restricted_landlord_indices.insert(dl);
                            break;
                        }
                        let sup = graph.supervisors[usize::from(cur)];
                        if sup == NO_SEAT {
                            break;
                        }
                        cur = sup;
                    }
                }
            }
        }

        let c_proj = pulse_core::visibility::project_view(&graph, c_u8).map_err(AppError::from)?;
        let mut disclosed_seats: Vec<u8> = Vec::with_capacity(usize::from(c_proj.visible_peer_count) + 2);
        disclosed_seats.push(c_u8);
        if !c_proj.caller_is_guest && c_proj.supervisor != NO_SEAT {
            disclosed_seats.push(c_proj.supervisor);
        }
        for p_idx in 0..graph.seat_count {
            if has_bit(c_proj.peer_mask, p_idx) {
                disclosed_seats.push(p_idx);
            }
        }

        // (a) No disclosed seat may inherit its landlord through any restricted seat.
        for &s_u8 in &disclosed_seats {
            let mut cur = s_u8;
            for _ in 0..graph.seat_count {
                if has_bit(restricted_seats_mask, cur) {
                    return Err(AppError::PolicyInvalid);
                }
                if direct_landlords[usize::from(cur)] != NO_LANDLORD {
                    break;
                }
                let sup = graph.supervisors[usize::from(cur)];
                if sup == NO_SEAT {
                    break;
                }
                cur = sup;
            }
        }

        // (b) Shared-card + free-text confidentiality against all restricted landlords.
        for &s_u8 in &disclosed_seats {
            let l_idx = resolved_landlords[usize::from(s_u8)]
                .ok_or(AppError::LandlordMissing)?
                .landlord;
            let l_card = &landlord_cards[usize::from(l_idx)];
            let l_fields = landlord_text_fields_lower(l_card);
            for &r_l_idx in &restricted_landlord_indices {
                if l_idx == r_l_idx && l_card.cooperative_shared {
                    continue;
                }
                let r_card = &landlord_cards[usize::from(r_l_idx)];
                let r_id_lower = r_card.id.to_ascii_lowercase();
                for field in &l_fields {
                    if field.contains(r_id_lower.as_str()) {
                        return Err(AppError::PolicyInvalid);
                    }
                    for r_ch in &r_card.channels {
                        let r_target_lower = r_ch.target.to_ascii_lowercase();
                        if field.contains(r_target_lower.as_str()) {
                            return Err(AppError::PolicyInvalid);
                        }
                    }
                }
            }
        }
    }

    let mut compiled_seats = Vec::with_capacity(sorted_seats.len());
    for (idx, seat) in sorted_seats.iter().enumerate() {
        let idx_u8 = u8::try_from(idx).map_err(|_| AppError::SeatCountOutOfBounds)?;
        let is_revoked = has_bit(graph.revoked_mask, idx_u8);
        let contours: Vec<String> = seat_contours
            .get(&seat.id)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        let (gw_alias, gw_target, gw_channels, gw_preferred) = guest_alias_map
            .get(&idx_u8)
            .map(|(a, g, c, p)| (Some(a.clone()), Some(g.clone()), c.clone(), p.clone()))
            .unwrap_or((None, None, Vec::new(), None));

        let view = if is_revoked {
            None
        } else {
            let _esc = pulse_core::supervision::escalation_chain(&graph, idx_u8)
                .map_err(AppError::from)?;
            let obs_mask = pulse_core::visibility::effective_observe_mask(&graph, idx_u8)
                .map_err(AppError::from)?;
            let msg_mask = pulse_core::routing::effective_message_mask(&graph, idx_u8)
                .map_err(AppError::from)?;
            let proj = pulse_core::visibility::project_view(&graph, idx_u8)
                .map_err(AppError::from)?;
            if proj.visible_mask != obs_mask || proj.messageable_mask != msg_mask {
                return Err(AppError::PolicyInvalid);
            }

            let (trust_boundary, adversarial_isolation) =
                if let Some(binding) = seat_principal.get(&seat.id) {
                    (
                        binding.execution_class.trust_boundary().to_string(),
                        binding.execution_class.adversarial_isolation(),
                    )
                } else {
                    match seat.class {
                        SeatClass::Operator => ("owner_admin".to_string(), false),
                        SeatClass::Guest
                        | SeatClass::Lead
                        | SeatClass::Worker
                        | SeatClass::Gateway => ("same_uid_cooperative".to_string(), false),
                    }
                };

            let supervisor = if !proj.caller_is_guest && proj.supervisor != NO_SEAT {
                Some(sorted_seats[usize::from(proj.supervisor)].id.clone())
            } else {
                None
            };
            let (supervisor_channels, supervisor_preferred_channel, supervisor_landlord) =
                if let Some(sup) = &supervisor {
                    let (chans, pref) = effective_channels
                        .get(sup)
                        .cloned()
                        .ok_or(AppError::PolicyInvalid)?;
                    let sup_res = resolved_landlords[usize::from(proj.supervisor)]
                        .ok_or(AppError::LandlordMissing)?;
                    let sup_card = &landlord_cards[usize::from(sup_res.landlord)];
                    let sup_src = if !sup_res.inherited {
                        Some(sup.clone())
                    } else {
                        None
                    };
                    (
                        chans,
                        Some(pref),
                        Some(build_landlord_view(sup_card, sup_res.inherited, sup_src)),
                    )
                } else {
                    (Vec::new(), None, None)
                };

            // Caller landlord with strict 1-hop provenance disclosure.
            let caller_res = resolved_landlords[idx].ok_or(AppError::LandlordMissing)?;
            let caller_card = &landlord_cards[usize::from(caller_res.landlord)];
            let caller_source_seat = if !caller_res.inherited {
                Some(seat.id.clone())
            } else if let Some(sup) = &supervisor {
                let sup_res = resolved_landlords[usize::from(proj.supervisor)]
                    .ok_or(AppError::LandlordMissing)?;
                if !sup_res.inherited {
                    Some(sup.clone())
                } else {
                    None
                }
            } else {
                None
            };
            let caller_landlord =
                build_landlord_view(caller_card, caller_res.inherited, caller_source_seat);

            let gateway = if proj.caller_is_guest && proj.gateway != NO_SEAT {
                let alias = gw_alias.clone().ok_or(AppError::PolicyInvalid)?;
                Some(GatewayView {
                    alias,
                    route_mode: ROUTE_MODE_GATEWAY_ONLY.to_string(),
                    preferred_channel: gw_preferred.clone(),
                    channels: gw_channels.clone(),
                })
            } else {
                None
            };

            let mut peers = Vec::with_capacity(usize::from(proj.visible_peer_count));
            for peer_idx in 0..graph.seat_count {
                if has_bit(proj.peer_mask, peer_idx) {
                    let observable = pulse_core::visibility::can_observe(&graph, idx_u8, peer_idx)
                        .map_err(AppError::from)?;
                    if !observable {
                        return Err(AppError::PolicyInvalid);
                    }
                    let peer_id = &sorted_seats[usize::from(peer_idx)].id;
                    let can_message = has_bit(proj.messageable_mask, peer_idx);
                    let (channels, preferred_channel) = if can_message {
                        let (chans, pref) = effective_channels
                            .get(peer_id)
                            .cloned()
                            .ok_or(AppError::PolicyInvalid)?;
                        (chans, Some(pref))
                    } else {
                        (Vec::new(), None)
                    };
                    let peer_res = resolved_landlords[usize::from(peer_idx)]
                        .ok_or(AppError::LandlordMissing)?;
                    let peer_card = &landlord_cards[usize::from(peer_res.landlord)];
                    let peer_src = if !peer_res.inherited {
                        Some(peer_id.clone())
                    } else {
                        None
                    };
                    peers.push(PeerEntry {
                        seat: peer_id.clone(),
                        domains: domains_map.get(peer_id).cloned().unwrap_or_default(),
                        tools: tools_map.get(peer_id).cloned().unwrap_or_default(),
                        can_message,
                        readiness: Readiness::Unknown,
                        preferred_channel,
                        channels,
                        landlord: Some(build_landlord_view(
                            peer_card,
                            peer_res.inherited,
                            peer_src,
                        )),
                    });
                }
            }

            let escalation_label = if let Some(sup) = &supervisor {
                label_from_str(sup)?
            } else if let Some(gw) = &gateway {
                label_from_str(&gw.alias)?
            } else {
                EMPTY_LABEL
            };

            let mut peer_labels = [EMPTY_LABEL; MAX_GUIDE_PEERS];
            for (dst, &p_idx) in peer_labels
                .iter_mut()
                .zip(proj.guide_peers.iter())
                .take(usize::from(proj.guide_peer_count))
            {
                if p_idx == NO_SEAT || p_idx >= graph.seat_count {
                    return Err(AppError::PolicyInvalid);
                }
                *dst = seat_labels[usize::from(p_idx)];
            }

            let guide_block = render_guide_string_with_landlord(
                &proj,
                &seat_labels[idx],
                &escalation_label,
                &peer_labels,
                &caller_card.id_label,
                &caller_card.primary_contact_buf,
            )?;

            Some(DirectoryView {
                schema: SCHEMA_DIRECTORY_VIEW_V3.to_string(),
                caller: CallerSummary {
                    seat: seat.id.clone(),
                    class: seat.class,
                    trust_boundary,
                    adversarial_isolation,
                },
                landlord: Some(caller_landlord),
                supervisor,
                supervisor_preferred_channel,
                supervisor_channels,
                supervisor_landlord,
                gateway,
                visible_peer_count: peers.len(),
                guide_peers_truncated: proj.peers_truncated,
                peers,
                guide_block,
            })
        };

        compiled_seats.push(CompiledSeat {
            id: seat.id.clone(),
            index: idx_u8,
            class: seat.class,
            supervisor: seat.supervisor.clone(),
            revoked: is_revoked,
            gateway_alias: gw_alias,
            gateway_target: gw_target,
            contours,
            view,
        });
    }

    Ok(CompiledPolicy {
        policy_generation: policy.policy_generation,
        topology_generation: topology.generation,
        graph,
        seats: compiled_seats,
        seat_index,
        raw_observe_masks,
        raw_message_masks,
        principals: policy.principals.clone(),
        revoked_seats: revoked_set.into_iter().collect(),
        reinstatements: policy.reinstatements.clone(),
    })
}

pub fn load_topology_and_policy(
    topology_path: &Path,
    policy_path: &Path,
) -> Result<(TopologyExport, PulsePolicy), AppError> {
    let topo_bytes = read_regular_file_anchored(topology_path, MAX_POLICY_FILE_BYTES, false)?;
    let topology: TopologyExport =
        from_json_slice_strict(&topo_bytes).map_err(|_| AppError::TopologyInvalid)?;

    let policy_bytes = read_regular_file_anchored(policy_path, MAX_POLICY_FILE_BYTES, true)?;
    let policy_str = std::str::from_utf8(&policy_bytes).map_err(|_| AppError::PolicyInvalid)?;
    let policy = parse_policy_toml(policy_str)?;

    Ok((topology, policy))
}

fn load_store_current(store_dir: &DirHandle) -> Result<Option<StoreCurrent>, AppError> {
    if !store_dir.exists_entry("current.json")? {
        return Ok(None);
    }
    let bytes = store_dir.read_file_bounded("current.json", MAX_POLICY_FILE_BYTES, true)?;
    let cur: StoreCurrent =
        from_json_slice_strict(&bytes).map_err(|_| AppError::ViewInvalid)?;
    if cur.schema != SCHEMA_STORE_CURRENT {
        return Err(AppError::ViewInvalid);
    }
    let _ = validate_single_component(&cur.generation_dir)?;
    Ok(Some(cur))
}

fn load_revocation_ledger(store_dir: &DirHandle) -> Result<Option<RevocationLedger>, AppError> {
    if !store_dir.exists_entry("revocations.json")? {
        return Ok(None);
    }
    let bytes = store_dir.read_file_bounded("revocations.json", MAX_POLICY_FILE_BYTES, true)?;
    let ledger: RevocationLedger =
        from_json_slice_strict(&bytes).map_err(|_| AppError::ViewInvalid)?;
    if ledger.schema != SCHEMA_REVOCATIONS {
        return Err(AppError::ViewInvalid);
    }
    for seat in &ledger.revoked_seats {
        let _ = label_from_str(seat)?;
    }
    Ok(Some(ledger))
}

fn load_revocation_ledger_required(store_dir: &DirHandle) -> Result<RevocationLedger, AppError> {
    load_revocation_ledger(store_dir)?.ok_or(AppError::InputCustody)
}

fn load_generation_meta(
    store_dir: &DirHandle,
    current: &StoreCurrent,
) -> Result<GenerationMeta, AppError> {
    let gens_dir = store_dir.open_subdir("generations", true)?;
    let active_dir = gens_dir.open_subdir(&current.generation_dir, true)?;
    let bytes = active_dir.read_file_bounded("meta.json", MAX_POLICY_FILE_BYTES, true)?;
    let meta: GenerationMeta =
        from_json_slice_strict(&bytes).map_err(|_| AppError::ViewInvalid)?;
    if meta.schema != SCHEMA_GENERATION_META
        || meta.policy_generation != current.active_generation
        || meta.raw_observe_masks.len() != meta.seats.len()
        || meta.raw_message_masks.len() != meta.seats.len()
    {
        return Err(AppError::ViewInvalid);
    }
    Ok(meta)
}

fn load_generation_revocations_opt(
    store_dir: &DirHandle,
    current: &StoreCurrent,
) -> Result<Option<RevocationLedger>, AppError> {
    let gens_dir = store_dir.open_subdir("generations", true)?;
    let active_dir = gens_dir.open_subdir(&current.generation_dir, true)?;
    if !active_dir.exists_entry("revocations.json")? {
        return Ok(None);
    }
    let bytes = active_dir.read_file_bounded("revocations.json", MAX_POLICY_FILE_BYTES, true)?;
    let ledger: RevocationLedger =
        from_json_slice_strict(&bytes).map_err(|_| AppError::ViewInvalid)?;
    if ledger.schema != SCHEMA_REVOCATIONS {
        return Err(AppError::ViewInvalid);
    }
    for seat in &ledger.revoked_seats {
        let _ = label_from_str(seat)?;
    }
    Ok(Some(ledger))
}

/// Load the consistent authoritative revocation ledger for a committed `current`
/// generation. Requires live `revocations.json` to exist (failing closed if
/// deleted), and seamlessly promotes `generations/<current>/revocations.json`
/// when its `revocation_epoch` exceeds live `revocations.json` (eliminating
/// mixed-generation snapshots across the post-`current.json`/pre-`revocations.json`
/// crash window).
fn load_effective_revocation_ledger(
    store_dir: &DirHandle,
    current: &StoreCurrent,
) -> Result<RevocationLedger, AppError> {
    let live = load_revocation_ledger_required(store_dir)?;
    if let Some(gen_ledger) = load_generation_revocations_opt(store_dir, current)?
        && gen_ledger.revocation_epoch > live.revocation_epoch
    {
        return Ok(gen_ledger);
    }
    Ok(live)
}

fn parse_generation_dir_num(name: &str) -> Option<u64> {
    let digits = name.strip_prefix("gen-")?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse::<u64>().ok()
}

fn sweep_uncommitted_artifacts(
    store_dir: &DirHandle,
    committed_gen: Option<u64>,
) -> Result<(), AppError> {
    for entry in store_dir.list_entry_names()? {
        if entry.starts_with(".current.json.tmp.")
            || entry.starts_with(".revocations.json.tmp.")
            || entry.starts_with(".store.lock.init.")
        {
            let _ = store_dir.unlink_file_if_exists(&entry);
        }
    }
    if store_dir.exists_entry("generations")?
        && let Ok(gens_dir) = store_dir.open_subdir("generations", true)
    {
        for entry in gens_dir.list_entry_names()? {
            let is_tmp = entry.contains(".tmp.");
            let is_orphaned_future_gen = match (committed_gen, parse_generation_dir_num(&entry)) {
                (Some(active), Some(n)) => n > active,
                _ => false,
            };
            if is_tmp || is_orphaned_future_gen {
                if gens_dir.is_subdir_entry(&entry).unwrap_or(false) {
                    let _ = gens_dir.remove_dir_recursive(&entry);
                } else {
                    let _ = gens_dir.unlink_file_if_exists(&entry);
                }
            }
        }
        let _ = gens_dir.sync_dir();
    }
    Ok(())
}

fn has_finalized_store_history(store_dir: &DirHandle) -> Result<bool, AppError> {
    if store_dir.exists_entry("revocations.json")? {
        return Ok(true);
    }
    if store_dir.exists_entry("generations")?
        && let Ok(gens_dir) = store_dir.open_subdir("generations", true)
    {
        for entry in gens_dir.list_entry_names()? {
            if !entry.contains(".tmp.") && parse_generation_dir_num(&entry).is_some() {
                return Ok(true);
            }
        }
    }
    if store_dir.exists_entry("principals")?
        && let Ok(principals_dir) = store_dir.open_subdir("principals", false)
    {
        for entry in principals_dir.list_entry_names()? {
            if principals_dir.is_subdir_entry(&entry).unwrap_or(false)
                && let Ok(seat_dir) = principals_dir.open_subdir(&entry, false)
                && seat_dir.exists_entry("view.json")?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn store_has_finalized_history(store_dir: &DirHandle) -> Result<bool, AppError> {
    Ok(store_dir.exists_entry("current.json")? || has_finalized_store_history(store_dir)?)
}

fn reconcile_store_locked(store_dir: &DirHandle) -> Result<(), AppError> {
    let Some(current) = load_store_current(store_dir)? else {
        // Sweep ONLY positively identified uncommitted `.tmp.*` artifacts.
        // Never delete `revocations.json`, finalized `gen-*` history, or `.view.pending`
        // markers when finalized history exists alongside missing `current.json`.
        sweep_uncommitted_artifacts(store_dir, None)?;
        let has_history = has_finalized_store_history(store_dir)?;
        if store_dir.exists_entry("principals")?
            && let Ok(principals_dir) = store_dir.open_subdir("principals", false)
        {
            for entry in principals_dir.list_entry_names()? {
                if principals_dir.is_subdir_entry(&entry).unwrap_or(false)
                    && let Ok(seat_dir) = principals_dir.open_subdir(&entry, false)
                {
                    for f in seat_dir.list_entry_names()? {
                        if f.starts_with(".view.json.tmp.")
                            || (!has_history && f == VIEW_PENDING_MARKER)
                        {
                            let _ = seat_dir.unlink_file_if_exists(&f);
                        }
                    }
                    drop(seat_dir);
                    let _ = principals_dir.rmdir_if_empty(&entry);
                }
            }
        }
        store_dir.sync_dir()?;
        if has_history {
            return Err(AppError::InputCustody);
        }
        return Ok(());
    };

    // Unconditionally discard ALL uncommitted `.tmp.*` files (never promoting
    // `.revocations.json.tmp.*`) and sweep any orphaned uncommitted `gen > active`.
    sweep_uncommitted_artifacts(store_dir, Some(current.active_generation))?;

    let meta = load_generation_meta(store_dir, &current)?;
    let gen_ledger_opt = load_generation_revocations_opt(store_dir, &current)?;
    let live = load_revocation_ledger_required(store_dir)?;

    let mut effective_ledger = match gen_ledger_opt {
        Some(gen_l) if gen_l.revocation_epoch > live.revocation_epoch => {
            let bytes =
                serde_json::to_vec(&gen_l).map_err(|_| AppError::AtomicPublishFailed)?;
            if bytes.len() > MAX_POLICY_FILE_BYTES {
                return Err(AppError::InputTooLarge);
            }
            store_dir.write_file_atomic("revocations.json", &bytes, 0o600)?;
            gen_l
        }
        _ => live,
    };

    let mut revoked_set: BTreeSet<String> = effective_ledger.revoked_seats.iter().cloned().collect();
    let mut ledger_dirty = false;
    for rec in &meta.seats {
        if rec.revoked && revoked_set.insert(rec.id.clone()) {
            ledger_dirty = true;
        }
    }
    if ledger_dirty {
        effective_ledger.revoked_seats = revoked_set.iter().cloned().collect();
        let bytes =
            serde_json::to_vec(&effective_ledger).map_err(|_| AppError::AtomicPublishFailed)?;
        if bytes.len() > MAX_POLICY_FILE_BYTES {
            return Err(AppError::InputTooLarge);
        }
        store_dir.write_file_atomic("revocations.json", &bytes, 0o600)?;
    }

    let gens_dir = store_dir.open_subdir("generations", true)?;
    let active_dir = gens_dir.open_subdir(&current.generation_dir, true)?;
    let seats_dir = active_dir.open_subdir("seats", true)?;
    let principals_dir = store_dir.ensure_subdir("principals", 0o700, false)?;

    let mut active_ids = BTreeSet::new();
    for rec in &meta.seats {
        active_ids.insert(rec.id.clone());
        let seat_dir = principals_dir.ensure_subdir(&rec.id, 0o700, false)?;
        for entry in seat_dir.list_entry_names()? {
            if entry.starts_with(".view.json.tmp.") {
                let _ = seat_dir.unlink_file_if_exists(&entry);
            }
        }
        let expected_bytes = if rec.revoked || revoked_set.contains(&rec.id) {
            let tombstone = DirectoryRevoked {
                schema: SCHEMA_DIRECTORY_REVOKED.to_string(),
                seat: rec.id.clone(),
            };
            serde_json::to_vec_pretty(&tombstone).map_err(|_| AppError::AtomicPublishFailed)?
        } else {
            let file_name = format!("{}.json", rec.id);
            let raw = seats_dir.read_file_bounded(&file_name, MAX_POLICY_FILE_BYTES, true)?;
            let base_view = parse_and_verify_view_bytes(&raw)?;
            if base_view.caller.seat != rec.id {
                return Err(AppError::PrincipalMismatch);
            }
            let filtered_rev = filter_live_revocations_into_view(
                base_view,
                &revoked_set,
                rec.gateway_target.as_deref(),
            )?;
            let filtered = filter_cooperative_restricted_into_view(filtered_rev, &meta, rec)?;
            serialize_directory_view_preserving_version(&filtered)?
        };
        let needs_write = match seat_dir.read_file_bounded("view.json", MAX_POLICY_FILE_BYTES, false) {
            Ok(existing) => existing != expected_bytes,
            Err(_) => true,
        };
        if needs_write {
            seat_dir.write_file_atomic("view.json", &expected_bytes, 0o640)?;
        }
        if seat_dir.exists_entry(VIEW_PENDING_MARKER)? {
            seat_dir.unlink_file_if_exists(VIEW_PENDING_MARKER)?;
            seat_dir.sync_dir()?;
        }
    }

    for entry in principals_dir.list_entry_names()? {
        if !active_ids.contains(&entry) && principals_dir.is_subdir_entry(&entry)? {
            remove_managed_seat_dir_safely(&principals_dir, &entry)?;
        }
    }
    principals_dir.sync_dir()?;
    store_dir.sync_dir()?;
    Ok(())
}

/// Durably remove a stale managed principal export directory strictly in
/// view-first, marker-last order (`view.json` & tmp files -> `sync_dir` ->
/// `.view.pending` -> `sync_dir` -> `rmdir`), propagating every I/O error
/// so `.view.pending` is NEVER cleared while `view.json` may still remain.
fn remove_managed_seat_dir_safely(
    principals_dir: &DirHandle,
    seat_id: &str,
) -> Result<(), AppError> {
    if !principals_dir.exists_entry(seat_id)? {
        return Ok(());
    }
    let old_dir = principals_dir.open_subdir(seat_id, false)?;
    // Explicitly unlink `view.json` first with error propagation before enumerating
    // any remaining non-marker entries so `.view.pending` can NEVER be cleared while
    // `view.json` may still remain on disk.
    old_dir.unlink_file_if_exists("view.json")?;
    for entry in old_dir.list_entry_names()? {
        if entry == VIEW_PENDING_MARKER {
            continue;
        }
        if old_dir.is_subdir_entry(&entry)? {
            old_dir.remove_dir_recursive(&entry)?;
        } else {
            old_dir.unlink_file_if_exists(&entry)?;
        }
    }
    old_dir.sync_dir()?;
    if old_dir.exists_entry("view.json")? {
        return Err(AppError::AtomicPublishFailed);
    }
    if old_dir.exists_entry(VIEW_PENDING_MARKER)? {
        old_dir.unlink_file_if_exists(VIEW_PENDING_MARKER)?;
        old_dir.sync_dir()?;
    }
    drop(old_dir);
    principals_dir.rmdir_required(seat_id)
}

/// Idempotently reconcile `<store>/principals/*/view.json`, `<store>/revocations.json`,
/// and uncommitted staging artifacts against the committed `<store>/current.json`
/// under `.store.lock` after an interrupted publication.
pub fn reconcile_store(store_path: &Path) -> Result<(), AppError> {
    let store_dir = DirHandle::open_existing(store_path, true)?;
    let _store_lock = store_dir.lock_exclusive(".store.lock")?;
    reconcile_store_locked(&store_dir)
}

/// Compile `topology-export/v1` + `pulse-policy/v1` and publish an immutable
/// generation directory, revocation ledger, and per-principal views behind one
/// authoritative `current.json` commit point under `.store.lock`.
pub fn compile_store(
    topology_path: &Path,
    policy_path: &Path,
    store_path: &Path,
) -> Result<CompileSummary, AppError> {
    compile_store_with_lock_hook(topology_path, policy_path, store_path, || {})
}

#[doc(hidden)]
pub fn compile_store_with_lock_hook<H>(
    topology_path: &Path,
    policy_path: &Path,
    store_path: &Path,
    before_file_flock: H,
) -> Result<CompileSummary, AppError>
where
    H: FnOnce(),
{
    let (topology, policy) = load_topology_and_policy(topology_path, policy_path)?;
    let compiled = build_compiled_policy(&topology, &policy)?;

    let store_dir = DirHandle::open_or_create_owner_dir(store_path)?;
    let _store_lock = store_dir.lock_exclusive_bootstrap_or_existing_with_hook(
        ".store.lock",
        || Ok(!store_has_finalized_history(&store_dir)?),
        before_file_flock,
    )?;
    reconcile_store_locked(&store_dir)?;

    let prior_current = load_store_current(&store_dir)?;
    let mut prior_seats: BTreeSet<String> = BTreeSet::new();
    let prior_ledger = if let Some(prior) = &prior_current {
        if compiled.policy_generation <= prior.active_generation {
            return Err(AppError::GenerationRollback);
        }
        let prior_meta = load_generation_meta(&store_dir, prior)?;
        for s in prior_meta.seats {
            prior_seats.insert(s.id);
        }
        Some(load_effective_revocation_ledger(&store_dir, prior)?)
    } else {
        load_revocation_ledger(&store_dir)?
    };

    let (prior_epoch, prior_revoked, next_revoked_seats) = if let Some(ledger) = prior_ledger {
        let mut reinstate_map: BTreeMap<&str, u64> = BTreeMap::new();
        for entry in &compiled.reinstatements {
            reinstate_map.insert(entry.seat.as_str(), entry.expected_revocation_epoch);
        }
        let compiled_revoked_set: BTreeSet<&str> =
            compiled.revoked_seats.iter().map(String::as_str).collect();
        let prior_revoked_set: BTreeSet<&str> =
            ledger.revoked_seats.iter().map(String::as_str).collect();

        for (&seat, &expected_epoch) in &reinstate_map {
            if !prior_revoked_set.contains(seat) || expected_epoch != ledger.revocation_epoch {
                return Err(AppError::PolicyInvalid);
            }
        }
        for seat in &ledger.revoked_seats {
            if compiled.seat_index.contains_key(seat)
                && !compiled_revoked_set.contains(seat.as_str())
            {
                match reinstate_map.get(seat.as_str()) {
                    Some(&expected) if expected == ledger.revocation_epoch => {}
                    _ => return Err(AppError::PolicyInvalid),
                }
            }
        }

        // Preserve ALL outstanding prior revocations independently of topology
        // membership unless explicitly reinstated against the live epoch.
        let mut merged_revoked = BTreeSet::new();
        for seat in &ledger.revoked_seats {
            if !reinstate_map.contains_key(seat.as_str()) {
                merged_revoked.insert(seat.clone());
            }
        }
        for seat in &compiled.revoked_seats {
            merged_revoked.insert(seat.clone());
        }
        (
            ledger.revocation_epoch,
            ledger.revoked_seats,
            merged_revoked.into_iter().collect::<Vec<String>>(),
        )
    } else {
        if !compiled.reinstatements.is_empty() {
            return Err(AppError::PolicyInvalid);
        }
        (0, Vec::new(), compiled.revoked_seats.clone())
    };
    let next_epoch = if prior_revoked != next_revoked_seats {
        prior_epoch.saturating_add(1)
    } else {
        prior_epoch
    };
    let next_ledger = RevocationLedger {
        schema: SCHEMA_REVOCATIONS.to_string(),
        revocation_epoch: next_epoch,
        revoked_seats: next_revoked_seats.clone(),
    };
    let ledger_bytes =
        serde_json::to_vec(&next_ledger).map_err(|_| AppError::AtomicPublishFailed)?;
    if ledger_bytes.len() > MAX_COMPILE_REVOCATIONS_BYTES {
        return Err(AppError::InputTooLarge);
    }

    let meta = GenerationMeta {
        schema: SCHEMA_GENERATION_META.to_string(),
        policy_generation: compiled.policy_generation,
        topology_generation: compiled.topology_generation,
        seats: compiled
            .seats
            .iter()
            .map(|s| MetaSeatRecord {
                id: s.id.clone(),
                index: s.index,
                class: s.class,
                supervisor: s.supervisor.clone(),
                revoked: s.revoked,
                gateway_alias: s.gateway_alias.clone(),
                gateway_target: s.gateway_target.clone(),
                contours: s.contours.clone(),
            })
            .collect(),
        raw_observe_masks: compiled.raw_observe_masks.clone(),
        raw_message_masks: compiled.raw_message_masks.clone(),
        principals: compiled.principals.clone(),
    };
    let meta_bytes = serde_json::to_vec(&meta).map_err(|_| AppError::AtomicPublishFailed)?;
    if meta_bytes.len() > MAX_POLICY_FILE_BYTES {
        return Err(AppError::InputTooLarge);
    }

    let gens_dir = store_dir.ensure_subdir("generations", 0o700, true)?;
    let final_gen_name = format!("gen-{:08}", compiled.policy_generation);
    if gens_dir.exists_entry(&final_gen_name)? {
        return Err(AppError::GenerationRollback);
    }

    let pid = std::process::id();
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_gen_name = format!("{final_gen_name}.tmp.{pid}.{seq}");
    let staging_dir = gens_dir.create_exclusive_subdir(&tmp_gen_name, 0o700)?;

    let stage_gen_result = (|| -> Result<(), AppError> {
        let seats_dir = staging_dir.create_exclusive_subdir("seats", 0o700)?;
        for seat in &compiled.seats {
            let file_name = format!("{}.json", seat.id);
            let bytes = serialize_seat_artifact(seat)?;
            seats_dir.write_file_atomic(&file_name, &bytes, 0o600)?;
        }
        seats_dir.sync_dir()?;
        staging_dir.write_file_atomic("meta.json", &meta_bytes, 0o600)?;
        staging_dir.write_file_atomic("revocations.json", &ledger_bytes, 0o600)?;
        staging_dir.sync_dir()
    })();

    drop(staging_dir);
    if let Err(err) = stage_gen_result {
        let _ = gens_dir.remove_dir_recursive(&tmp_gen_name);
        return Err(err);
    }

    if let Err(err) = gens_dir.rename_entry(&tmp_gen_name, &final_gen_name) {
        let _ = gens_dir.remove_dir_recursive(&tmp_gen_name);
        return Err(err);
    }

    // Phase 1b: stage ALL principal temp views, revocations temp, and current temp
    // BEFORE mutating current.json, revocations.json, or any live principals/*/view.json.
    let principals_dir = match store_dir.ensure_subdir("principals", 0o700, false) {
        Ok(dir) => dir,
        Err(err) => {
            let _ = gens_dir.remove_dir_recursive(&final_gen_name);
            return Err(err);
        }
    };

    let tmp_rev_name = format!(".revocations.json.tmp.{pid}.{seq}");
    let tmp_cur_name = format!(".current.json.tmp.{pid}.{seq}");
    // (seat_id, tmp_view_name, created_dir, existing_view_changes)
    let mut staged_views: Vec<(String, String, bool, bool)> =
        Vec::with_capacity(compiled.seats.len());
    let mut new_seat_ids: BTreeSet<String> = BTreeSet::new();

    let stage_all_result = (|| -> Result<(), AppError> {
        for seat in &compiled.seats {
            new_seat_ids.insert(seat.id.clone());
            let existed_before = principals_dir.exists_entry(&seat.id)?;
            let seat_dir = principals_dir.ensure_subdir(&seat.id, 0o700, false)?;
            let tmp_view = format!(".view.json.tmp.{pid}.{seq}");
            let bytes = serialize_seat_artifact(seat)?;
            let view_changed =
                match seat_dir.read_file_bounded("view.json", MAX_POLICY_FILE_BYTES, false) {
                    Ok(existing) => existing != bytes,
                    Err(_) => true,
                };
            seat_dir.stage_file_synced(&tmp_view, &bytes, 0o640)?;
            staged_views.push((seat.id.clone(), tmp_view, !existed_before, view_changed));
        }

        store_dir.stage_file_synced(&tmp_rev_name, &ledger_bytes, 0o600)?;

        let current = StoreCurrent {
            schema: SCHEMA_STORE_CURRENT.to_string(),
            active_generation: compiled.policy_generation,
            generation_dir: final_gen_name.clone(),
        };
        let cur_bytes =
            serde_json::to_vec_pretty(&current).map_err(|_| AppError::AtomicPublishFailed)?;
        store_dir.stage_file_synced(&tmp_cur_name, &cur_bytes, 0o600)?;
        Ok(())
    })();

    if let Err(err) = stage_all_result {
        let _ = store_dir.unlink_file_if_exists(&tmp_cur_name);
        let _ = store_dir.unlink_file_if_exists(&tmp_rev_name);
        for (seat_id, tmp_view, created_dir, _) in &staged_views {
            if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                let _ = seat_dir.unlink_file_if_exists(tmp_view);
            }
            if *created_dir {
                let _ = principals_dir.rmdir_if_empty(seat_id);
            }
        }
        let _ = gens_dir.remove_dir_recursive(&final_gen_name);
        return Err(err);
    }

    // On initial store bootstrap (no `current.json` and no `revocations.json` yet),
    // install `revocations.json` prior to switching `current.json` so readers never
    // observe an active `current.json` without `revocations.json`. On subsequent
    // generations, `revocations.json` already exists and stays untouched until
    // `current.json` commits atomically.
    let pre_installed_rev = if prior_current.is_none() && !store_dir.exists_entry("revocations.json")? {
        if let Err(err) = store_dir.rename_entry(&tmp_rev_name, "revocations.json") {
            let _ = store_dir.unlink_file_if_exists(&tmp_cur_name);
            let _ = store_dir.unlink_file_if_exists(&tmp_rev_name);
            for (seat_id, tmp_view, created_dir, _) in &staged_views {
                if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                    let _ = seat_dir.unlink_file_if_exists(tmp_view);
                }
                if *created_dir {
                    let _ = principals_dir.rmdir_if_empty(seat_id);
                }
            }
            let _ = gens_dir.remove_dir_recursive(&final_gen_name);
            return Err(err);
        }
        true
    } else {
        false
    };

    // Phase 1c: Durably mark every affected or removed managed export with `.view.pending`
    // immediately before the authoritative `current.json` switch so any crash or interruption
    // across the commit/activation window causes Mode B readers to fail closed until reconciled.
    let mut pending_marked: Vec<String> = Vec::new();
    let mark_pending_result = (|| -> Result<(), AppError> {
        for (seat_id, _, created_dir, view_changed) in &staged_views {
            if *view_changed && !*created_dir {
                let seat_dir = principals_dir.open_subdir(seat_id, false)?;
                pending_marked.push(seat_id.clone());
                seat_dir.write_file_atomic(VIEW_PENDING_MARKER, b"", 0o600)?;
            }
        }
        for removed in prior_seats.difference(&new_seat_ids) {
            if principals_dir.is_subdir_entry(removed)? {
                let old_dir = principals_dir.open_subdir(removed, false)?;
                pending_marked.push(removed.clone());
                old_dir.write_file_atomic(VIEW_PENDING_MARKER, b"", 0o600)?;
            }
        }
        Ok(())
    })();

    if let Err(err) = mark_pending_result {
        for seat_id in &pending_marked {
            if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                let _ = seat_dir.unlink_file_if_exists(VIEW_PENDING_MARKER);
                let _ = seat_dir.sync_dir();
            }
        }
        let _ = store_dir.unlink_file_if_exists(&tmp_cur_name);
        if pre_installed_rev {
            let _ = store_dir.unlink_file_if_exists("revocations.json");
        } else {
            let _ = store_dir.unlink_file_if_exists(&tmp_rev_name);
        }
        for (seat_id, tmp_view, created_dir, _) in &staged_views {
            if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                let _ = seat_dir.unlink_file_if_exists(tmp_view);
            }
            if *created_dir {
                let _ = principals_dir.rmdir_if_empty(seat_id);
            }
        }
        let _ = gens_dir.remove_dir_recursive(&final_gen_name);
        return Err(err);
    }

    // Phase 2: SINGLE AUTHORITATIVE COMMIT POINT (`rename_entry_no_sync` of `current.json`).
    // Roll back ONLY if `renameat` itself fails; once `renameat` succeeds, the new
    // generation is live-referenced by `current.json` and MUST NEVER be deleted even
    // if a subsequent durability `fsync` or activation step fails.
    if let Err(err) = store_dir.rename_entry_no_sync(&tmp_cur_name, "current.json") {
        for seat_id in &pending_marked {
            if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                let _ = seat_dir.unlink_file_if_exists(VIEW_PENDING_MARKER);
                let _ = seat_dir.sync_dir();
            }
        }
        let _ = store_dir.unlink_file_if_exists(&tmp_cur_name);
        if pre_installed_rev {
            let _ = store_dir.unlink_file_if_exists("revocations.json");
        } else {
            let _ = store_dir.unlink_file_if_exists(&tmp_rev_name);
        }
        for (seat_id, tmp_view, created_dir, _) in &staged_views {
            if let Ok(seat_dir) = principals_dir.open_subdir(seat_id, false) {
                let _ = seat_dir.unlink_file_if_exists(tmp_view);
            }
            if *created_dir {
                let _ = principals_dir.rmdir_if_empty(seat_id);
            }
        }
        let _ = gens_dir.remove_dir_recursive(&final_gen_name);
        return Err(err);
    }

    // Post-commit durability sync and activation (recoverable via `reconcile_store`).
    store_dir.sync_dir()?;

    if !pre_installed_rev {
        store_dir.rename_entry(&tmp_rev_name, "revocations.json")?;
    }

    for (seat_id, tmp_view, _, view_changed) in &staged_views {
        let seat_dir = principals_dir.open_subdir(seat_id, false)?;
        if *view_changed {
            seat_dir.rename_entry(tmp_view, "view.json")?;
            if seat_dir.exists_entry(VIEW_PENDING_MARKER)? {
                seat_dir.unlink_file_if_exists(VIEW_PENDING_MARKER)?;
                seat_dir.sync_dir()?;
            }
        } else {
            seat_dir.unlink_file_if_exists(tmp_view)?;
        }
    }

    for removed in prior_seats.difference(&new_seat_ids) {
        remove_managed_seat_dir_safely(&principals_dir, removed)?;
    }
    principals_dir.sync_dir()?;

    Ok(CompileSummary {
        status: "ok",
        active_generation: compiled.policy_generation,
        seat_count: compiled.seats.len(),
        revoked_count: next_revoked_seats.len(),
    })
}

fn serialize_seat_artifact(seat: &CompiledSeat) -> Result<Vec<u8>, AppError> {
    if let Some(view) = &seat.view {
        serialize_directory_view_preserving_version(view)
    } else {
        let tombstone = DirectoryRevoked {
            schema: SCHEMA_DIRECTORY_REVOKED.to_string(),
            seat: seat.id.clone(),
        };
        serde_json::to_vec_pretty(&tombstone).map_err(|_| AppError::AtomicPublishFailed)
    }
}

/// Immediately append `seat` to `<store>/revocations.json` (incrementing
/// `revocation_epoch`), overwrite `<store>/principals/<seat>/view.json` with
/// a fail-closed `directory-revoked/v1` tombstone, and scrub the revoked seat
/// from all other active principals' static views under an exclusive store lock.
pub fn revoke_seat(store_path: &Path, seat: &str) -> Result<RevocationLedger, AppError> {
    revoke_seat_with_hooks(store_path, seat, || {}, || Ok(()))
}

#[doc(hidden)]
pub fn revoke_seat_with_lock_hook<H>(
    store_path: &Path,
    seat: &str,
    before_file_flock: H,
) -> Result<RevocationLedger, AppError>
where
    H: FnOnce(),
{
    revoke_seat_with_hooks(store_path, seat, before_file_flock, || Ok(()))
}

#[cfg(test)]
fn revoke_seat_with_hook<F>(
    store_path: &Path,
    seat: &str,
    before_ledger_commit: F,
) -> Result<RevocationLedger, AppError>
where
    F: FnOnce() -> Result<(), AppError>,
{
    revoke_seat_with_hooks(store_path, seat, || {}, before_ledger_commit)
}

fn revoke_seat_with_hooks<H, F>(
    store_path: &Path,
    seat: &str,
    before_file_flock: H,
    before_ledger_commit: F,
) -> Result<RevocationLedger, AppError>
where
    H: FnOnce(),
    F: FnOnce() -> Result<(), AppError>,
{
    let _ = label_from_str(seat)?;
    let store_dir = DirHandle::open_existing(store_path, true)?;
    let _store_lock = store_dir.lock_exclusive_required_with_hook(".store.lock", before_file_flock)?;
    reconcile_store_locked(&store_dir)?;
    let Some(current) = load_store_current(&store_dir)? else {
        return Err(AppError::InputCustody);
    };
    let meta = load_generation_meta(&store_dir, &current)?;
    if !meta.seats.iter().any(|s| s.id == seat) {
        return Err(AppError::UnknownSeatRef);
    }

    let prior = load_effective_revocation_ledger(&store_dir, &current)?;
    let mut revoked_set = BTreeSet::new();
    for s in prior.revoked_seats {
        revoked_set.insert(s);
    }
    revoked_set.insert(seat.to_string());

    let next_ledger = RevocationLedger {
        schema: SCHEMA_REVOCATIONS.to_string(),
        revocation_epoch: prior.revocation_epoch.saturating_add(1),
        revoked_seats: revoked_set.iter().cloned().collect(),
    };
    let ledger_bytes =
        serde_json::to_vec(&next_ledger).map_err(|_| AppError::AtomicPublishFailed)?;
    if ledger_bytes.len() > MAX_POLICY_FILE_BYTES {
        return Err(AppError::InputTooLarge);
    }

    let principals_dir = store_dir.ensure_subdir("principals", 0o700, false)?;
    let tombstone = DirectoryRevoked {
        schema: SCHEMA_DIRECTORY_REVOKED.to_string(),
        seat: seat.to_string(),
    };
    let tomb_bytes =
        serde_json::to_vec_pretty(&tombstone).map_err(|_| AppError::AtomicPublishFailed)?;

    // Precompute every affected managed export BEFORE mutating `revocations.json`.
    let gens_dir = store_dir.open_subdir("generations", true)?;
    let active_dir = gens_dir.open_subdir(&current.generation_dir, true)?;
    let seats_dir = active_dir.open_subdir("seats", true)?;
    let mut updates: Vec<(String, Vec<u8>)> = Vec::new();
    updates.push((seat.to_string(), tomb_bytes));
    for rec in &meta.seats {
        if rec.revoked || revoked_set.contains(&rec.id) {
            continue;
        }
        let file_name = format!("{}.json", rec.id);
        let raw = seats_dir.read_file_bounded(&file_name, MAX_POLICY_FILE_BYTES, true)?;
        let base_view = parse_and_verify_view_bytes(&raw)?;
        if base_view.caller.seat != rec.id {
            return Err(AppError::PrincipalMismatch);
        }
        let filtered_rev = filter_live_revocations_into_view(
            base_view,
            &revoked_set,
            rec.gateway_target.as_deref(),
        )?;
        let filtered = filter_cooperative_restricted_into_view(filtered_rev, &meta, rec)?;
        let updated_bytes = serialize_directory_view_preserving_version(&filtered)?;
        let peer_dir = principals_dir.ensure_subdir(&rec.id, 0o700, false)?;
        let changed = match peer_dir.read_file_bounded("view.json", MAX_POLICY_FILE_BYTES, false) {
            Ok(existing) => existing != updated_bytes,
            Err(_) => true,
        };
        if changed {
            updates.push((rec.id.clone(), updated_bytes));
        }
    }

    // Durably mark every affected export `.view.pending` BEFORE committing `revocations.json`
    // so an interrupted revocation fails closed for Mode B readers until reconciled.
    // Track each seat BEFORE writing so even a post-rename `sync_dir` failure cleans it up.
    let pid = std::process::id();
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_rev_name = format!(".revocations.json.tmp.{pid}.{seq}");
    let mut marked: Vec<String> = Vec::new();
    let pre_commit_res = (|| -> Result<(), AppError> {
        for (seat_id, _) in &updates {
            let sdir = principals_dir.ensure_subdir(seat_id, 0o700, false)?;
            marked.push(seat_id.clone());
            sdir.write_file_atomic(VIEW_PENDING_MARKER, b"", 0o600)?;
        }
        store_dir.stage_file_synced(&tmp_rev_name, &ledger_bytes, 0o600)?;
        before_ledger_commit()?;
        store_dir.rename_entry_no_sync(&tmp_rev_name, "revocations.json")
    })();
    if let Err(err) = pre_commit_res {
        let _ = store_dir.unlink_file_if_exists(&tmp_rev_name);
        for seat_id in &marked {
            if let Ok(sdir) = principals_dir.open_subdir(seat_id, false) {
                let _ = sdir.unlink_file_if_exists(VIEW_PENDING_MARKER);
                let _ = sdir.sync_dir();
            }
        }
        return Err(err);
    }

    // Post-commit durability sync and managed export activation (recoverable via `reconcile_store`).
    store_dir.sync_dir()?;

    for (seat_id, bytes) in &updates {
        let sdir = principals_dir.ensure_subdir(seat_id, 0o700, false)?;
        sdir.write_file_atomic("view.json", bytes, 0o640)?;
        if sdir.exists_entry(VIEW_PENDING_MARKER)? {
            sdir.unlink_file_if_exists(VIEW_PENDING_MARKER)?;
            sdir.sync_dir()?;
        }
    }
    principals_dir.sync_dir()?;

    Ok(next_ledger)
}

#[derive(Deserialize)]
struct ViewSchemaPeek {
    schema: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ViewVersion {
    V1,
    V2,
    V3,
}

fn verify_directory_view_common(view: &DirectoryView, version: ViewVersion) -> Result<(), AppError> {
    let caller_label = label_from_str(&view.caller.seat)?;
    let valid_caller_tuple = match view.caller.class {
        SeatClass::Operator => {
            view.caller.trust_boundary == "owner_admin" && !view.caller.adversarial_isolation
        }
        SeatClass::Lead | SeatClass::Worker | SeatClass::Gateway => {
            (view.caller.trust_boundary == "same_uid_cooperative"
                && !view.caller.adversarial_isolation)
                || (view.caller.trust_boundary == "os_uid_isolated"
                    && view.caller.adversarial_isolation)
        }
        SeatClass::Guest => match version {
            ViewVersion::V3 => {
                view.caller.trust_boundary == "os_uid_guest" && view.caller.adversarial_isolation
            }
            ViewVersion::V1 | ViewVersion::V2 => {
                (view.caller.trust_boundary == "os_uid_guest" && view.caller.adversarial_isolation)
                    || (view.caller.trust_boundary == "same_uid_cooperative"
                        && !view.caller.adversarial_isolation)
            }
        },
    };
    if !valid_caller_tuple {
        return Err(AppError::ViewInvalid);
    }

    let is_guest = view.caller.class == SeatClass::Guest;
    if is_guest {
        if view.supervisor.is_some()
            || !view.peers.is_empty()
            || view.visible_peer_count != 0
            || view.guide_peers_truncated
        {
            return Err(AppError::ViewInvalid);
        }
        if let Some(gw) = &view.gateway {
            if gw.route_mode != ROUTE_MODE_GATEWAY_ONLY || gw.alias == view.caller.seat {
                return Err(AppError::ViewInvalid);
            }
            let _ = label_from_str(&gw.alias)?;
        }
    } else {
        if view.gateway.is_some() {
            return Err(AppError::ViewInvalid);
        }
        if let Some(sup) = &view.supervisor {
            if sup == &view.caller.seat {
                return Err(AppError::ViewInvalid);
            }
            let _ = label_from_str(sup)?;
        }
    }

    let mut seen_landlords: BTreeMap<&str, &LandlordView> = BTreeMap::new();
    match version {
        ViewVersion::V1 => {
            if view.landlord.is_some()
                || view.supervisor_preferred_channel.is_some()
                || !view.supervisor_channels.is_empty()
                || view.supervisor_landlord.is_some()
                || view
                    .gateway
                    .as_ref()
                    .is_some_and(|gw| gw.preferred_channel.is_some() || !gw.channels.is_empty())
                || view.peers.iter().any(|p| {
                    p.preferred_channel.is_some() || !p.channels.is_empty() || p.landlord.is_some()
                })
            {
                return Err(AppError::ViewInvalid);
            }
        }
        ViewVersion::V2 => {
            if view.landlord.is_some()
                || view.supervisor_preferred_channel.is_some()
                || view.supervisor_landlord.is_some()
                || view
                    .gateway
                    .as_ref()
                    .is_some_and(|gw| gw.preferred_channel.is_some())
                || view
                    .peers
                    .iter()
                    .any(|p| p.preferred_channel.is_some() || p.landlord.is_some())
            {
                return Err(AppError::ViewInvalid);
            }
            if let Some(sup) = &view.supervisor {
                validate_channel_list_order_unique(
                    &view.supervisor_channels,
                    1,
                    MAX_CHANNELS_PER_SEAT,
                )
                .map_err(|_| AppError::ViewInvalid)?;
                for ep in &view.supervisor_channels {
                    if ep.preferred {
                        return Err(AppError::ViewInvalid);
                    }
                    validate_seat_channel_endpoint(ep, sup).map_err(|_| AppError::ViewInvalid)?;
                }
            } else if !view.supervisor_channels.is_empty() {
                return Err(AppError::ViewInvalid);
            }

            if let Some(gw) = &view.gateway {
                validate_channel_list_order_unique(&gw.channels, 0, MAX_CHANNELS_PER_SEAT)
                    .map_err(|_| AppError::ViewInvalid)?;
                for ep in &gw.channels {
                    if ep.preferred {
                        return Err(AppError::ViewInvalid);
                    }
                    validate_gateway_channel_endpoint(ep).map_err(|_| AppError::ViewInvalid)?;
                }
            }
        }
        ViewVersion::V3 => {
            let Some(caller_lv) = &view.landlord else {
                return Err(AppError::ViewInvalid);
            };
            validate_wire_landlord_view(caller_lv)?;
            record_landlord_card(&mut seen_landlords, caller_lv)?;

            if let Some(sup) = &view.supervisor {
                validate_wire_seat_channels_v3(
                    &view.supervisor_channels,
                    view.supervisor_preferred_channel.as_ref(),
                    sup,
                )?;
                let Some(sup_lv) = &view.supervisor_landlord else {
                    return Err(AppError::ViewInvalid);
                };
                validate_wire_landlord_view(sup_lv)?;
                record_landlord_card(&mut seen_landlords, sup_lv)?;
                let expected_sup_src = if !sup_lv.inherited {
                    Some(sup.as_str())
                } else {
                    None
                };
                if sup_lv.source_seat.as_deref() != expected_sup_src {
                    return Err(AppError::ViewInvalid);
                }
            } else if view.supervisor_preferred_channel.is_some()
                || !view.supervisor_channels.is_empty()
                || view.supervisor_landlord.is_some()
            {
                return Err(AppError::ViewInvalid);
            }

            if let Some(gw) = &view.gateway {
                validate_wire_gateway_channels_v3(&gw.channels, gw.preferred_channel.as_ref())?;
            }

            // 1-hop provenance wire invariants for caller landlord.
            if is_guest {
                if caller_lv.inherited
                    || caller_lv.source_seat.as_deref() != Some(view.caller.seat.as_str())
                {
                    return Err(AppError::ViewInvalid);
                }
            } else if !caller_lv.inherited {
                if caller_lv.source_seat.as_deref() != Some(view.caller.seat.as_str()) {
                    return Err(AppError::ViewInvalid);
                }
            } else {
                match (&view.supervisor, &view.supervisor_landlord) {
                    (Some(sup), Some(sup_lv)) => {
                        if !landlord_cards_equal(caller_lv, sup_lv) {
                            return Err(AppError::ViewInvalid);
                        }
                        let expected_caller_src = if !sup_lv.inherited {
                            Some(sup.as_str())
                        } else {
                            None
                        };
                        if caller_lv.source_seat.as_deref() != expected_caller_src {
                            return Err(AppError::ViewInvalid);
                        }
                    }
                    (None, None) => {
                        if caller_lv.source_seat.is_some() {
                            return Err(AppError::ViewInvalid);
                        }
                    }
                    _ => return Err(AppError::ViewInvalid),
                }
            }
        }
    }

    if view.peers.len() != view.visible_peer_count
        || view.peers.len() > MAX_SEATS
        || view.guide_peers_truncated != (view.peers.len() > MAX_GUIDE_PEERS)
    {
        return Err(AppError::ViewInvalid);
    }

    let mut prev_seat: Option<&str> = None;
    let mut peer_labels = [EMPTY_LABEL; MAX_GUIDE_PEERS];
    for (idx, peer) in view.peers.iter().enumerate() {
        let peer_label = label_from_str(&peer.seat)?;
        if peer.seat == view.caller.seat || view.supervisor.as_deref() == Some(peer.seat.as_str()) {
            return Err(AppError::ViewInvalid);
        }
        if let Some(prev) = prev_seat
            && prev >= peer.seat.as_str()
        {
            return Err(AppError::ViewInvalid);
        }
        prev_seat = Some(peer.seat.as_str());

        if peer.domains.len() > MAX_DOMAINS_PER_SEAT || peer.tools.len() > MAX_TOOLS_PER_SEAT {
            return Err(AppError::ViewInvalid);
        }
        let mut prev_dom: Option<&str> = None;
        for dom in &peer.domains {
            let _ = label_from_str(dom)?;
            if let Some(prev) = prev_dom
                && prev >= dom.as_str()
            {
                return Err(AppError::ViewInvalid);
            }
            prev_dom = Some(dom.as_str());
        }
        let mut prev_tool: Option<&str> = None;
        for tool in &peer.tools {
            let _ = label_from_str(tool)?;
            if let Some(prev) = prev_tool
                && prev >= tool.as_str()
            {
                return Err(AppError::ViewInvalid);
            }
            prev_tool = Some(tool.as_str());
        }

        match version {
            ViewVersion::V1 => {}
            ViewVersion::V2 => {
                if peer.can_message {
                    validate_channel_list_order_unique(&peer.channels, 1, MAX_CHANNELS_PER_SEAT)
                        .map_err(|_| AppError::ViewInvalid)?;
                    for ep in &peer.channels {
                        if ep.preferred {
                            return Err(AppError::ViewInvalid);
                        }
                        validate_seat_channel_endpoint(ep, &peer.seat)
                            .map_err(|_| AppError::ViewInvalid)?;
                    }
                } else if !peer.channels.is_empty() {
                    return Err(AppError::ViewInvalid);
                }
            }
            ViewVersion::V3 => {
                if peer.can_message {
                    validate_wire_seat_channels_v3(
                        &peer.channels,
                        peer.preferred_channel.as_ref(),
                        &peer.seat,
                    )?;
                } else if peer.preferred_channel.is_some() || !peer.channels.is_empty() {
                    return Err(AppError::ViewInvalid);
                }
                let Some(peer_lv) = &peer.landlord else {
                    return Err(AppError::ViewInvalid);
                };
                validate_wire_landlord_view(peer_lv)?;
                record_landlord_card(&mut seen_landlords, peer_lv)?;
                let expected_peer_src = if !peer_lv.inherited {
                    Some(peer.seat.as_str())
                } else {
                    None
                };
                if peer_lv.source_seat.as_deref() != expected_peer_src {
                    return Err(AppError::ViewInvalid);
                }
            }
        }

        if idx < MAX_GUIDE_PEERS {
            peer_labels[idx] = peer_label;
        }
    }

    let guide_peer_count =
        u8::try_from(view.peers.len().min(MAX_GUIDE_PEERS)).map_err(|_| AppError::ViewInvalid)?;
    let visible_peer_count =
        u8::try_from(view.visible_peer_count).map_err(|_| AppError::ViewInvalid)?;

    let escalation_label = if let Some(sup) = &view.supervisor {
        label_from_str(sup)?
    } else if let Some(gw) = &view.gateway {
        label_from_str(&gw.alias)?
    } else {
        EMPTY_LABEL
    };

    let reconstructed = ProjectedView {
        caller: 0,
        caller_is_guest: is_guest,
        supervisor: if !is_guest && view.supervisor.is_some() {
            1
        } else {
            NO_SEAT
        },
        gateway: if is_guest && view.gateway.is_some() {
            1
        } else {
            NO_SEAT
        },
        visible_mask: 0,
        peer_mask: 0,
        messageable_mask: 0,
        visible_peer_count,
        peers_truncated: view.guide_peers_truncated,
        guide_peers: [NO_SEAT; MAX_GUIDE_PEERS],
        guide_peer_count,
    };

    let expected_guide = match version {
        ViewVersion::V1 | ViewVersion::V2 => {
            render_guide_string(&reconstructed, &caller_label, &escalation_label, &peer_labels)?
        }
        ViewVersion::V3 => {
            let caller_lv = view.landlord.as_ref().ok_or(AppError::ViewInvalid)?;
            let landlord_label =
                label_from_str(&caller_lv.id).map_err(|_| AppError::ViewInvalid)?;
            let primary_contact = contact_from_str(&caller_lv.preferred_channel.target)
                .map_err(|_| AppError::ViewInvalid)?;
            render_guide_string_with_landlord(
                &reconstructed,
                &caller_label,
                &escalation_label,
                &peer_labels,
                &landlord_label,
                &primary_contact,
            )?
        }
    };
    if expected_guide != view.guide_block || view.guide_block.len() > MAX_GUIDE_BYTES {
        return Err(AppError::ViewInvalid);
    }

    Ok(())
}

pub fn verify_directory_view(view: &DirectoryView) -> Result<(), AppError> {
    match view.schema.as_str() {
        SCHEMA_DIRECTORY_VIEW_V1 => verify_directory_view_common(view, ViewVersion::V1),
        SCHEMA_DIRECTORY_VIEW_V2 => verify_directory_view_common(view, ViewVersion::V2),
        SCHEMA_DIRECTORY_VIEW_V3 => verify_directory_view_common(view, ViewVersion::V3),
        _ => Err(AppError::ViewInvalid),
    }
}

pub fn parse_and_verify_view_bytes(bytes: &[u8]) -> Result<DirectoryView, AppError> {
    if let Ok(revoked) = from_json_slice_strict::<DirectoryRevoked>(bytes)
        && revoked.schema == SCHEMA_DIRECTORY_REVOKED
    {
        return Err(AppError::Revoked);
    }
    let peek: ViewSchemaPeek =
        from_json_slice_strict(bytes).map_err(|_| AppError::ViewInvalid)?;
    match peek.schema.as_str() {
        SCHEMA_DIRECTORY_VIEW_V1 => {
            let v1: DirectoryViewV1 =
                from_json_slice_strict(bytes).map_err(|_| AppError::ViewInvalid)?;
            let view = DirectoryView::from(v1);
            verify_directory_view_common(&view, ViewVersion::V1)?;
            Ok(view)
        }
        SCHEMA_DIRECTORY_VIEW_V2 => {
            let v2: DirectoryViewV2 =
                from_json_slice_strict(bytes).map_err(|_| AppError::ViewInvalid)?;
            let view = DirectoryView::from(v2);
            verify_directory_view_common(&view, ViewVersion::V2)?;
            Ok(view)
        }
        SCHEMA_DIRECTORY_VIEW_V3 => {
            let v3: DirectoryViewV3 =
                from_json_slice_strict(bytes).map_err(|_| AppError::ViewInvalid)?;
            let view = DirectoryView::from(v3);
            verify_directory_view_common(&view, ViewVersion::V3)?;
            Ok(view)
        }
        _ => Err(AppError::ViewInvalid),
    }
}

/// Load a `directory-view/v3` (or legacy `directory-view/v2` / `directory-view/v1`)
/// file via descriptor-anchored custody, fail closed on `directory-revoked/v1`,
/// validate all labels, channels, preferred designations, and landlord cards,
/// and re-render `guide_block` via `pulse_core::render` to reject tampering.
pub fn load_and_verify_view(view_path: &Path) -> Result<DirectoryView, AppError> {
    let bytes = read_view_file_anchored(view_path, MAX_POLICY_FILE_BYTES)?;
    parse_and_verify_view_bytes(&bytes)
}

fn rerender_view_guide_block(view: &DirectoryView) -> Result<String, AppError> {
    let caller_label = label_from_str(&view.caller.seat)?;
    let is_guest = view.caller.class == SeatClass::Guest;
    let escalation_label = if let Some(sup) = &view.supervisor {
        label_from_str(sup)?
    } else if let Some(gw) = &view.gateway {
        label_from_str(&gw.alias)?
    } else {
        EMPTY_LABEL
    };
    let mut peer_labels = [EMPTY_LABEL; MAX_GUIDE_PEERS];
    for (idx, peer) in view.peers.iter().take(MAX_GUIDE_PEERS).enumerate() {
        peer_labels[idx] = label_from_str(&peer.seat)?;
    }
    let guide_peer_count =
        u8::try_from(view.peers.len().min(MAX_GUIDE_PEERS)).map_err(|_| AppError::ViewInvalid)?;
    let visible_peer_count =
        u8::try_from(view.visible_peer_count).map_err(|_| AppError::ViewInvalid)?;
    let reconstructed = ProjectedView {
        caller: 0,
        caller_is_guest: is_guest,
        supervisor: if !is_guest && view.supervisor.is_some() {
            1
        } else {
            NO_SEAT
        },
        gateway: if is_guest && view.gateway.is_some() {
            1
        } else {
            NO_SEAT
        },
        visible_mask: 0,
        peer_mask: 0,
        messageable_mask: 0,
        visible_peer_count,
        peers_truncated: view.guide_peers_truncated,
        guide_peers: [NO_SEAT; MAX_GUIDE_PEERS],
        guide_peer_count,
    };
    if view.schema == SCHEMA_DIRECTORY_VIEW_V3 {
        let caller_lv = view.landlord.as_ref().ok_or(AppError::ViewInvalid)?;
        let landlord_label = label_from_str(&caller_lv.id).map_err(|_| AppError::ViewInvalid)?;
        let primary_contact = contact_from_str(&caller_lv.preferred_channel.target)
            .map_err(|_| AppError::ViewInvalid)?;
        render_guide_string_with_landlord(
            &reconstructed,
            &caller_label,
            &escalation_label,
            &peer_labels,
            &landlord_label,
            &primary_contact,
        )
    } else {
        render_guide_string(&reconstructed, &caller_label, &escalation_label, &peer_labels)
    }
}

fn serialize_directory_view_preserving_version(view: &DirectoryView) -> Result<Vec<u8>, AppError> {
    let bytes = match view.schema.as_str() {
        SCHEMA_DIRECTORY_VIEW_V1 => {
            let v1 = DirectoryViewV1::from_view(view);
            serde_json::to_vec_pretty(&v1).map_err(|_| AppError::AtomicPublishFailed)?
        }
        SCHEMA_DIRECTORY_VIEW_V2 => {
            let v2 = DirectoryViewV2::from_view(view);
            serde_json::to_vec_pretty(&v2).map_err(|_| AppError::AtomicPublishFailed)?
        }
        SCHEMA_DIRECTORY_VIEW_V3 => {
            let v3 = DirectoryViewV3::try_from_view(view)?;
            serde_json::to_vec(&v3).map_err(|_| AppError::AtomicPublishFailed)?
        }
        _ => return Err(AppError::ViewInvalid),
    };
    if bytes.len() > MAX_POLICY_FILE_BYTES {
        return Err(AppError::InputTooLarge);
    }
    Ok(bytes)
}

fn filter_live_revocations_into_view(
    mut view: DirectoryView,
    revoked_set: &BTreeSet<String>,
    caller_gateway_target: Option<&str>,
) -> Result<DirectoryView, AppError> {
    let mut changed = false;
    if let Some(sup) = &view.supervisor
        && revoked_set.contains(sup)
    {
        view.supervisor = None;
        view.supervisor_preferred_channel = None;
        view.supervisor_channels.clear();
        view.supervisor_landlord = None;
        changed = true;
    }
    if view.gateway.is_some()
        && let Some(gw_target) = caller_gateway_target
        && revoked_set.contains(gw_target)
    {
        view.gateway = None;
        changed = true;
    }
    let before = view.peers.len();
    view.peers.retain(|p| !revoked_set.contains(&p.seat));
    if view.peers.len() != before {
        view.visible_peer_count = view.peers.len();
        view.guide_peers_truncated = view.peers.len() > MAX_GUIDE_PEERS;
        changed = true;
    }
    if let Some(lv) = &mut view.landlord
        && lv
            .source_seat
            .as_deref()
            .is_some_and(|s| revoked_set.contains(s))
    {
        lv.source_seat = None;
    }
    if let Some(lv) = &mut view.supervisor_landlord
        && lv
            .source_seat
            .as_deref()
            .is_some_and(|s| revoked_set.contains(s))
    {
        lv.source_seat = None;
    }
    for peer in &mut view.peers {
        if let Some(lv) = &mut peer.landlord
            && lv
                .source_seat
                .as_deref()
                .is_some_and(|s| revoked_set.contains(s))
        {
            lv.source_seat = None;
        }
    }
    if changed {
        view.guide_block = rerender_view_guide_block(&view)?;
    }
    verify_directory_view(&view)?;
    Ok(view)
}

fn filter_cooperative_restricted_into_view(
    mut view: DirectoryView,
    meta: &GenerationMeta,
    caller_rec: &MetaSeatRecord,
) -> Result<DirectoryView, AppError> {
    let caller_binding = meta.principals.iter().find(|p| p.seat == caller_rec.id);
    if !is_cooperative_seat(caller_rec.class, caller_binding) {
        return Ok(view);
    }
    let caller_contours: BTreeSet<&str> = caller_rec.contours.iter().map(String::as_str).collect();
    let is_restricted = |target_id: &str| -> bool {
        if target_id == caller_rec.id {
            return false;
        }
        let Some(target_rec) = meta.seats.iter().find(|s| s.id == target_id) else {
            return true;
        };
        let target_contours: BTreeSet<&str> =
            target_rec.contours.iter().map(String::as_str).collect();
        let target_isolated = meta.principals.iter().any(|p| {
            p.seat == target_rec.id && p.execution_class.adversarial_isolation()
        });
        is_restricted_for_cooperative_seat(
            caller_rec.class,
            caller_binding,
            &caller_contours,
            &target_contours,
            target_rec.class,
            target_isolated,
        )
    };

    let mut changed = false;
    if let Some(sup) = &view.supervisor
        && is_restricted(sup)
    {
        view.supervisor = None;
        view.supervisor_preferred_channel = None;
        view.supervisor_channels.clear();
        view.supervisor_landlord = None;
        changed = true;
    }
    let before = view.peers.len();
    view.peers.retain(|p| !is_restricted(&p.seat));
    if view.peers.len() != before {
        view.visible_peer_count = view.peers.len();
        view.guide_peers_truncated = view.peers.len() > MAX_GUIDE_PEERS;
        changed = true;
    }
    if let Some(lv) = &mut view.landlord
        && lv.inherited
        && lv.source_seat.as_deref().is_some_and(&is_restricted)
    {
        lv.source_seat = None;
    }
    if let Some(lv) = &mut view.supervisor_landlord
        && lv.source_seat.as_deref().is_some_and(&is_restricted)
    {
        lv.source_seat = None;
    }
    for peer in &mut view.peers {
        if let Some(lv) = &mut peer.landlord
            && lv.source_seat.as_deref().is_some_and(&is_restricted)
        {
            lv.source_seat = None;
        }
    }
    if changed {
        view.guide_block = rerender_view_guide_block(&view)?;
    }
    verify_directory_view(&view)?;
    Ok(view)
}

/// Resolve a kernel-authenticated `VerifiedPeerUid` against the active generation's
/// owner store + `revocations.json`, returning the verified `DirectoryView`.
pub fn load_seat_from_store(
    store_path: &Path,
    peer: VerifiedPeerUid,
) -> Result<DirectoryView, AppError> {
    let store_dir = DirHandle::open_existing(store_path, true)?;
    let _shared_lock = store_dir.lock_shared_required(".store.lock")?;
    let Some(current) = load_store_current(&store_dir)? else {
        return Err(AppError::InputCustody);
    };
    let ledger = load_effective_revocation_ledger(&store_dir, &current)?;
    let meta = load_generation_meta(&store_dir, &current)?;
    let Some(recheck) = load_store_current(&store_dir)? else {
        return Err(AppError::InputCustody);
    };
    if recheck.active_generation != current.active_generation
        || recheck.generation_dir != current.generation_dir
    {
        return Err(AppError::ViewInvalid);
    }

    let matches: Vec<&PrincipalBinding> = meta
        .principals
        .iter()
        .filter(|p| p.uid == peer.as_raw())
        .collect();
    if matches.is_empty() {
        return Err(AppError::CallerUnknown);
    }
    if matches.len() > 1 {
        return Err(AppError::CallerAmbiguous);
    }
    let binding = matches[0];

    let mut revoked_set = BTreeSet::new();
    for s in &ledger.revoked_seats {
        revoked_set.insert(s.clone());
    }
    let seat_rec = meta
        .seats
        .iter()
        .find(|s| s.id == binding.seat)
        .ok_or(AppError::CallerUnknown)?;
    if seat_rec.revoked || revoked_set.contains(&binding.seat) {
        return Err(AppError::Revoked);
    }

    let gens_dir = store_dir.open_subdir("generations", true)?;
    let active_dir = gens_dir.open_subdir(&current.generation_dir, true)?;
    let seats_dir = active_dir.open_subdir("seats", true)?;
    let file_name = format!("{}.json", binding.seat);
    let bytes = seats_dir.read_file_bounded(&file_name, MAX_POLICY_FILE_BYTES, true)?;
    let view = parse_and_verify_view_bytes(&bytes)?;
    if view.caller.seat != binding.seat {
        return Err(AppError::PrincipalMismatch);
    }
    let filtered_rev =
        filter_live_revocations_into_view(view, &revoked_set, seat_rec.gateway_target.as_deref())?;
    filter_cooperative_restricted_into_view(filtered_rev, &meta, seat_rec)
}

fn rebuild_graph_from_meta(meta: &GenerationMeta) -> Result<(PolicyGraph, BTreeMap<String, u8>), AppError> {
    if meta.seats.is_empty() || meta.seats.len() > MAX_SEATS {
        return Err(AppError::PolicyInvalid);
    }
    let seat_count = u8::try_from(meta.seats.len()).map_err(|_| AppError::PolicyInvalid)?;
    let mut seat_index = BTreeMap::new();
    for (i, rec) in meta.seats.iter().enumerate() {
        let i_u8 = u8::try_from(i).map_err(|_| AppError::PolicyInvalid)?;
        if rec.index != i_u8 {
            return Err(AppError::PolicyInvalid);
        }
        let _ = label_from_str(&rec.id)?;
        if seat_index.insert(rec.id.clone(), i_u8).is_some() {
            return Err(AppError::PolicyInvalid);
        }
    }

    let mut supervisors = [NO_SEAT; MAX_SEATS];
    let mut is_guest: u64 = 0;
    let mut is_gateway: u64 = 0;
    let mut gateway_target = [NO_SEAT; MAX_SEATS];
    let mut revoked_mask: u64 = 0;

    for (i, rec) in meta.seats.iter().enumerate() {
        let i_u8 = u8::try_from(i).map_err(|_| AppError::PolicyInvalid)?;
        if rec.class == SeatClass::Guest {
            is_guest |= bit_of(i_u8);
        }
        if rec.class == SeatClass::Gateway {
            is_gateway |= bit_of(i_u8);
        }
        if rec.revoked {
            revoked_mask |= bit_of(i_u8);
        }
        if let Some(sup) = &rec.supervisor {
            let Some(&sup_idx) = seat_index.get(sup) else {
                return Err(AppError::PolicyInvalid);
            };
            supervisors[i] = sup_idx;
        }
        if let Some(gw) = &rec.gateway_target {
            let Some(&gw_idx) = seat_index.get(gw) else {
                return Err(AppError::PolicyInvalid);
            };
            gateway_target[i] = gw_idx;
        }
    }

    if meta.raw_observe_masks.len() != meta.seats.len()
        || meta.raw_message_masks.len() != meta.seats.len()
    {
        return Err(AppError::ViewInvalid);
    }

    let mut seat_principal: BTreeMap<&str, &PrincipalBinding> = BTreeMap::new();
    for p in &meta.principals {
        seat_principal.insert(p.seat.as_str(), p);
    }

    let valid_mask = if usize::from(seat_count) >= MAX_SEATS {
        u64::MAX
    } else {
        (1u64 << seat_count) - 1
    };

    let mut observe_grants = [0u64; MAX_SEATS];
    let mut message_grants = [0u64; MAX_SEATS];
    for (from_i, caller_rec) in meta.seats.iter().enumerate() {
        let raw_obs = meta.raw_observe_masks[from_i];
        let raw_msg = meta.raw_message_masks[from_i];
        if (raw_obs & !valid_mask) != 0
            || (raw_msg & !valid_mask) != 0
            || (raw_msg & !raw_obs) != 0
        {
            observe_grants[from_i] = raw_obs;
            message_grants[from_i] = raw_msg;
            continue;
        }
        let caller_binding = seat_principal.get(caller_rec.id.as_str()).copied();
        if !is_cooperative_seat(caller_rec.class, caller_binding) {
            observe_grants[from_i] = raw_obs;
            message_grants[from_i] = raw_msg;
            continue;
        }
        let caller_contours: BTreeSet<&str> =
            caller_rec.contours.iter().map(String::as_str).collect();
        if supervisors[from_i] != NO_SEAT {
            let sup_rec = &meta.seats[usize::from(supervisors[from_i])];
            let sup_contours: BTreeSet<&str> =
                sup_rec.contours.iter().map(String::as_str).collect();
            let sup_isolated = seat_principal
                .get(sup_rec.id.as_str())
                .is_some_and(|p| p.execution_class.adversarial_isolation());
            if is_restricted_for_cooperative_seat(
                caller_rec.class,
                caller_binding,
                &caller_contours,
                &sup_contours,
                sup_rec.class,
                sup_isolated,
            ) {
                supervisors[from_i] = NO_SEAT;
            }
        }
        for to_idx in 0..seat_count {
            let obs_set = has_bit(raw_obs, to_idx);
            let msg_set = has_bit(raw_msg, to_idx);
            if !obs_set && !msg_set {
                continue;
            }
            let target_rec = &meta.seats[usize::from(to_idx)];
            let target_contours: BTreeSet<&str> =
                target_rec.contours.iter().map(String::as_str).collect();
            let target_isolated = seat_principal
                .get(target_rec.id.as_str())
                .is_some_and(|p| p.execution_class.adversarial_isolation());
            let withhold = is_restricted_for_cooperative_seat(
                caller_rec.class,
                caller_binding,
                &caller_contours,
                &target_contours,
                target_rec.class,
                target_isolated,
            );
            if !withhold {
                if obs_set {
                    observe_grants[from_i] |= bit_of(to_idx);
                }
                if msg_set {
                    message_grants[from_i] |= bit_of(to_idx);
                }
            }
        }
    }

    let graph = PolicyGraph {
        seat_count,
        supervisors,
        is_guest,
        is_gateway,
        observe_grants,
        message_grants,
        gateway_target,
        revoked_mask,
    };
    pulse_core::supervision::validate_policy(&graph).map_err(AppError::from)?;
    Ok((graph, seat_index))
}

fn deny_delivery(
    caller: Option<String>,
    target: &str,
    request_id: &str,
    bound_generation: u64,
    revocation_epoch: u64,
    code: DeliveryRefusalCode,
) -> DeliveryAuthDecision {
    DeliveryAuthDecision {
        schema: SCHEMA_DELIVERY_AUTH.to_string(),
        caller,
        target: target.to_string(),
        request_id: request_id.to_string(),
        bound_generation,
        revocation_epoch,
        permitted: false,
        mode: None,
        refusal_code: Some(code),
    }
}

/// Authoritative kernel-authenticated delivery check for Host enforcement (`SPEC-004`).
/// Accepts ONLY a sealed `VerifiedPeerUid`, consults live `current.json`,
/// `revocations.json`, and owner `meta.json`, and adjudicates strictly via
/// `pulse_core::visibility::can_observe` and `pulse_core::routing::check_route`.
pub fn authorize_delivery_for_peer(
    store_path: &Path,
    peer: VerifiedPeerUid,
    target: &str,
    request_id: &str,
) -> DeliveryAuthDecision {
    let Ok(store_dir) = DirHandle::open_existing(store_path, true) else {
        return deny_delivery(
            None,
            target,
            request_id,
            0,
            0,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    let Ok(_shared_lock) = store_dir.lock_shared_required(".store.lock") else {
        return deny_delivery(
            None,
            target,
            request_id,
            0,
            0,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    let Ok(Some(current)) = load_store_current(&store_dir) else {
        return deny_delivery(
            None,
            target,
            request_id,
            0,
            0,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    let Ok(ledger) = load_effective_revocation_ledger(&store_dir, &current) else {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            0,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    let rev_epoch = ledger.revocation_epoch;
    let Ok(meta) = load_generation_meta(&store_dir, &current) else {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    let Ok(Some(recheck)) = load_store_current(&store_dir) else {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };
    if recheck.active_generation != current.active_generation
        || recheck.generation_dir != current.generation_dir
    {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    }
    let Ok((mut graph, seat_index)) = rebuild_graph_from_meta(&meta) else {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::PolicyUnavailable,
        );
    };

    let mut revoked_set = BTreeSet::new();
    for seat in &ledger.revoked_seats {
        revoked_set.insert(seat.clone());
        if let Some(&idx) = seat_index.get(seat) {
            graph.revoked_mask |= bit_of(idx);
        }
    }

    let matches: Vec<&PrincipalBinding> = meta
        .principals
        .iter()
        .filter(|p| p.uid == peer.as_raw())
        .collect();
    if matches.is_empty() {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::CallerUnknown,
        );
    }
    if matches.len() > 1 {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::CallerAmbiguous,
        );
    }

    let binding = matches[0];
    let caller_seat = binding.seat.clone();
    let Some(&caller_idx) = seat_index.get(&caller_seat) else {
        return deny_delivery(
            None,
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::CallerUnknown,
        );
    };
    let caller_rec = &meta.seats[usize::from(caller_idx)];
    if caller_rec.revoked || revoked_set.contains(&caller_seat) {
        return deny_delivery(
            Some(caller_seat),
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::Revoked,
        );
    }

    if label_from_str(target).is_err() {
        return deny_delivery(
            Some(caller_seat),
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::AccessDenied,
        );
    }

    let target_idx = if caller_rec.class == SeatClass::Guest {
        if caller_rec.gateway_alias.as_deref() == Some(target) {
            caller_rec
                .gateway_target
                .as_deref()
                .and_then(|gw| seat_index.get(gw).copied())
        } else {
            None
        }
    } else {
        seat_index.get(target).copied()
    };

    let Some(target_idx) = target_idx else {
        return deny_delivery(
            Some(caller_seat),
            target,
            request_id,
            current.active_generation,
            rev_epoch,
            DeliveryRefusalCode::AccessDenied,
        );
    };

    let is_withheld_same_uid_grant = || -> bool {
        if binding.execution_class != ExecutionClass::SameUidLead || target_idx == caller_idx {
            return false;
        }
        let target_rec = &meta.seats[usize::from(target_idx)];
        if target_rec.revoked || revoked_set.contains(&target_rec.id) {
            return false;
        }
        let has_configured_grant = has_bit(
            meta.raw_observe_masks[usize::from(caller_idx)],
            target_idx,
        ) || has_bit(
            meta.raw_message_masks[usize::from(caller_idx)],
            target_idx,
        );
        if !has_configured_grant {
            return false;
        }
        let target_isolated = meta.principals.iter().any(|p| {
            p.seat == target_rec.id && p.execution_class.adversarial_isolation()
        });
        let caller_contours: BTreeSet<&str> =
            caller_rec.contours.iter().map(String::as_str).collect();
        let target_contours: BTreeSet<&str> =
            target_rec.contours.iter().map(String::as_str).collect();
        is_restricted_for_cooperative_seat(
            caller_rec.class,
            Some(binding),
            &caller_contours,
            &target_contours,
            target_rec.class,
            target_isolated,
        )
    };

    match pulse_core::visibility::can_observe(&graph, caller_idx, target_idx) {
        Ok(true) => {}
        Ok(false) => {
            let code = if is_withheld_same_uid_grant() {
                DeliveryRefusalCode::IsolationRequired
            } else {
                DeliveryRefusalCode::AccessDenied
            };
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                code,
            );
        }
        Err(pulse_core::CoreError::Revoked) => {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::Revoked,
            );
        }
        Err(_) => {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::PolicyUnavailable,
            );
        }
    }

    let decision = match pulse_core::routing::check_route(&graph, caller_idx, target_idx) {
        Ok(d) => d,
        Err(pulse_core::CoreError::AccessDenied) => {
            let code = if is_withheld_same_uid_grant() {
                DeliveryRefusalCode::IsolationRequired
            } else {
                DeliveryRefusalCode::AccessDenied
            };
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                code,
            );
        }
        Err(pulse_core::CoreError::RouteDenied) => {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::RouteDenied,
            );
        }
        Err(pulse_core::CoreError::Revoked) => {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::Revoked,
            );
        }
        Err(_) => {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::PolicyUnavailable,
            );
        }
    };

    if binding.execution_class == ExecutionClass::SameUidLead {
        let target_rec = &meta.seats[usize::from(target_idx)];
        let target_isolated = meta.principals.iter().any(|p| {
            p.seat == target_rec.id && p.execution_class.adversarial_isolation()
        });
        let caller_contours: BTreeSet<&str> =
            caller_rec.contours.iter().map(String::as_str).collect();
        let target_contours: BTreeSet<&str> =
            target_rec.contours.iter().map(String::as_str).collect();
        if is_restricted_for_cooperative_seat(
            caller_rec.class,
            Some(binding),
            &caller_contours,
            &target_contours,
            target_rec.class,
            target_isolated,
        ) {
            return deny_delivery(
                Some(caller_seat),
                target,
                request_id,
                current.active_generation,
                rev_epoch,
                DeliveryRefusalCode::IsolationRequired,
            );
        }
    }

    DeliveryAuthDecision {
        schema: SCHEMA_DELIVERY_AUTH.to_string(),
        caller: Some(caller_seat),
        target: target.to_string(),
        request_id: request_id.to_string(),
        bound_generation: current.active_generation,
        revocation_epoch: rev_epoch,
        permitted: true,
        mode: Some(decision.mode.into()),
        refusal_code: None,
    }
}

fn select_route_channels(
    view: &DirectoryView,
    mode: WireRouteMode,
    target: &str,
) -> Vec<ChannelEndpoint> {
    match mode {
        WireRouteMode::AskSupervisor => view.supervisor_channels.clone(),
        WireRouteMode::AskPeer => view
            .peers
            .iter()
            .find(|p| p.seat == target && p.can_message)
            .map(|p| p.channels.clone())
            .unwrap_or_default(),
        WireRouteMode::GatewayOnly => view
            .gateway
            .as_ref()
            .map(|gw| gw.channels.clone())
            .unwrap_or_default(),
    }
}

fn select_preferred_channel(
    view: &DirectoryView,
    mode: WireRouteMode,
    target: &str,
) -> Option<ChannelEndpoint> {
    match mode {
        WireRouteMode::AskSupervisor => view.supervisor_preferred_channel.clone(),
        WireRouteMode::AskPeer => view
            .peers
            .iter()
            .find(|p| p.seat == target && p.can_message)
            .and_then(|p| p.preferred_channel.clone()),
        WireRouteMode::GatewayOnly => view
            .gateway
            .as_ref()
            .and_then(|gw| gw.preferred_channel.clone()),
    }
}

fn select_route_landlord(
    view: &DirectoryView,
    mode: WireRouteMode,
    target: &str,
) -> Option<LandlordView> {
    match mode {
        WireRouteMode::AskSupervisor => view.supervisor_landlord.clone(),
        WireRouteMode::AskPeer => view
            .peers
            .iter()
            .find(|p| p.seat == target && p.can_message)
            .and_then(|p| p.landlord.clone()),
        WireRouteMode::GatewayOnly => None,
    }
}

/// Adjudicate a route locally against a verified `DirectoryView` via
/// `pulse_core::routing::check_local_route`.
pub fn route_from_view(view: &DirectoryView, target: &str) -> Result<LocalRouteOutput, AppError> {
    let _ = label_from_str(target)?;
    let caller_is_guest = view.caller.class == SeatClass::Guest;
    let target_is_self = target == view.caller.seat;
    let target_matches_gateway = view
        .gateway
        .as_ref()
        .is_some_and(|gw| gw.alias == target && gw.route_mode == ROUTE_MODE_GATEWAY_ONLY);
    let target_is_supervisor = !caller_is_guest && view.supervisor.as_deref() == Some(target);
    let peer_opt = view.peers.iter().find(|p| p.seat == target);
    let target_observed =
        target_is_self || target_matches_gateway || target_is_supervisor || peer_opt.is_some();
    let target_messageable = target_matches_gateway
        || target_is_supervisor
        || peer_opt.is_some_and(|p| p.can_message);

    let mode = pulse_core::routing::check_local_route(
        caller_is_guest,
        target_is_self,
        target_matches_gateway,
        target_is_supervisor,
        target_observed,
        target_messageable,
    )
    .map_err(AppError::from)?;

    let wire_mode = WireRouteMode::from(mode);
    let preferred_channel = select_preferred_channel(view, wire_mode, target);
    let channels = select_route_channels(view, wire_mode, target);
    let landlord = select_route_landlord(view, wire_mode, target);

    Ok(LocalRouteOutput {
        caller: view.caller.seat.clone(),
        target: target.to_string(),
        permitted: true,
        mode: wire_mode,
        preferred_channel,
        channels,
        landlord,
    })
}

/// Resolve the accountable human landlord for `target` strictly from the
/// caller's verified `directory-view/v3` projection. Returns uniform
/// `AppError::AccessDenied` for hidden, nonexistent, revoked, guest-gateway,
/// and legacy `v1`/`v2` queries (zero existence oracle).
pub fn landlord_from_view(
    view: &DirectoryView,
    target: &str,
) -> Result<LandlordQueryOutput, AppError> {
    let _ = label_from_str(target)?;
    if view.schema != SCHEMA_DIRECTORY_VIEW_V3 {
        return Err(AppError::AccessDenied);
    }
    let caller_is_guest = view.caller.class == SeatClass::Guest;
    let landlord = if target == view.caller.seat {
        view.landlord.clone()
    } else if !caller_is_guest && view.supervisor.as_deref() == Some(target) {
        view.supervisor_landlord.clone()
    } else if !caller_is_guest {
        view.peers
            .iter()
            .find(|p| p.seat == target)
            .and_then(|p| p.landlord.clone())
    } else {
        None
    };
    let Some(landlord) = landlord else {
        return Err(AppError::AccessDenied);
    };
    Ok(LandlordQueryOutput {
        caller: view.caller.seat.clone(),
        target: target.to_string(),
        landlord,
    })
}

/// Non-authorizing owner diagnostic CLI helper (`authoritative: false`).
pub fn simulate_route(
    topology_path: &Path,
    policy_path: &Path,
    caller: &str,
    target: &str,
) -> Result<SimulateRouteOutput, AppError> {
    let _ = label_from_str(caller)?;
    let _ = label_from_str(target)?;
    let (topology, policy) = load_topology_and_policy(topology_path, policy_path)?;
    let compiled = build_compiled_policy(&topology, &policy)?;

    let Some(&caller_idx) = compiled.seat_index.get(caller) else {
        return Err(AppError::CallerUnknown);
    };
    let caller_seat = &compiled.seats[usize::from(caller_idx)];
    let target_idx = if caller_seat.class == SeatClass::Guest {
        if caller_seat.gateway_alias.as_deref() == Some(target) {
            caller_seat
                .gateway_target
                .as_deref()
                .and_then(|gw| compiled.seat_index.get(gw).copied())
                .unwrap_or(NO_SEAT)
        } else {
            NO_SEAT
        }
    } else {
        compiled.seat_index.get(target).copied().unwrap_or(NO_SEAT)
    };

    match pulse_core::routing::check_route(&compiled.graph, caller_idx, target_idx) {
        Ok(dec) => {
            let wire_mode = WireRouteMode::from(dec.mode);
            let preferred_channel = caller_seat
                .view
                .as_ref()
                .and_then(|v| select_preferred_channel(v, wire_mode, target));
            let channels = caller_seat
                .view
                .as_ref()
                .map(|v| select_route_channels(v, wire_mode, target))
                .unwrap_or_default();
            let landlord = caller_seat
                .view
                .as_ref()
                .and_then(|v| select_route_landlord(v, wire_mode, target));
            Ok(SimulateRouteOutput {
                authoritative: false,
                caller: caller.to_string(),
                target: target.to_string(),
                permitted: true,
                mode: Some(wire_mode),
                preferred_channel,
                channels,
                landlord,
                refusal_code: None,
            })
        }
        Err(err) => Ok(SimulateRouteOutput {
            authoritative: false,
            caller: caller.to_string(),
            target: target.to_string(),
            permitted: false,
            mode: None,
            preferred_channel: None,
            channels: Vec::new(),
            landlord: None,
            refusal_code: Some(AppError::from(err).code().to_string()),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::{
        GatewayBinding, GrantEntry, LandlordChannelInput, LandlordChannelKind, TopologySeat,
    };

    fn test_landlords(cooperative_shared: bool) -> BTreeMap<String, LandlordCardInput> {
        let mut map = BTreeMap::new();
        map.insert(
            "owner-alice".to_string(),
            LandlordCardInput {
                display_name: "Alice Operator".to_string(),
                role: Some("Fleet Lead".to_string()),
                cooperative_shared,
                channels: vec![
                    LandlordChannelInput {
                        kind: LandlordChannelKind::Matrix,
                        target: "@alice-human:example.invalid".to_string(),
                        preferred: true,
                    },
                    LandlordChannelInput {
                        kind: LandlordChannelKind::Email,
                        target: "alice@example.invalid".to_string(),
                        preferred: false,
                    },
                ],
            },
        );
        map.insert(
            "client-bob".to_string(),
            LandlordCardInput {
                display_name: "Bob External".to_string(),
                role: Some("Guest Sponsor".to_string()),
                cooperative_shared: false,
                channels: vec![LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: "bob-public@guest.example".to_string(),
                    preferred: true,
                }],
            },
        );
        map
    }

    fn test_seat_landlords(with_guest: bool) -> BTreeMap<String, String> {
        let mut map = BTreeMap::new();
        map.insert("seat-root".to_string(), "owner-alice".to_string());
        if with_guest {
            map.insert("seat-guest".to_string(), "client-bob".to_string());
        }
        map
    }

    #[test]
    fn multi_uid_delivery_auth_unit_check() -> Result<(), Box<dyn std::error::Error>> {
        let base = std::fs::canonicalize(std::env::temp_dir())?;
        let dir = base.join(format!("pulse-unit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700))?;

        let topo = TopologyExport {
            schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
            generation: 1,
            seats: vec![
                TopologySeat {
                    id: "seat-root".to_string(),
                    supervisor: None,
                    class: SeatClass::Operator,
                },
                TopologySeat {
                    id: "seat-alpha".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Lead,
                },
                TopologySeat {
                    id: "seat-gw".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Gateway,
                },
                TopologySeat {
                    id: "seat-guest".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Guest,
                },
            ],
        };
        let mut contours = BTreeMap::new();
        contours.insert(
            "contour-core".to_string(),
            vec![
                "seat-root".to_string(),
                "seat-alpha".to_string(),
                "seat-gw".to_string(),
            ],
        );
        contours.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);
        let policy = PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: 1,
            revoked: vec![],
            contours,
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
            landlords: test_landlords(false),
            seat_landlords: test_seat_landlords(true),
            grants: vec![
                GrantEntry {
                    from: "seat-alpha".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-gw".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-guest".to_string(),
                    to: "seat-gw".to_string(),
                    observe: true,
                    message: true,
                },
            ],
            gateways: vec![GatewayBinding {
                guest: "seat-guest".to_string(),
                gateway: "seat-gw".to_string(),
                alias: "gw-public".to_string(),
                channels: vec![],
            }],
            principals: vec![
                PrincipalBinding {
                    uid: 5001,
                    seat: "seat-root".to_string(),
                    execution_class: ExecutionClass::Owner,
                },
                PrincipalBinding {
                    uid: 5002,
                    seat: "seat-alpha".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 5003,
                    seat: "seat-gw".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 5004,
                    seat: "seat-guest".to_string(),
                    execution_class: ExecutionClass::Guest,
                },
            ],
            reinstatements: vec![],
        };

        let topo_path = dir.join("topology.json");
        let pol_path = dir.join("policy.toml");
        let store_path = dir.join("store");
        std::fs::write(&topo_path, serde_json::to_vec_pretty(&topo)?)?;
        std::fs::write(&pol_path, toml::to_string_pretty(&policy)?)?;
        std::fs::set_permissions(&pol_path, std::fs::Permissions::from_mode(0o600))?;

        let summary = compile_store(&topo_path, &pol_path, &store_path)?;
        assert_eq!(summary.active_generation, 1);

        let guest_ok = authorize_delivery_for_peer(
            &store_path,
            VerifiedPeerUid::from_test_uid(5004),
            "gw-public",
            "req-1",
        );
        assert!(guest_ok.permitted);
        assert_eq!(
            guest_ok.mode,
            Some(crate::schema::WireRouteMode::GatewayOnly)
        );

        let guest_internal_probe = authorize_delivery_for_peer(
            &store_path,
            VerifiedPeerUid::from_test_uid(5004),
            "seat-gw",
            "req-2",
        );
        assert!(!guest_internal_probe.permitted);
        assert_eq!(
            guest_internal_probe.refusal_code,
            Some(DeliveryRefusalCode::AccessDenied)
        );

        let unknown = authorize_delivery_for_peer(
            &store_path,
            VerifiedPeerUid::from_test_uid(9999),
            "seat-root",
            "req-3",
        );
        assert!(!unknown.permitted);
        assert_eq!(
            unknown.refusal_code,
            Some(DeliveryRefusalCode::CallerUnknown)
        );

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn multi_uid_all_execution_classes_visibility_and_delivery()
    -> Result<(), Box<dyn std::error::Error>> {
        let base = std::fs::canonicalize(std::env::temp_dir())?;
        let dir = base.join(format!("pulse-unit-classes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700))?;

        let topo = TopologyExport {
            schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
            generation: 1,
            seats: vec![
                TopologySeat {
                    id: "seat-root".to_string(),
                    supervisor: None,
                    class: SeatClass::Operator,
                },
                TopologySeat {
                    id: "seat-coop".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Lead,
                },
                TopologySeat {
                    id: "seat-iso".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Lead,
                },
                TopologySeat {
                    id: "seat-restricted".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Worker,
                },
                TopologySeat {
                    id: "seat-hidden".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Worker,
                },
                TopologySeat {
                    id: "seat-gw".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Gateway,
                },
                TopologySeat {
                    id: "seat-guest".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Guest,
                },
            ],
        };
        let mut contours = BTreeMap::new();
        contours.insert(
            "contour-core".to_string(),
            vec![
                "seat-root".to_string(),
                "seat-coop".to_string(),
                "seat-iso".to_string(),
            ],
        );
        contours.insert(
            "contour-restricted".to_string(),
            vec!["seat-restricted".to_string(), "seat-hidden".to_string()],
        );
        contours.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);

        let policy = PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: 1,
            revoked: vec![],
            contours,
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
            landlords: test_landlords(true),
            seat_landlords: test_seat_landlords(true),
            grants: vec![
                GrantEntry {
                    from: "seat-coop".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-coop".to_string(),
                    to: "seat-restricted".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-iso".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-iso".to_string(),
                    to: "seat-restricted".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-restricted".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-hidden".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-gw".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-guest".to_string(),
                    to: "seat-gw".to_string(),
                    observe: true,
                    message: true,
                },
            ],
            gateways: vec![GatewayBinding {
                guest: "seat-guest".to_string(),
                gateway: "seat-gw".to_string(),
                alias: "gw-public".to_string(),
                channels: vec![],
            }],
            principals: vec![
                PrincipalBinding {
                    uid: 7001,
                    seat: "seat-root".to_string(),
                    execution_class: ExecutionClass::Owner,
                },
                PrincipalBinding {
                    uid: 7002,
                    seat: "seat-coop".to_string(),
                    execution_class: ExecutionClass::SameUidLead,
                },
                PrincipalBinding {
                    uid: 7003,
                    seat: "seat-iso".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 7004,
                    seat: "seat-restricted".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 7005,
                    seat: "seat-hidden".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 7006,
                    seat: "seat-gw".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: 7007,
                    seat: "seat-guest".to_string(),
                    execution_class: ExecutionClass::Guest,
                },
            ],
            reinstatements: vec![],
        };

        let topo_path = dir.join("topology.json");
        let pol_path = dir.join("policy.toml");
        let store_path = dir.join("store");
        std::fs::write(&topo_path, serde_json::to_vec_pretty(&topo)?)?;
        std::fs::write(&pol_path, toml::to_string_pretty(&policy)?)?;
        std::fs::set_permissions(&pol_path, std::fs::Permissions::from_mode(0o600))?;
        compile_store(&topo_path, &pol_path, &store_path)?;

        // SameUidLead (uid 7002): restricted seat withheld from BOTH directory view AND delivery;
        // ungranted hidden seat returns AccessDenied (zero existence oracle).
        let coop_uid = VerifiedPeerUid::from_test_uid(7002);
        let coop_view = load_seat_from_store(&store_path, coop_uid)?;
        assert_eq!(coop_view.caller.trust_boundary, "same_uid_cooperative");
        assert!(!coop_view.caller.adversarial_isolation);
        assert!(!coop_view.peers.iter().any(|p| p.seat == "seat-restricted"));
        assert!(!coop_view.guide_block.contains("seat-restricted"));
        assert_eq!(
            authorize_delivery_for_peer(&store_path, coop_uid, "seat-restricted", "r1")
                .refusal_code,
            Some(DeliveryRefusalCode::IsolationRequired)
        );
        assert_eq!(
            authorize_delivery_for_peer(&store_path, coop_uid, "seat-hidden", "r2").refusal_code,
            Some(DeliveryRefusalCode::AccessDenied)
        );
        assert!(authorize_delivery_for_peer(&store_path, coop_uid, "seat-root", "r3").permitted);

        // IsolatedWorker (uid 7003): distinct UID CAN discover & deliver to granted cross-contour seat,
        // while ungranted seat-hidden remains denied.
        let iso_uid = VerifiedPeerUid::from_test_uid(7003);
        let iso_view = load_seat_from_store(&store_path, iso_uid)?;
        assert_eq!(iso_view.caller.trust_boundary, "os_uid_isolated");
        assert!(iso_view.caller.adversarial_isolation);
        assert!(iso_view.peers.iter().any(|p| p.seat == "seat-restricted"));
        assert!(iso_view.guide_block.contains("seat-restricted"));
        assert!(!iso_view.peers.iter().any(|p| p.seat == "seat-hidden"));
        let iso_ok = authorize_delivery_for_peer(&store_path, iso_uid, "seat-restricted", "r4");
        assert!(iso_ok.permitted);
        assert_eq!(iso_ok.mode, Some(crate::schema::WireRouteMode::AskPeer));
        assert_eq!(
            authorize_delivery_for_peer(&store_path, iso_uid, "seat-hidden", "r5").refusal_code,
            Some(DeliveryRefusalCode::AccessDenied)
        );

        // Guest (uid 7007): sees only public gateway alias, zero peers, delivers only to alias.
        let guest_uid = VerifiedPeerUid::from_test_uid(7007);
        let guest_view = load_seat_from_store(&store_path, guest_uid)?;
        assert_eq!(guest_view.caller.trust_boundary, "os_uid_guest");
        assert!(guest_view.caller.adversarial_isolation);
        assert!(guest_view.peers.is_empty());
        assert_eq!(
            guest_view.gateway.as_ref().map(|g| g.alias.as_str()),
            Some("gw-public")
        );
        assert!(authorize_delivery_for_peer(&store_path, guest_uid, "gw-public", "r6").permitted);
        assert_eq!(
            authorize_delivery_for_peer(&store_path, guest_uid, "seat-gw", "r7").refusal_code,
            Some(DeliveryRefusalCode::AccessDenied)
        );

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn revoke_pre_commit_fault_rolls_back_all_pending_markers_independent_of_uid()
    -> Result<(), Box<dyn std::error::Error>> {
        let base = std::fs::canonicalize(std::env::temp_dir())?;
        let dir = base.join(format!("pulse-unit-rev-rb-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700))?;

        let topo = TopologyExport {
            schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
            generation: 1,
            seats: vec![
                TopologySeat {
                    id: "seat-root".to_string(),
                    supervisor: None,
                    class: SeatClass::Operator,
                },
                TopologySeat {
                    id: "seat-alpha".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Lead,
                },
                TopologySeat {
                    id: "seat-beta".to_string(),
                    supervisor: Some("seat-root".to_string()),
                    class: SeatClass::Worker,
                },
            ],
        };
        let policy = PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: 1,
            revoked: vec![],
            contours: BTreeMap::new(),
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
            landlords: test_landlords(false),
            seat_landlords: test_seat_landlords(false),
            grants: vec![
                GrantEntry {
                    from: "seat-alpha".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-alpha".to_string(),
                    to: "seat-beta".to_string(),
                    observe: true,
                    message: true,
                },
                GrantEntry {
                    from: "seat-beta".to_string(),
                    to: "seat-root".to_string(),
                    observe: true,
                    message: true,
                },
            ],
            gateways: vec![],
            principals: vec![],
            reinstatements: vec![],
        };
        let topo_path = dir.join("topo.json");
        let pol_path = dir.join("policy.toml");
        let store_path = dir.join("store");
        std::fs::write(&topo_path, serde_json::to_vec_pretty(&topo)?)?;
        std::fs::set_permissions(&topo_path, std::fs::Permissions::from_mode(0o600))?;
        std::fs::write(&pol_path, toml::to_string_pretty(&policy)?)?;
        std::fs::set_permissions(&pol_path, std::fs::Permissions::from_mode(0o600))?;
        compile_store(&topo_path, &pol_path, &store_path)?;

        // Inject pre-rename fault AFTER `.view.pending` markers and `.revocations.json.tmp.*`
        // have been durably written; works identically for root and non-root callers.
        let mut saw_markers = false;
        let err = revoke_seat_with_hook(&store_path, "seat-beta", || {
            saw_markers = store_path.join("principals/seat-beta/.view.pending").is_file()
                && store_path.join("principals/seat-alpha/.view.pending").is_file();
            Err(AppError::AtomicPublishFailed)
        })
        .err();
        assert!(saw_markers);
        assert_eq!(err, Some(AppError::AtomicPublishFailed));
        assert!(!store_path.join("principals/seat-beta/.view.pending").exists());
        assert!(!store_path.join("principals/seat-alpha/.view.pending").exists());
        assert!(load_and_verify_view(&store_path.join("principals/seat-beta/view.json")).is_ok());
        assert!(load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).is_ok());
        let ledger: RevocationLedger =
            serde_json::from_slice(&std::fs::read(store_path.join("revocations.json"))?)?;
        assert_eq!(ledger.revocation_epoch, 0);
        assert!(ledger.revoked_seats.is_empty());

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
}

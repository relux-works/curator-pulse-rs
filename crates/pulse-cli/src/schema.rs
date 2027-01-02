use std::collections::{BTreeMap, BTreeSet};

use pulse_core::{
    ContactBuf, LabelBuf, MAX_CONTACT_BYTES as CORE_MAX_CONTACT_BYTES, MAX_LABEL_BYTES,
    MAX_LANDLORDS as CORE_MAX_LANDLORDS, RouteMode,
};
use serde::de::{
    DeserializeOwned, DeserializeSeed, IntoDeserializer, MapAccess, SeqAccess, Visitor,
};
use serde::{Deserialize, Deserializer, Serialize};

use crate::error::AppError;

pub const SCHEMA_TOPOLOGY_EXPORT: &str = "topology-export/v1";
pub const SCHEMA_PULSE_POLICY: &str = "pulse-policy/v1";
pub const SCHEMA_DIRECTORY_VIEW_V1: &str = "directory-view/v1";
pub const SCHEMA_DIRECTORY_VIEW_V2: &str = "directory-view/v2";
pub const SCHEMA_DIRECTORY_VIEW_V3: &str = "directory-view/v3";
pub const SCHEMA_DIRECTORY_VIEW: &str = SCHEMA_DIRECTORY_VIEW_V3;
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
pub const MAX_EMERGENCY_REVOKE_HEADROOM_BYTES: usize = 8_192;
pub const MAX_COMPILE_REVOCATIONS_BYTES: usize =
    MAX_POLICY_FILE_BYTES - MAX_EMERGENCY_REVOKE_HEADROOM_BYTES;
pub const MAX_ATTACH_STDIN_BYTES: usize = 65_536;
pub const MAX_ATTACH_STDOUT_BYTES: usize = 65_536;
pub const MAX_DELIVERY_ACK_BYTES: usize = 4_096;
pub const MAX_READINESS_FRAME_BYTES: usize = 4_096;
pub const MAX_READINESS_TARGETS: usize = 16;
pub const MAX_DOMAINS_PER_SEAT: usize = 8;
pub const MAX_TOOLS_PER_SEAT: usize = 8;
pub const MAX_CHANNELS_PER_SEAT: usize = 4;
pub const MAX_CHANNEL_TARGET_BYTES: usize = 128;
pub const MAX_LANDLORDS: usize = CORE_MAX_LANDLORDS;
pub const MAX_LANDLORD_NAME_BYTES: usize = 64;
pub const MAX_LANDLORD_ROLE_BYTES: usize = 64;
pub const MAX_LANDLORD_CHANNELS: usize = 4;
pub const MAX_LANDLORD_HANDLE_BYTES: usize = 64;
pub const MAX_CONTACT_BYTES: usize = CORE_MAX_CONTACT_BYTES;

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

/// Convert a UTF-8 contact string into a validated `pulse_core::ContactBuf`.
/// Enforces `s.len() <= 128` BEFORE copying bytes into `ContactBuf` and
/// delegates ASCII/delimiter safety strictly to `pulse_core::render::validate_contact_ascii`.
pub fn contact_from_str(s: &str) -> Result<ContactBuf, AppError> {
    let raw = s.as_bytes();
    if raw.len() > MAX_CONTACT_BYTES {
        return Err(AppError::LandlordInvalid);
    }
    let mut bytes = [0u8; MAX_CONTACT_BYTES];
    bytes[..raw.len()].copy_from_slice(raw);
    let len = u8::try_from(raw.len()).map_err(|_| AppError::LandlordInvalid)?;
    let buf = ContactBuf { bytes, len };
    pulse_core::render::validate_contact_ascii(&buf).map_err(AppError::from)?;
    Ok(buf)
}

/// Deserialize a required JSON field whose value MAY be explicit `null` (`None`),
/// while failing deserialization if the key is omitted completely.
pub(crate) fn deserialize_required_nullable<'de, D, T>(
    deserializer: D,
) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(deserializer)
}

/// Deserialize a JSON object into a `BTreeMap<String, V>`, refusing duplicate
/// decoded keys (including distinct JSON escape spellings for the same key).
pub(crate) fn deserialize_unique_string_map<'de, D, V>(
    deserializer: D,
) -> Result<BTreeMap<String, V>, D::Error>
where
    D: Deserializer<'de>,
    V: Deserialize<'de>,
{
    struct UniqueStringMapVisitor<V>(std::marker::PhantomData<V>);

    impl<'de, V: Deserialize<'de>> Visitor<'de> for UniqueStringMapVisitor<V> {
        type Value = BTreeMap<String, V>;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a JSON object with unique string keys")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut out = BTreeMap::new();
            while let Some((k, v)) = map.next_entry::<String, V>()? {
                if out.insert(k, v).is_some() {
                    return Err(serde::de::Error::custom("duplicate map key"));
                }
            }
            Ok(out)
        }
    }

    deserializer.deserialize_map(UniqueStringMapVisitor(std::marker::PhantomData))
}

/// Deserializer wrapper enforcing map-only JSON objects for every Rust struct
/// (root and nested) while preserving `serde_json`'s duplicate-key and unknown-field
/// rejections and normal sequence/map handling for `Vec` and `BTreeMap`.
struct StrictObjectDeserializer<D>(D);

struct StrictSeed<S>(S);

impl<'de, S: DeserializeSeed<'de>> DeserializeSeed<'de> for StrictSeed<S> {
    type Value = S::Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        self.0.deserialize(StrictObjectDeserializer(deserializer))
    }
}

struct StrictSeqAccess<A>(A);

impl<'de, A: SeqAccess<'de>> SeqAccess<'de> for StrictSeqAccess<A> {
    type Error = A::Error;

    fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
    where
        T: DeserializeSeed<'de>,
    {
        self.0.next_element_seed(StrictSeed(seed))
    }

    fn size_hint(&self) -> Option<usize> {
        self.0.size_hint()
    }
}

struct StrictMapAccess<A>(A);

impl<'de, A: MapAccess<'de>> MapAccess<'de> for StrictMapAccess<A> {
    type Error = A::Error;

    fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
    where
        K: DeserializeSeed<'de>,
    {
        self.0.next_key_seed(StrictSeed(seed))
    }

    fn next_value_seed<V>(&mut self, seed: V) -> Result<V::Value, Self::Error>
    where
        V: DeserializeSeed<'de>,
    {
        self.0.next_value_seed(StrictSeed(seed))
    }

    fn next_entry_seed<K, V>(
        &mut self,
        kseed: K,
        vseed: V,
    ) -> Result<Option<(K::Value, V::Value)>, Self::Error>
    where
        K: DeserializeSeed<'de>,
        V: DeserializeSeed<'de>,
    {
        self.0
            .next_entry_seed(StrictSeed(kseed), StrictSeed(vseed))
    }

    fn size_hint(&self) -> Option<usize> {
        self.0.size_hint()
    }
}

struct StrictVisitor<V>(V);

impl<'de, V: Visitor<'de>> Visitor<'de> for StrictVisitor<V> {
    type Value = V::Value;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.expecting(formatter)
    }

    fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
        self.0.visit_bool(v)
    }

    fn visit_i8<E: serde::de::Error>(self, v: i8) -> Result<Self::Value, E> {
        self.0.visit_i8(v)
    }

    fn visit_i16<E: serde::de::Error>(self, v: i16) -> Result<Self::Value, E> {
        self.0.visit_i16(v)
    }

    fn visit_i32<E: serde::de::Error>(self, v: i32) -> Result<Self::Value, E> {
        self.0.visit_i32(v)
    }

    fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
        self.0.visit_i64(v)
    }

    fn visit_i128<E: serde::de::Error>(self, v: i128) -> Result<Self::Value, E> {
        self.0.visit_i128(v)
    }

    fn visit_u8<E: serde::de::Error>(self, v: u8) -> Result<Self::Value, E> {
        self.0.visit_u8(v)
    }

    fn visit_u16<E: serde::de::Error>(self, v: u16) -> Result<Self::Value, E> {
        self.0.visit_u16(v)
    }

    fn visit_u32<E: serde::de::Error>(self, v: u32) -> Result<Self::Value, E> {
        self.0.visit_u32(v)
    }

    fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
        self.0.visit_u64(v)
    }

    fn visit_u128<E: serde::de::Error>(self, v: u128) -> Result<Self::Value, E> {
        self.0.visit_u128(v)
    }

    fn visit_f32<E: serde::de::Error>(self, v: f32) -> Result<Self::Value, E> {
        self.0.visit_f32(v)
    }

    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        self.0.visit_f64(v)
    }

    fn visit_char<E: serde::de::Error>(self, v: char) -> Result<Self::Value, E> {
        self.0.visit_char(v)
    }

    fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
        self.0.visit_str(v)
    }

    fn visit_borrowed_str<E: serde::de::Error>(self, v: &'de str) -> Result<Self::Value, E> {
        self.0.visit_borrowed_str(v)
    }

    fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
        self.0.visit_string(v)
    }

    fn visit_bytes<E: serde::de::Error>(self, v: &[u8]) -> Result<Self::Value, E> {
        self.0.visit_bytes(v)
    }

    fn visit_borrowed_bytes<E: serde::de::Error>(self, v: &'de [u8]) -> Result<Self::Value, E> {
        self.0.visit_borrowed_bytes(v)
    }

    fn visit_byte_buf<E: serde::de::Error>(self, v: Vec<u8>) -> Result<Self::Value, E> {
        self.0.visit_byte_buf(v)
    }

    fn visit_none<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        self.0.visit_none()
    }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.0.visit_some(StrictObjectDeserializer(deserializer))
    }

    fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        self.0.visit_unit()
    }

    fn visit_newtype_struct<D: Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> Result<Self::Value, D::Error> {
        self.0
            .visit_newtype_struct(StrictObjectDeserializer(deserializer))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
        self.0.visit_seq(StrictSeqAccess(seq))
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
        self.0.visit_map(StrictMapAccess(map))
    }
}

impl<'de, D: Deserializer<'de>> Deserializer<'de> for StrictObjectDeserializer<D> {
    type Error = D::Error;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_any(StrictVisitor(visitor))
    }

    fn deserialize_bool<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_bool(StrictVisitor(visitor))
    }

    fn deserialize_i8<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_i8(StrictVisitor(visitor))
    }

    fn deserialize_i16<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_i16(StrictVisitor(visitor))
    }

    fn deserialize_i32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_i32(StrictVisitor(visitor))
    }

    fn deserialize_i64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_i64(StrictVisitor(visitor))
    }

    fn deserialize_i128<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_i128(StrictVisitor(visitor))
    }

    fn deserialize_u8<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_u8(StrictVisitor(visitor))
    }

    fn deserialize_u16<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_u16(StrictVisitor(visitor))
    }

    fn deserialize_u32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_u32(StrictVisitor(visitor))
    }

    fn deserialize_u64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_u64(StrictVisitor(visitor))
    }

    fn deserialize_u128<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_u128(StrictVisitor(visitor))
    }

    fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_f32(StrictVisitor(visitor))
    }

    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_f64(StrictVisitor(visitor))
    }

    fn deserialize_char<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_char(StrictVisitor(visitor))
    }

    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_str(StrictVisitor(visitor))
    }

    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_string(StrictVisitor(visitor))
    }

    fn deserialize_bytes<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_bytes(StrictVisitor(visitor))
    }

    fn deserialize_byte_buf<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_byte_buf(StrictVisitor(visitor))
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_option(StrictVisitor(visitor))
    }

    fn deserialize_unit<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_unit(StrictVisitor(visitor))
    }

    fn deserialize_unit_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0.deserialize_unit_struct(name, StrictVisitor(visitor))
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0
            .deserialize_newtype_struct(name, StrictVisitor(visitor))
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_seq(StrictVisitor(visitor))
    }

    fn deserialize_tuple<V: Visitor<'de>>(
        self,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0.deserialize_tuple(len, StrictVisitor(visitor))
    }

    fn deserialize_tuple_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0
            .deserialize_tuple_struct(name, len, StrictVisitor(visitor))
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_map(StrictVisitor(visitor))
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0.deserialize_map(StrictVisitor(visitor))
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        _name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        let s = String::deserialize(self.0)?;
        visitor.visit_enum(s.into_deserializer())
    }

    fn deserialize_identifier<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.0.deserialize_identifier(StrictVisitor(visitor))
    }

    fn deserialize_ignored_any<V: Visitor<'de>>(
        self,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.0.deserialize_ignored_any(StrictVisitor(visitor))
    }

    fn is_human_readable(&self) -> bool {
        self.0.is_human_readable()
    }
}

/// Strictly deserialize a JSON wire payload requiring JSON object (`{...}`)
/// representations for every root and nested struct (refusing positional JSON
/// arrays while preserving duplicate-key, unknown-field, and trailing-byte checks).
pub fn from_json_slice_strict<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, serde_json::Error> {
    let mut de = serde_json::Deserializer::from_slice(bytes);
    let val = T::deserialize(StrictObjectDeserializer(&mut de))?;
    de.end()?;
    Ok(val)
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ChannelKind {
    CuratorHost,
    Matrix,
}

impl ChannelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CuratorHost => "curator_host",
            Self::Matrix => "matrix",
        }
    }
}

/// Input channel endpoint in `pulse-policy/v1` TOML (`preferred` defaults to `false`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChannelEndpointInput {
    pub kind: ChannelKind,
    pub target: String,
    #[serde(default)]
    pub preferred: bool,
}

/// Canonical wire channel endpoint in `directory-view/v3` (`preferred` required).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChannelEndpoint {
    pub kind: ChannelKind,
    pub target: String,
    pub preferred: bool,
}

/// Strictly closed legacy `directory-view/v2` channel endpoint wire struct (zero `preferred` key).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChannelEndpointV2 {
    pub kind: ChannelKind,
    pub target: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LandlordChannelKind {
    Matrix,
    Email,
    Phone,
    Handle,
    Note,
}

impl LandlordChannelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Matrix => "matrix",
            Self::Email => "email",
            Self::Phone => "phone",
            Self::Handle => "handle",
            Self::Note => "note",
        }
    }
}

/// Input human landlord contact endpoint in `pulse-policy/v1` TOML (`preferred` defaults to `false`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandlordChannelInput {
    pub kind: LandlordChannelKind,
    pub target: String,
    #[serde(default)]
    pub preferred: bool,
}

/// Canonical wire human landlord contact endpoint in `directory-view/v3` (`preferred` required).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandlordChannel {
    pub kind: LandlordChannelKind,
    pub target: String,
    pub preferred: bool,
}

/// Input human landlord card in `[landlords.<id>]` of `pulse-policy/v1` TOML.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandlordCardInput {
    pub display_name: String,
    #[serde(default)]
    pub role: Option<String>,
    #[serde(default)]
    pub cooperative_shared: bool,
    pub channels: Vec<LandlordChannelInput>,
}

/// Projected accountable human landlord view in `directory-view/v3`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandlordView {
    pub id: String,
    pub display_name: String,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub role: Option<String>,
    pub preferred_channel: LandlordChannel,
    pub channels: Vec<LandlordChannel>,
    pub inherited: bool,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub source_seat: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReinstatementEntry {
    pub seat: String,
    pub expected_revocation_epoch: u64,
}

/// Strictly validate a Matrix channel target (`@localpart:fqdn[:port]` MXID or
/// `!localpart:fqdn[:port]` Room ID), bounded at `<= 128` ASCII bytes, rejecting
/// control bytes, whitespace, URL delimiters, `..`, IPv4 literals, and malformed ports.
pub fn validate_matrix_target(target: &str) -> Result<(), AppError> {
    if target.is_empty() || target.len() > MAX_CHANNEL_TARGET_BYTES || target.contains("..") {
        return Err(AppError::PolicyInvalid);
    }
    for &b in target.as_bytes() {
        if !(0x21..=0x7e).contains(&b)
            || matches!(
                b,
                b'/' | b'\\' | b'?' | b'#' | b'&' | b'%' | b'\'' | b'"' | b'`'
            )
        {
            return Err(AppError::PolicyInvalid);
        }
    }

    let (is_mxid, rest) = if let Some(r) = target.strip_prefix('@') {
        (true, r)
    } else if let Some(r) = target.strip_prefix('!') {
        (false, r)
    } else {
        return Err(AppError::PolicyInvalid);
    };

    let Some((localpart, server_name)) = rest.split_once(':') else {
        return Err(AppError::PolicyInvalid);
    };
    if !(1..=64).contains(&localpart.len()) || server_name.is_empty() {
        return Err(AppError::PolicyInvalid);
    }

    let lp_bytes = localpart.as_bytes();
    let Some(&lp_first) = lp_bytes.first() else {
        return Err(AppError::PolicyInvalid);
    };
    if is_mxid {
        if !matches!(lp_first, b'a'..=b'z' | b'0'..=b'9')
            || !lp_bytes
                .iter()
                .all(|&b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b'=' | b'-'))
        {
            return Err(AppError::PolicyInvalid);
        }
    } else if !matches!(lp_first, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9')
        || !lp_bytes.iter().all(|&b| {
            matches!(
                b,
                b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b'-'
            )
        })
    {
        return Err(AppError::PolicyInvalid);
    }

    let (host, port_opt) = match server_name.split_once(':') {
        Some((h, p)) => {
            if p.contains(':') {
                return Err(AppError::PolicyInvalid);
            }
            (h, Some(p))
        }
        None => (server_name, None),
    };

    if let Some(port_str) = port_opt {
        let p_bytes = port_str.as_bytes();
        if !(1..=5).contains(&p_bytes.len())
            || p_bytes.first() == Some(&b'0')
            || !p_bytes.iter().all(u8::is_ascii_digit)
        {
            return Err(AppError::PolicyInvalid);
        }
        let port: u16 = port_str.parse().map_err(|_| AppError::PolicyInvalid)?;
        if port == 0 {
            return Err(AppError::PolicyInvalid);
        }
    }

    if host.is_empty() {
        return Err(AppError::PolicyInvalid);
    }
    let mut label_count = 0usize;
    let mut last_first_byte = 0u8;
    for label in host.split('.') {
        let lb = label.as_bytes();
        if !(1..=63).contains(&lb.len()) {
            return Err(AppError::PolicyInvalid);
        }
        let Some(&first) = lb.first() else {
            return Err(AppError::PolicyInvalid);
        };
        let Some(&last) = lb.last() else {
            return Err(AppError::PolicyInvalid);
        };
        if !matches!(first, b'a'..=b'z' | b'0'..=b'9')
            || !matches!(last, b'a'..=b'z' | b'0'..=b'9')
            || !lb
                .iter()
                .all(|&b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-'))
        {
            return Err(AppError::PolicyInvalid);
        }
        last_first_byte = first;
        label_count += 1;
    }
    if label_count < 2 || !last_first_byte.is_ascii_lowercase() {
        return Err(AppError::PolicyInvalid);
    }

    Ok(())
}

/// Validate one seat channel endpoint kind & target, requiring exact owning-seat
/// binding for `curator_host`.
pub fn validate_seat_channel_endpoint_parts(
    kind: ChannelKind,
    target: &str,
    owning_seat_id: &str,
) -> Result<(), AppError> {
    match kind {
        ChannelKind::CuratorHost => {
            let _ = label_from_str(target)?;
            if target != owning_seat_id {
                return Err(AppError::PolicyInvalid);
            }
            Ok(())
        }
        ChannelKind::Matrix => validate_matrix_target(target),
    }
}

/// Validate one seat channel endpoint, requiring exact owning-seat binding for `curator_host`.
pub fn validate_seat_channel_endpoint(
    ep: &ChannelEndpoint,
    owning_seat_id: &str,
) -> Result<(), AppError> {
    validate_seat_channel_endpoint_parts(ep.kind, &ep.target, owning_seat_id)
}

/// Validate one public gateway channel endpoint kind & target (strictly `matrix` only).
pub fn validate_gateway_channel_endpoint_parts(
    kind: ChannelKind,
    target: &str,
) -> Result<(), AppError> {
    match kind {
        ChannelKind::CuratorHost => Err(AppError::PolicyInvalid),
        ChannelKind::Matrix => validate_matrix_target(target),
    }
}

/// Validate one public gateway channel endpoint (strictly `matrix` only).
pub fn validate_gateway_channel_endpoint(ep: &ChannelEndpoint) -> Result<(), AppError> {
    validate_gateway_channel_endpoint_parts(ep.kind, &ep.target)
}

/// Validate channel list cardinality (`min_len..=max_len`) and uniqueness of `(kind, target)`
/// while preserving exact caller-declared priority order.
pub fn validate_channel_list_order_unique(
    channels: &[ChannelEndpoint],
    min_len: usize,
    max_len: usize,
) -> Result<(), AppError> {
    if !(min_len..=max_len).contains(&channels.len()) {
        return Err(AppError::PolicyInvalid);
    }
    let mut seen = BTreeSet::new();
    for ep in channels {
        if !seen.insert((ep.kind, ep.target.as_str())) {
            return Err(AppError::PolicyInvalid);
        }
    }
    Ok(())
}

/// Validate and normalize input seat channels (`1..=4`, unique `(kind, target)`,
/// valid endpoints, `<= 1` `preferred == true` normalizing `0` to `[0].preferred = true`).
pub fn normalize_seat_channels(
    inputs: &[ChannelEndpointInput],
    seat_id: &str,
) -> Result<(Vec<ChannelEndpoint>, ChannelEndpoint), AppError> {
    if !(1..=MAX_CHANNELS_PER_SEAT).contains(&inputs.len()) {
        return Err(AppError::PolicyInvalid);
    }
    let mut seen = BTreeSet::new();
    let mut preferred_count = 0usize;
    for ep in inputs {
        if !seen.insert((ep.kind, ep.target.as_str())) {
            return Err(AppError::PolicyInvalid);
        }
        validate_seat_channel_endpoint_parts(ep.kind, &ep.target, seat_id)?;
        if ep.preferred {
            preferred_count += 1;
        }
    }
    if preferred_count > 1 {
        return Err(AppError::PolicyInvalid);
    }
    let mut normalized = Vec::with_capacity(inputs.len());
    for (idx, ep) in inputs.iter().enumerate() {
        let preferred = if preferred_count == 0 {
            idx == 0
        } else {
            ep.preferred
        };
        normalized.push(ChannelEndpoint {
            kind: ep.kind,
            target: ep.target.clone(),
            preferred,
        });
    }
    let preferred_ep = normalized
        .iter()
        .find(|ep| ep.preferred)
        .cloned()
        .ok_or(AppError::PolicyInvalid)?;
    Ok((normalized, preferred_ep))
}

/// Validate and normalize input public gateway channels (`0..=4`, strictly `matrix`,
/// unique `(kind, target)`, `<= 1` `preferred == true` normalizing `0` to `[0].preferred = true`).
pub fn normalize_gateway_channels(
    inputs: &[ChannelEndpointInput],
) -> Result<(Vec<ChannelEndpoint>, Option<ChannelEndpoint>), AppError> {
    if inputs.len() > MAX_CHANNELS_PER_SEAT {
        return Err(AppError::PolicyInvalid);
    }
    if inputs.is_empty() {
        return Ok((Vec::new(), None));
    }
    let mut seen = BTreeSet::new();
    let mut preferred_count = 0usize;
    for ep in inputs {
        if !seen.insert((ep.kind, ep.target.as_str())) {
            return Err(AppError::PolicyInvalid);
        }
        validate_gateway_channel_endpoint_parts(ep.kind, &ep.target)?;
        if ep.preferred {
            preferred_count += 1;
        }
    }
    if preferred_count > 1 {
        return Err(AppError::PolicyInvalid);
    }
    let mut normalized = Vec::with_capacity(inputs.len());
    for (idx, ep) in inputs.iter().enumerate() {
        let preferred = if preferred_count == 0 {
            idx == 0
        } else {
            ep.preferred
        };
        normalized.push(ChannelEndpoint {
            kind: ep.kind,
            target: ep.target.clone(),
            preferred,
        });
    }
    let preferred_ep = normalized
        .iter()
        .find(|ep| ep.preferred)
        .cloned()
        .ok_or(AppError::PolicyInvalid)?;
    Ok((normalized, Some(preferred_ep)))
}

/// Validate trimmed printable ASCII text (`1..=max_len`, `0x20..=0x7E`, no leading/trailing space).
pub fn validate_landlord_display_text(s: &str, max_len: usize) -> Result<(), AppError> {
    if s.is_empty() || s.len() > max_len || s.starts_with(' ') || s.ends_with(' ') {
        return Err(AppError::LandlordInvalid);
    }
    if !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
        return Err(AppError::LandlordInvalid);
    }
    Ok(())
}

/// Validate a human landlord contact target: first enforces Lean-verified
/// `pulse_core::render::validate_contact_ascii` via `contact_from_str`, then
/// applies strict per-kind grammar (`matrix | email | phone | handle | note`).
pub fn validate_landlord_contact(kind: LandlordChannelKind, target: &str) -> Result<(), AppError> {
    let _ = contact_from_str(target)?;
    match kind {
        LandlordChannelKind::Matrix => {
            validate_matrix_target(target).map_err(|_| AppError::LandlordInvalid)
        }
        LandlordChannelKind::Email => {
            let Some((local, domain)) = target.split_once('@') else {
                return Err(AppError::LandlordInvalid);
            };
            if domain.contains('@') || domain.is_empty() {
                return Err(AppError::LandlordInvalid);
            }
            let local_bytes = local.as_bytes();
            if !(1..=64).contains(&local_bytes.len())
                || local.starts_with('.')
                || local.ends_with('.')
                || local.contains("..")
                || !local_bytes.iter().all(|&b| {
                    b.is_ascii_alphanumeric()
                        || matches!(
                            b,
                            b'.' | b'!'
                                | b'#'
                                | b'$'
                                | b'%'
                                | b'&'
                                | b'\''
                                | b'*'
                                | b'+'
                                | b'/'
                                | b'='
                                | b'?'
                                | b'^'
                                | b'_'
                                | b'`'
                                | b'{'
                                | b'|'
                                | b'}'
                                | b'~'
                                | b'-'
                        )
                })
            {
                return Err(AppError::LandlordInvalid);
            }
            let mut label_count = 0usize;
            let mut last_label: &[u8] = &[];
            for label in domain.split('.') {
                let lb = label.as_bytes();
                if !(1..=63).contains(&lb.len()) {
                    return Err(AppError::LandlordInvalid);
                }
                let Some(&first) = lb.first() else {
                    return Err(AppError::LandlordInvalid);
                };
                let Some(&last) = lb.last() else {
                    return Err(AppError::LandlordInvalid);
                };
                if !first.is_ascii_alphanumeric()
                    || !last.is_ascii_alphanumeric()
                    || !lb.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'-')
                {
                    return Err(AppError::LandlordInvalid);
                }
                last_label = lb;
                label_count += 1;
            }
            if label_count < 2
                || last_label.len() < 2
                || !last_label.iter().all(u8::is_ascii_alphabetic)
            {
                return Err(AppError::LandlordInvalid);
            }
            Ok(())
        }
        LandlordChannelKind::Phone => {
            let bytes = target.as_bytes();
            if !(8..=16).contains(&bytes.len())
                || bytes[0] != b'+'
                || !(b'1'..=b'9').contains(&bytes[1])
                || !bytes[2..].iter().all(u8::is_ascii_digit)
            {
                return Err(AppError::LandlordInvalid);
            }
            Ok(())
        }
        LandlordChannelKind::Handle => {
            if target.is_empty()
                || target.len() > MAX_LANDLORD_HANDLE_BYTES
                || target.contains("..")
            {
                return Err(AppError::LandlordInvalid);
            }
            let body = target.strip_prefix('@').unwrap_or(target);
            let body_bytes = body.as_bytes();
            let Some(&first) = body_bytes.first() else {
                return Err(AppError::LandlordInvalid);
            };
            if !first.is_ascii_alphanumeric()
                || !body_bytes.iter().all(|&b| {
                    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'-')
                })
            {
                return Err(AppError::LandlordInvalid);
            }
            Ok(())
        }
        LandlordChannelKind::Note => Ok(()),
    }
}

/// Validate and normalize input human landlord contact channels (`1..=4`, unique
/// `(kind, target)`, valid per-kind contact targets, `<= 1` `preferred == true`
/// normalizing `0` to `[0].preferred = true`).
pub fn normalize_landlord_channels(
    inputs: &[LandlordChannelInput],
) -> Result<(Vec<LandlordChannel>, LandlordChannel), AppError> {
    if !(1..=MAX_LANDLORD_CHANNELS).contains(&inputs.len()) {
        return Err(AppError::LandlordInvalid);
    }
    let mut seen = BTreeSet::new();
    let mut preferred_count = 0usize;
    for ep in inputs {
        if !seen.insert((ep.kind, ep.target.as_str())) {
            return Err(AppError::LandlordInvalid);
        }
        validate_landlord_contact(ep.kind, &ep.target)?;
        if ep.preferred {
            preferred_count += 1;
        }
    }
    if preferred_count > 1 {
        return Err(AppError::LandlordInvalid);
    }
    let mut normalized = Vec::with_capacity(inputs.len());
    for (idx, ep) in inputs.iter().enumerate() {
        let preferred = if preferred_count == 0 {
            idx == 0
        } else {
            ep.preferred
        };
        normalized.push(LandlordChannel {
            kind: ep.kind,
            target: ep.target.clone(),
            preferred,
        });
    }
    let preferred_ep = normalized
        .iter()
        .find(|ep| ep.preferred)
        .cloned()
        .ok_or(AppError::LandlordInvalid)?;
    Ok((normalized, preferred_ep))
}

/// Strictly verify a `v3` wire seat channel list and `preferred_channel` summary
/// without repairing malformed wire data.
pub fn validate_wire_seat_channels_v3(
    channels: &[ChannelEndpoint],
    preferred_channel: Option<&ChannelEndpoint>,
    owning_seat_id: &str,
) -> Result<(), AppError> {
    validate_channel_list_order_unique(channels, 1, MAX_CHANNELS_PER_SEAT)
        .map_err(|_| AppError::ViewInvalid)?;
    let mut marked: Option<&ChannelEndpoint> = None;
    for ep in channels {
        validate_seat_channel_endpoint(ep, owning_seat_id).map_err(|_| AppError::ViewInvalid)?;
        if ep.preferred {
            if marked.is_some() {
                return Err(AppError::ViewInvalid);
            }
            marked = Some(ep);
        }
    }
    let Some(marked_ep) = marked else {
        return Err(AppError::ViewInvalid);
    };
    if preferred_channel != Some(marked_ep) {
        return Err(AppError::ViewInvalid);
    }
    Ok(())
}

/// Strictly verify a `v3` wire public gateway channel list and `preferred_channel` summary
/// without repairing malformed wire data.
pub fn validate_wire_gateway_channels_v3(
    channels: &[ChannelEndpoint],
    preferred_channel: Option<&ChannelEndpoint>,
) -> Result<(), AppError> {
    if channels.is_empty() {
        return if preferred_channel.is_none() {
            Ok(())
        } else {
            Err(AppError::ViewInvalid)
        };
    }
    validate_channel_list_order_unique(channels, 1, MAX_CHANNELS_PER_SEAT)
        .map_err(|_| AppError::ViewInvalid)?;
    let mut marked: Option<&ChannelEndpoint> = None;
    for ep in channels {
        validate_gateway_channel_endpoint(ep).map_err(|_| AppError::ViewInvalid)?;
        if ep.preferred {
            if marked.is_some() {
                return Err(AppError::ViewInvalid);
            }
            marked = Some(ep);
        }
    }
    let Some(marked_ep) = marked else {
        return Err(AppError::ViewInvalid);
    };
    if preferred_channel != Some(marked_ep) {
        return Err(AppError::ViewInvalid);
    }
    Ok(())
}

/// Strictly verify a `v3` wire `LandlordView` without repairing malformed wire data.
pub fn validate_wire_landlord_view(lv: &LandlordView) -> Result<(), AppError> {
    let _ = label_from_str(&lv.id).map_err(|_| AppError::ViewInvalid)?;
    validate_landlord_display_text(&lv.display_name, MAX_LANDLORD_NAME_BYTES)
        .map_err(|_| AppError::ViewInvalid)?;
    if let Some(role) = &lv.role {
        validate_landlord_display_text(role, MAX_LANDLORD_ROLE_BYTES)
            .map_err(|_| AppError::ViewInvalid)?;
    }
    if !(1..=MAX_LANDLORD_CHANNELS).contains(&lv.channels.len()) {
        return Err(AppError::ViewInvalid);
    }
    let mut seen = BTreeSet::new();
    let mut marked: Option<&LandlordChannel> = None;
    for ch in &lv.channels {
        if !seen.insert((ch.kind, ch.target.as_str())) {
            return Err(AppError::ViewInvalid);
        }
        validate_landlord_contact(ch.kind, &ch.target).map_err(|_| AppError::ViewInvalid)?;
        if ch.preferred {
            if marked.is_some() {
                return Err(AppError::ViewInvalid);
            }
            marked = Some(ch);
        }
    }
    let Some(marked_ch) = marked else {
        return Err(AppError::ViewInvalid);
    };
    if &lv.preferred_channel != marked_ch {
        return Err(AppError::ViewInvalid);
    }
    if let Some(src) = &lv.source_seat {
        let _ = label_from_str(src).map_err(|_| AppError::ViewInvalid)?;
    }
    Ok(())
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
    #[serde(default)]
    pub channels: Vec<ChannelEndpointInput>,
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
    pub channels: BTreeMap<String, Vec<ChannelEndpointInput>>,
    #[serde(default)]
    pub landlords: BTreeMap<String, LandlordCardInput>,
    #[serde(default)]
    pub seat_landlords: BTreeMap<String, String>,
    #[serde(default)]
    pub grants: Vec<GrantEntry>,
    #[serde(default)]
    pub gateways: Vec<GatewayBinding>,
    #[serde(default)]
    pub principals: Vec<PrincipalBinding>,
    #[serde(default)]
    pub reinstatements: Vec<ReinstatementEntry>,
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

/// Canonical in-memory and `directory-view/v3` guest gateway view (zero landlord field).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayView {
    pub alias: String,
    pub route_mode: String,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub preferred_channel: Option<ChannelEndpoint>,
    pub channels: Vec<ChannelEndpoint>,
}

/// Canonical in-memory peer entry spanning `directory-view/v1`, `v2`, and `v3`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerEntry {
    pub seat: String,
    pub domains: Vec<String>,
    pub tools: Vec<String>,
    pub can_message: bool,
    pub readiness: Readiness,
    pub preferred_channel: Option<ChannelEndpoint>,
    pub channels: Vec<ChannelEndpoint>,
    pub landlord: Option<LandlordView>,
}

/// Canonical in-memory noninterfering per-seat projection (`directory-view/v3`,
/// with strict `directory-view/v1` and `directory-view/v2` triple-reader support).
/// Strictly omits global `policy_generation` and internal gateway seat IDs/channels/landlords.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryView {
    pub schema: String,
    pub caller: CallerSummary,
    pub landlord: Option<LandlordView>,
    pub supervisor: Option<String>,
    pub supervisor_preferred_channel: Option<ChannelEndpoint>,
    pub supervisor_channels: Vec<ChannelEndpoint>,
    pub supervisor_landlord: Option<LandlordView>,
    pub gateway: Option<GatewayView>,
    pub peers: Vec<PeerEntry>,
    pub visible_peer_count: usize,
    pub guide_peers_truncated: bool,
    pub guide_block: String,
}

/// Strictly closed `directory-view/v3` peer wire struct (mandatory landlord,
/// required-nullable `preferred_channel`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerEntryV3 {
    pub seat: String,
    pub domains: Vec<String>,
    pub tools: Vec<String>,
    pub can_message: bool,
    pub readiness: Readiness,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub preferred_channel: Option<ChannelEndpoint>,
    pub channels: Vec<ChannelEndpoint>,
    pub landlord: LandlordView,
}

/// Strictly closed `directory-view/v3` wire struct with required-nullable keys
/// and mandatory accountable human landlord.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryViewV3 {
    pub schema: String,
    pub caller: CallerSummary,
    pub landlord: LandlordView,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub supervisor: Option<String>,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub supervisor_preferred_channel: Option<ChannelEndpoint>,
    pub supervisor_channels: Vec<ChannelEndpoint>,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub supervisor_landlord: Option<LandlordView>,
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub gateway: Option<GatewayView>,
    pub peers: Vec<PeerEntryV3>,
    pub visible_peer_count: usize,
    pub guide_peers_truncated: bool,
    pub guide_block: String,
}

impl From<DirectoryViewV3> for DirectoryView {
    fn from(v3: DirectoryViewV3) -> Self {
        Self {
            schema: v3.schema,
            caller: v3.caller,
            landlord: Some(v3.landlord),
            supervisor: v3.supervisor,
            supervisor_preferred_channel: v3.supervisor_preferred_channel,
            supervisor_channels: v3.supervisor_channels,
            supervisor_landlord: v3.supervisor_landlord,
            gateway: v3.gateway,
            peers: v3
                .peers
                .into_iter()
                .map(|p| PeerEntry {
                    seat: p.seat,
                    domains: p.domains,
                    tools: p.tools,
                    can_message: p.can_message,
                    readiness: p.readiness,
                    preferred_channel: p.preferred_channel,
                    channels: p.channels,
                    landlord: Some(p.landlord),
                })
                .collect(),
            visible_peer_count: v3.visible_peer_count,
            guide_peers_truncated: v3.guide_peers_truncated,
            guide_block: v3.guide_block,
        }
    }
}

impl DirectoryViewV3 {
    pub fn try_from_view(view: &DirectoryView) -> Result<Self, AppError> {
        let landlord = view.landlord.clone().ok_or(AppError::ViewInvalid)?;
        let mut peers = Vec::with_capacity(view.peers.len());
        for p in &view.peers {
            let peer_landlord = p.landlord.clone().ok_or(AppError::ViewInvalid)?;
            peers.push(PeerEntryV3 {
                seat: p.seat.clone(),
                domains: p.domains.clone(),
                tools: p.tools.clone(),
                can_message: p.can_message,
                readiness: p.readiness,
                preferred_channel: p.preferred_channel.clone(),
                channels: p.channels.clone(),
                landlord: peer_landlord,
            });
        }
        Ok(Self {
            schema: view.schema.clone(),
            caller: view.caller.clone(),
            landlord,
            supervisor: view.supervisor.clone(),
            supervisor_preferred_channel: view.supervisor_preferred_channel.clone(),
            supervisor_channels: view.supervisor_channels.clone(),
            supervisor_landlord: view.supervisor_landlord.clone(),
            gateway: view.gateway.clone(),
            peers,
            visible_peer_count: view.visible_peer_count,
            guide_peers_truncated: view.guide_peers_truncated,
            guide_block: view.guide_block.clone(),
        })
    }
}

/// Strictly closed legacy `directory-view/v2` gateway wire struct (zero `preferred`/landlord).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayViewV2 {
    pub alias: String,
    pub route_mode: String,
    pub channels: Vec<ChannelEndpointV2>,
}

/// Strictly closed legacy `directory-view/v2` peer wire struct (zero `preferred`/landlord).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerEntryV2 {
    pub seat: String,
    pub domains: Vec<String>,
    pub tools: Vec<String>,
    pub can_message: bool,
    pub readiness: Readiness,
    pub channels: Vec<ChannelEndpointV2>,
}

/// Strictly closed legacy `directory-view/v2` wire struct (zero `preferred`/landlord).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryViewV2 {
    pub schema: String,
    pub caller: CallerSummary,
    pub supervisor: Option<String>,
    pub supervisor_channels: Vec<ChannelEndpointV2>,
    pub gateway: Option<GatewayViewV2>,
    pub peers: Vec<PeerEntryV2>,
    pub visible_peer_count: usize,
    pub guide_peers_truncated: bool,
    pub guide_block: String,
}

impl From<DirectoryViewV2> for DirectoryView {
    fn from(v2: DirectoryViewV2) -> Self {
        let to_ep = |ch: ChannelEndpointV2| ChannelEndpoint {
            kind: ch.kind,
            target: ch.target,
            preferred: false,
        };
        Self {
            schema: v2.schema,
            caller: v2.caller,
            landlord: None,
            supervisor: v2.supervisor,
            supervisor_preferred_channel: None,
            supervisor_channels: v2.supervisor_channels.into_iter().map(to_ep).collect(),
            supervisor_landlord: None,
            gateway: v2.gateway.map(|gw| GatewayView {
                alias: gw.alias,
                route_mode: gw.route_mode,
                preferred_channel: None,
                channels: gw.channels.into_iter().map(to_ep).collect(),
            }),
            peers: v2
                .peers
                .into_iter()
                .map(|p| PeerEntry {
                    seat: p.seat,
                    domains: p.domains,
                    tools: p.tools,
                    can_message: p.can_message,
                    readiness: p.readiness,
                    preferred_channel: None,
                    channels: p.channels.into_iter().map(to_ep).collect(),
                    landlord: None,
                })
                .collect(),
            visible_peer_count: v2.visible_peer_count,
            guide_peers_truncated: v2.guide_peers_truncated,
            guide_block: v2.guide_block,
        }
    }
}

impl DirectoryViewV2 {
    pub fn from_view(view: &DirectoryView) -> Self {
        let to_v2 = |ch: &ChannelEndpoint| ChannelEndpointV2 {
            kind: ch.kind,
            target: ch.target.clone(),
        };
        Self {
            schema: view.schema.clone(),
            caller: view.caller.clone(),
            supervisor: view.supervisor.clone(),
            supervisor_channels: view.supervisor_channels.iter().map(to_v2).collect(),
            gateway: view.gateway.as_ref().map(|gw| GatewayViewV2 {
                alias: gw.alias.clone(),
                route_mode: gw.route_mode.clone(),
                channels: gw.channels.iter().map(to_v2).collect(),
            }),
            peers: view
                .peers
                .iter()
                .map(|p| PeerEntryV2 {
                    seat: p.seat.clone(),
                    domains: p.domains.clone(),
                    tools: p.tools.clone(),
                    can_message: p.can_message,
                    readiness: p.readiness,
                    channels: p.channels.iter().map(to_v2).collect(),
                })
                .collect(),
            visible_peer_count: view.visible_peer_count,
            guide_peers_truncated: view.guide_peers_truncated,
            guide_block: view.guide_block.clone(),
        }
    }
}

/// Strictly closed legacy `directory-view/v1` gateway wire struct (zero channel fields).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayViewV1 {
    pub alias: String,
    pub route_mode: String,
}

/// Strictly closed legacy `directory-view/v1` peer wire struct (zero channel fields).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerEntryV1 {
    pub seat: String,
    pub domains: Vec<String>,
    pub tools: Vec<String>,
    pub can_message: bool,
    pub readiness: Readiness,
}

/// Strictly closed legacy `directory-view/v1` wire struct (zero channel fields).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectoryViewV1 {
    pub schema: String,
    pub caller: CallerSummary,
    pub supervisor: Option<String>,
    pub gateway: Option<GatewayViewV1>,
    pub peers: Vec<PeerEntryV1>,
    pub visible_peer_count: usize,
    pub guide_peers_truncated: bool,
    pub guide_block: String,
}

impl From<DirectoryViewV1> for DirectoryView {
    fn from(v1: DirectoryViewV1) -> Self {
        Self {
            schema: v1.schema,
            caller: v1.caller,
            landlord: None,
            supervisor: v1.supervisor,
            supervisor_preferred_channel: None,
            supervisor_channels: Vec::new(),
            supervisor_landlord: None,
            gateway: v1.gateway.map(|gw| GatewayView {
                alias: gw.alias,
                route_mode: gw.route_mode,
                preferred_channel: None,
                channels: Vec::new(),
            }),
            peers: v1
                .peers
                .into_iter()
                .map(|p| PeerEntry {
                    seat: p.seat,
                    domains: p.domains,
                    tools: p.tools,
                    can_message: p.can_message,
                    readiness: p.readiness,
                    preferred_channel: None,
                    channels: Vec::new(),
                    landlord: None,
                })
                .collect(),
            visible_peer_count: v1.visible_peer_count,
            guide_peers_truncated: v1.guide_peers_truncated,
            guide_block: v1.guide_block,
        }
    }
}

impl DirectoryViewV1 {
    pub fn from_view(view: &DirectoryView) -> Self {
        Self {
            schema: view.schema.clone(),
            caller: view.caller.clone(),
            supervisor: view.supervisor.clone(),
            gateway: view.gateway.as_ref().map(|gw| GatewayViewV1 {
                alias: gw.alias.clone(),
                route_mode: gw.route_mode.clone(),
            }),
            peers: view
                .peers
                .iter()
                .map(|p| PeerEntryV1 {
                    seat: p.seat.clone(),
                    domains: p.domains.clone(),
                    tools: p.tools.clone(),
                    can_message: p.can_message,
                    readiness: p.readiness,
                })
                .collect(),
            visible_peer_count: view.visible_peer_count,
            guide_peers_truncated: view.guide_peers_truncated,
            guide_block: view.guide_block.clone(),
        }
    }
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
    #[serde(deserialize_with = "deserialize_required_nullable")]
    pub correlation_id: Option<String>,
    #[serde(deserialize_with = "deserialize_required_nullable")]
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
    let ack: DeliveryAck = from_json_slice_strict(bytes).map_err(|_| AppError::DeliveryInvalid)?;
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
    #[serde(deserialize_with = "deserialize_unique_string_map")]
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
    #[serde(deserialize_with = "deserialize_unique_string_map")]
    pub params: BTreeMap<String, String>,
}

/// Exact `SPEC-025` 7-field closed `AttachmentResponse` (`env` ALWAYS `{}`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttachmentResponse {
    pub protocol: String,
    pub provider: String,
    pub status: AttachmentStatus,
    #[serde(default, deserialize_with = "deserialize_unique_string_map")]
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
    pub preferred_channel: Option<ChannelEndpoint>,
    pub channels: Vec<ChannelEndpoint>,
    pub landlord: Option<LandlordView>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SimulateRouteOutput {
    pub authoritative: bool,
    pub caller: String,
    pub target: String,
    pub permitted: bool,
    pub mode: Option<WireRouteMode>,
    pub preferred_channel: Option<ChannelEndpoint>,
    pub channels: Vec<ChannelEndpoint>,
    pub landlord: Option<LandlordView>,
    pub refusal_code: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandlordQueryOutput {
    pub caller: String,
    pub target: String,
    pub landlord: LandlordView,
}

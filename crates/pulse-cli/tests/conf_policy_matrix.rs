use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;

use proptest::prelude::*;
use pulse_cli::compiler::{
    authorize_delivery_for_peer, build_compiled_policy, compile_store,
    compile_store_with_lock_hook, landlord_from_view, load_and_verify_view, load_seat_from_store,
    parse_policy_toml, reconcile_store, revoke_seat, revoke_seat_with_lock_hook, route_from_view,
    simulate_route,
};
use pulse_cli::custody::{DirHandle, next_tmp_seq_for_test};
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::schema::{
    CallerSummary, ChannelEndpoint, ChannelEndpointInput, ChannelEndpointV2, ChannelKind,
    DeliveryRefusalCode, DirectoryViewV1, DirectoryViewV2, ExecutionClass, GatewayBinding,
    GenerationMeta, GrantEntry, LandlordCardInput, LandlordChannelInput, LandlordChannelKind,
    MAX_COMPILE_REVOCATIONS_BYTES, MAX_POLICY_FILE_BYTES, MetaSeatRecord, PeerEntryV1, PeerEntryV2,
    PrincipalBinding, PulsePolicy, Readiness, ReinstatementEntry, RevocationLedger,
    SCHEMA_DIRECTORY_VIEW_V1, SCHEMA_DIRECTORY_VIEW_V2, SCHEMA_DIRECTORY_VIEW_V3,
    SCHEMA_GENERATION_META, SCHEMA_PULSE_POLICY, SCHEMA_REVOCATIONS, SCHEMA_STORE_CURRENT,
    SCHEMA_TOPOLOGY_EXPORT, SeatClass, StoreCurrent, TopologyExport, TopologySeat, WireRouteMode,
};
use pulse_core::{MAX_GUIDE_BYTES, MAX_GUIDE_PEERS, NO_SEAT};

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn new(prefix: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let base = fs::canonicalize(std::env::temp_dir())?;
        let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = base.join(format!("pulse-{prefix}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn write_mode(path: &Path, bytes: &[u8], mode: u32) -> Result<(), Box<dyn std::error::Error>> {
    fs::write(path, bytes)?;
    fs::set_permissions(path, fs::Permissions::from_mode(mode))?;
    Ok(())
}

fn default_internal_landlords(cooperative_shared: bool) -> BTreeMap<String, LandlordCardInput> {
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
    map
}

fn default_landlords_with_guest(cooperative_shared: bool) -> BTreeMap<String, LandlordCardInput> {
    let mut map = default_internal_landlords(cooperative_shared);
    map.insert(
        "client-bob".to_string(),
        LandlordCardInput {
            display_name: "Bob External".to_string(),
            role: Some("Guest Sponsor".to_string()),
            cooperative_shared: false,
            channels: vec![
                LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: "bob-public@guest.example".to_string(),
                    preferred: true,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Handle,
                    target: "@bob_public".to_string(),
                    preferred: false,
                },
            ],
        },
    );
    map
}

fn normative_spec001_fixtures() -> (TopologyExport, PulsePolicy) {
    let topology = TopologyExport {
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
    let mut domains = BTreeMap::new();
    domains.insert("seat-alpha".to_string(), vec!["domain-core".to_string()]);
    let mut tools = BTreeMap::new();
    tools.insert("seat-alpha".to_string(), vec!["tool-cli".to_string()]);
    let mut seat_landlords = BTreeMap::new();
    seat_landlords.insert("seat-root".to_string(), "owner-alice".to_string());
    seat_landlords.insert("seat-guest".to_string(), "client-bob".to_string());
    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours,
        domains,
        tools,
        channels: BTreeMap::new(),
        landlords: default_landlords_with_guest(false),
        seat_landlords,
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
                uid: 501,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 502,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 503,
                seat: "seat-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 504,
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
        ],
        reinstatements: vec![],
    };
    (topology, policy)
}

#[test]
fn cp_pol_001_topology_schema_bounds_and_hygiene() -> Result<(), Box<dyn std::error::Error>> {
    let (topo, policy) = normative_spec001_fixtures();
    let compiled = build_compiled_policy(&topo, &policy)?;
    assert_eq!(compiled.seats.len(), 4);

    // N=1 single root
    let single_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![TopologySeat {
            id: "seat-00".to_string(),
            supervisor: None,
            class: SeatClass::Operator,
        }],
    };
    let mut single_seat_landlords = BTreeMap::new();
    single_seat_landlords.insert("seat-00".to_string(), "owner-alice".to_string());
    let single_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: default_internal_landlords(false),
        seat_landlords: single_seat_landlords,
        grants: vec![],
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    assert_eq!(build_compiled_policy(&single_topo, &single_pol)?.seats.len(), 1);

    // N=64 maximal supervision chain
    let mut chain_seats = Vec::new();
    let mut chain_grants = Vec::new();
    for i in 0..64usize {
        let id = format!("seat-{i:02}");
        let sup = if i == 0 {
            None
        } else {
            let parent = format!("seat-{:02}", i - 1);
            chain_grants.push(GrantEntry {
                from: id.clone(),
                to: parent.clone(),
                observe: true,
                message: true,
            });
            Some(parent)
        };
        chain_seats.push(TopologySeat {
            id,
            supervisor: sup,
            class: if i == 0 {
                SeatClass::Operator
            } else {
                SeatClass::Worker
            },
        });
    }
    let chain_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: chain_seats.clone(),
    };
    let chain_pol = PulsePolicy {
        grants: chain_grants,
        ..single_pol.clone()
    };
    assert_eq!(build_compiled_policy(&chain_topo, &chain_pol)?.seats.len(), 64);

    // N=0 refused
    let empty_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![],
    };
    assert_eq!(
        build_compiled_policy(&empty_topo, &single_pol).err(),
        Some(AppError::SeatCountOutOfBounds)
    );

    // N=65 refused
    let mut seats_65 = chain_seats;
    seats_65.push(TopologySeat {
        id: "seat-64".to_string(),
        supervisor: None,
        class: SeatClass::Worker,
    });
    let topo_65 = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: seats_65,
    };
    assert_eq!(
        build_compiled_policy(&topo_65, &single_pol).err(),
        Some(AppError::SeatCountOutOfBounds)
    );

    // Duplicate seat refused
    let dup_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![
            TopologySeat {
                id: "seat-a".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-a".to_string(),
                supervisor: None,
                class: SeatClass::Lead,
            },
        ],
    };
    assert_eq!(
        build_compiled_policy(&dup_topo, &single_pol).err(),
        Some(AppError::DuplicateSeat)
    );

    // Unknown field and invalid class refused by strict JSON parsing
    let unknown_field = r#"{"schema":"topology-export/v1","generation":1,"extra":true,"seats":[]}"#;
    assert!(serde_json::from_str::<TopologyExport>(unknown_field).is_err());
    let bad_class =
        r#"{"schema":"topology-export/v1","generation":1,"seats":[{"id":"a","class":"admin"}]}"#;
    assert!(serde_json::from_str::<TopologyExport>(bad_class).is_err());

    // >256 KiB topology file refused with InputTooLarge
    let scratch = ScratchDir::new("pol001")?;
    let big_topo = scratch.path().join("big-topo.json");
    let pol_path = scratch.path().join("policy.toml");
    let store_path = scratch.path().join("store");
    write_mode(&big_topo, &vec![b' '; MAX_POLICY_FILE_BYTES + 1], 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&big_topo, &pol_path, &store_path).err(),
        Some(AppError::InputTooLarge)
    );

    Ok(())
}

#[test]
fn cp_pol_002_policy_toml_strict_parsing_and_custody() -> Result<(), Box<dyn std::error::Error>> {
    let (topo, mut policy) = normative_spec001_fixtures();
    // Deduplication and lexicographic sorting of domains and tools
    policy.domains.insert(
        "seat-alpha".to_string(),
        vec![
            "dom-z".to_string(),
            "dom-a".to_string(),
            "dom-z".to_string(),
        ],
    );
    policy.tools.insert(
        "seat-alpha".to_string(),
        vec![
            "tool-b".to_string(),
            "tool-a".to_string(),
            "tool-a".to_string(),
        ],
    );
    policy.grants.push(GrantEntry {
        from: "seat-root".to_string(),
        to: "seat-alpha".to_string(),
        observe: true,
        message: true,
    });
    let compiled = build_compiled_policy(&topo, &policy)?;
    let root_view = compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-root")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing root view")?;
    let alpha_peer = root_view
        .peers
        .iter()
        .find(|p| p.seat == "seat-alpha")
        .ok_or("missing alpha peer")?;
    assert_eq!(alpha_peer.domains, vec!["dom-a", "dom-z"]);
    assert_eq!(alpha_peer.tools, vec!["tool-a", "tool-b"]);
    // Default omitted [channels] entry yields [curator_host(seat_id, preferred=true)]
    assert_eq!(
        alpha_peer.channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "seat-alpha".to_string(),
            preferred: true,
        }]
    );
    assert_eq!(alpha_peer.preferred_channel.as_ref(), Some(&alpha_peer.channels[0]));

    // Positive channel & landlord configuration:
    // - explicit non-zero preferred index `[1]` preserved verbatim (order never re-sorted!)
    // - 0 preferred input normalized to `[0].preferred = true`
    // - Room ID with uppercase & port boundaries 1/65535, max 4 endpoints, exact 128B Matrix target
    // - all 5 landlord contact kinds (`matrix | email | phone | handle | note`), exact 64B handle incl. `@`
    let target_128 = format!("@{}:{}.example", "a".repeat(64), "b".repeat(54));
    assert_eq!(target_128.len(), 128);
    let handle_64 = format!("@{}", "h".repeat(63));
    assert_eq!(handle_64.len(), 64);
    let mut chan_pol = policy.clone();
    chan_pol.channels.insert(
        "seat-root".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@seat-root:fleet.example:1".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-root".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "!Room_Root-1:fleet.example:65535".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: target_128.clone(),
                preferred: false,
            },
        ],
    );
    // 0 preferred marked -> normalizes index [0].preferred = true
    chan_pol.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!AlphaRoom:fleet.example".to_string(),
            preferred: false,
        }],
    );
    chan_pol.gateways[0].channels = vec![
        ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!public-backup:gateway.example".to_string(),
            preferred: false,
        },
        ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!public-lobby:gateway.example".to_string(),
            preferred: true,
        },
    ];
    // Exercise all 5 landlord contact kinds + 64B handle incl. `@` + non-zero preferred index
    chan_pol.landlords.insert(
        "owner-all-kinds".to_string(),
        LandlordCardInput {
            display_name: "Dana Ops".to_string(),
            role: Some("Primary Maintainer".to_string()),
            cooperative_shared: false,
            channels: vec![
                LandlordChannelInput {
                    kind: LandlordChannelKind::Phone,
                    target: "+15550100100".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Handle,
                    target: handle_64.clone(),
                    preferred: true,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: "dana.ops+alerts@ops-team.example.invalid".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Note,
                    target: "Page on-call desk UTC 08:00-20:00".to_string(),
                    preferred: false,
                },
            ],
        },
    );
    chan_pol
        .seat_landlords
        .insert("seat-alpha".to_string(), "owner-all-kinds".to_string());
    let chan_compiled = build_compiled_policy(&topo, &chan_pol)?;
    let alpha_v = chan_compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-alpha")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing alpha view")?;
    // Priority order strictly preserved AND explicit non-zero preferred index [1] preserved!
    assert_eq!(alpha_v.supervisor_channels.len(), 4);
    assert_eq!(alpha_v.supervisor_channels[0].kind, ChannelKind::Matrix);
    assert!(!alpha_v.supervisor_channels[0].preferred);
    assert_eq!(
        alpha_v.supervisor_channels[1].kind,
        ChannelKind::CuratorHost
    );
    assert_eq!(alpha_v.supervisor_channels[1].target, "seat-root");
    assert!(alpha_v.supervisor_channels[1].preferred);
    assert_eq!(
        alpha_v.supervisor_preferred_channel.as_ref(),
        Some(&alpha_v.supervisor_channels[1])
    );
    assert_eq!(alpha_v.supervisor_channels[3].target, target_128);
    let alpha_lv = alpha_v.landlord.as_ref().ok_or("missing alpha landlord")?;
    assert_eq!(alpha_lv.id, "owner-all-kinds");
    assert!(!alpha_lv.inherited);
    assert_eq!(alpha_lv.source_seat.as_deref(), Some("seat-alpha"));
    assert_eq!(alpha_lv.preferred_channel.kind, LandlordChannelKind::Handle);
    assert_eq!(alpha_lv.preferred_channel.target, handle_64);
    assert!(alpha_lv.preferred_channel.preferred);
    assert_eq!(alpha_lv.channels.len(), 4);
    let guest_v = chan_compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-guest")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing guest view")?;
    assert_eq!(
        guest_v.gateway.as_ref().and_then(|g| g.preferred_channel.as_ref()),
        Some(&ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!public-lobby:gateway.example".to_string(),
            preferred: true,
        })
    );

    // Negative channel & preferred tests:
    // 1. Explicit empty [] fails
    let mut empty_ch = policy.clone();
    empty_ch.channels.insert("seat-alpha".to_string(), vec![]);
    assert_eq!(
        build_compiled_policy(&topo, &empty_ch).err(),
        Some(AppError::PolicyInvalid)
    );

    // 1b. >1 preferred on seat channels or gateway channels fails PolicyInvalid
    let mut two_pref_seat = policy.clone();
    two_pref_seat.channels.insert(
        "seat-alpha".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-alpha".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
                preferred: true,
            },
        ],
    );
    assert_eq!(
        build_compiled_policy(&topo, &two_pref_seat).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut two_pref_gw = policy.clone();
    two_pref_gw.gateways[0].channels = vec![
        ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!gw1:gateway.example".to_string(),
            preferred: true,
        },
        ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!gw2:gateway.example".to_string(),
            preferred: true,
        },
    ];
    assert_eq!(
        build_compiled_policy(&topo, &two_pref_gw).err(),
        Some(AppError::PolicyInvalid)
    );

    // 2. 5 endpoints (> MAX_CHANNELS_PER_SEAT=4) fails
    let mut five_ch = policy.clone();
    five_ch.channels.insert(
        "seat-alpha".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-alpha".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a2:fleet.example".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a3:fleet.example".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a4:fleet.example".to_string(),
                preferred: false,
            },
        ],
    );
    assert_eq!(
        build_compiled_policy(&topo, &five_ch).err(),
        Some(AppError::PolicyInvalid)
    );

    // 3. Duplicate (kind, target) fails without silent dedup
    let mut dup_ch = policy.clone();
    dup_ch.channels.insert(
        "seat-alpha".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
                preferred: false,
            },
        ],
    );
    assert_eq!(
        build_compiled_policy(&topo, &dup_ch).err(),
        Some(AppError::PolicyInvalid)
    );

    // 4. Unknown seat key in [channels] fails with UnknownSeatRef
    let mut unknown_ch = policy.clone();
    unknown_ch.channels.insert(
        "seat-ghost".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@ghost:fleet.example".to_string(),
            preferred: true,
        }],
    );
    assert_eq!(
        build_compiled_policy(&topo, &unknown_ch).err(),
        Some(AppError::UnknownSeatRef)
    );

    // 5. curator_host target != owning seat ID fails (PolicyInvalid); 65B Host label fails (LabelInvalid)
    let mut mismatch_host = policy.clone();
    mismatch_host.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::CuratorHost,
            target: "seat-root".to_string(),
            preferred: true,
        }],
    );
    assert_eq!(
        build_compiled_policy(&topo, &mismatch_host).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut overlong_host = policy.clone();
    overlong_host.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::CuratorHost,
            target: "a".repeat(65),
            preferred: true,
        }],
    );
    assert_eq!(
        build_compiled_policy(&topo, &overlong_host).err(),
        Some(AppError::LabelInvalid)
    );

    // 6. Malformed Matrix targets
    let target_129 = format!("@{}:{}.example", "a".repeat(64), "b".repeat(55));
    assert_eq!(target_129.len(), 129);
    let dns_label_64 = format!("@a:{}.example", "b".repeat(64));
    let bad_matrix_targets = [
        target_129.as_str(),
        dns_label_64.as_str(),
        "@a:127.0.0.1",
        "@a:127.0.0.1:8448",
        "@a:localhost",
        "@a:fleet.example:0",
        "@a:fleet.example:65536",
        "@a:fleet.example:08448",
        "@a:fleet.example:8448:9000",
        "@a:fleet.example:",
        "@a\x1b[31m:fleet.example",
        "@a\n:fleet.example",
        "@a\r:fleet.example",
        "@a\0:fleet.example",
        "@a b:fleet.example",
        "@a..b:fleet.example",
        "@user:pass@fleet.example",
        "@a/b:fleet.example",
        "@a\\b:fleet.example",
        "@a?q=1:fleet.example",
        "@a#frag:fleet.example",
        "@a%20:fleet.example",
        "@a'b:fleet.example",
        "@a\"b:fleet.example",
        "@a`b:fleet.example",
        "@Upper:fleet.example",
        "#room:fleet.example",
        "seat-alpha",
    ];
    for bad in bad_matrix_targets {
        let mut bad_pol = policy.clone();
        bad_pol.channels.insert(
            "seat-alpha".to_string(),
            vec![ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: bad.to_string(),
                preferred: true,
            }],
        );
        assert_eq!(
            build_compiled_policy(&topo, &bad_pol).err(),
            Some(AppError::PolicyInvalid),
            "expected PolicyInvalid for bad matrix target {bad:?}"
        );
    }

    // 7. Landlord validation & contextual TOML parsing refusals:
    // (a) Contextual TOML parser returns LandlordInvalid on unknown contact kind or malformed [landlords]
    let bad_kind_toml = r#"
schema = "pulse-policy/v1"
policy_generation = 1
[landlords.owner-bad]
display_name = "Bad Kind"
channels = [{ kind = "sms", target = "+15550100100" }]
"#;
    assert_eq!(
        parse_policy_toml(bad_kind_toml).err(),
        Some(AppError::LandlordInvalid)
    );
    let bad_field_toml = r#"
schema = "pulse-policy/v1"
policy_generation = 1
[landlords.owner-bad]
display_name = "Bad Field"
rogue = true
channels = [{ kind = "email", target = "bad@example.invalid" }]
"#;
    assert_eq!(
        parse_policy_toml(bad_field_toml).err(),
        Some(AppError::LandlordInvalid)
    );

    // (b) LandlordMissing: root without landlord, active guest without direct landlord
    let mut missing_root_ll = policy.clone();
    missing_root_ll.seat_landlords.remove("seat-root");
    assert_eq!(
        build_compiled_policy(&topo, &missing_root_ll).err(),
        Some(AppError::LandlordMissing)
    );
    let mut missing_guest_ll = policy.clone();
    missing_guest_ll.seat_landlords.remove("seat-guest");
    assert_eq!(
        build_compiled_policy(&topo, &missing_guest_ll).err(),
        Some(AppError::LandlordMissing)
    );

    // (c) LandlordUnknown: [seat_landlords] referencing undeclared landlord
    let mut unknown_ll = policy.clone();
    unknown_ll
        .seat_landlords
        .insert("seat-alpha".to_string(), "owner-ghost".to_string());
    assert_eq!(
        build_compiled_policy(&topo, &unknown_ll).err(),
        Some(AppError::LandlordUnknown)
    );

    // (d) LandlordInvalid: >64 landlords, 0 or 5 contacts, duplicate contacts, >1 preferred,
    // bad email / phone / handle (incl. 65B handle) / note / display_name / role
    let mut over64_ll = policy.clone();
    for i in 0..65usize {
        over64_ll.landlords.insert(
            format!("ll-{i:02}"),
            LandlordCardInput {
                display_name: format!("Owner {i:02}"),
                role: None,
                cooperative_shared: false,
                channels: vec![LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: format!("owner{i:02}@example.invalid"),
                    preferred: true,
                }],
            },
        );
    }
    assert_eq!(
        build_compiled_policy(&topo, &over64_ll).err(),
        Some(AppError::LandlordInvalid)
    );

    let mut two_pref_ll = policy.clone();
    two_pref_ll
        .landlords
        .get_mut("owner-alice")
        .ok_or("missing owner-alice")?
        .channels[1]
        .preferred = true;
    assert_eq!(
        build_compiled_policy(&topo, &two_pref_ll).err(),
        Some(AppError::LandlordInvalid)
    );

    let mut five_ch_ll = policy.clone();
    five_ch_ll
        .landlords
        .get_mut("owner-alice")
        .ok_or("missing owner-alice")?
        .channels = (0..5)
        .map(|i| LandlordChannelInput {
            kind: LandlordChannelKind::Email,
            target: format!("a{i}@example.invalid"),
            preferred: i == 0,
        })
        .collect();
    assert_eq!(
        build_compiled_policy(&topo, &five_ch_ll).err(),
        Some(AppError::LandlordInvalid)
    );

    let handle_65 = format!("@{}", "h".repeat(64));
    assert_eq!(handle_65.len(), 65);
    let note_129 = "n".repeat(129);
    let bad_contacts: &[(LandlordChannelKind, &str)] = &[
        (LandlordChannelKind::Email, "bad@127.0.0.1"),
        (LandlordChannelKind::Email, "bad@localhost"),
        (LandlordChannelKind::Email, "bad@foo.1"),
        (LandlordChannelKind::Email, ".bad@example.invalid"),
        (LandlordChannelKind::Email, "a..b@example.invalid"),
        (LandlordChannelKind::Email, "a@b@example.invalid"),
        (LandlordChannelKind::Phone, "+01234567"),
        (LandlordChannelKind::Phone, "15550100100"),
        (LandlordChannelKind::Phone, "+123456"),
        (LandlordChannelKind::Phone, "+1234567890123456"),
        (LandlordChannelKind::Phone, "+1-555-0100"),
        (LandlordChannelKind::Handle, "@"),
        (LandlordChannelKind::Handle, "@@double"),
        (LandlordChannelKind::Handle, "@bad..handle"),
        (LandlordChannelKind::Handle, "@bad handle"),
        (LandlordChannelKind::Handle, "https://bad.example"),
        (LandlordChannelKind::Handle, "@bad?q=1"),
        (LandlordChannelKind::Handle, handle_65.as_str()),
        (LandlordChannelKind::Note, ""),
        (LandlordChannelKind::Note, " leading"),
        (LandlordChannelKind::Note, "bad(paren)"),
        (LandlordChannelKind::Note, "bad,comma"),
        (LandlordChannelKind::Note, note_129.as_str()),
    ];
    for &(kind, target) in bad_contacts {
        let mut bad_c = policy.clone();
        bad_c.landlords.insert(
            "owner-bad".to_string(),
            LandlordCardInput {
                display_name: "Bad Contact".to_string(),
                role: None,
                cooperative_shared: false,
                channels: vec![LandlordChannelInput {
                    kind,
                    target: target.to_string(),
                    preferred: true,
                }],
            },
        );
        assert_eq!(
            build_compiled_policy(&topo, &bad_c).err(),
            Some(AppError::LandlordInvalid),
            "expected LandlordInvalid for {kind:?} {target:?}"
        );
    }

    // (e) Active guest without explicit Guest principal binding refused PolicyInvalid on v3
    let mut unbound_guest = policy.clone();
    unbound_guest.principals.retain(|p| p.seat != "seat-guest");
    assert_eq!(
        build_compiled_policy(&topo, &unbound_guest).err(),
        Some(AppError::PolicyInvalid)
    );

    // (f) Universal zero seat-ID / agent-endpoint hygiene across ALL landlord cards & fields
    //     (including observe-only handle and unused landlord cards!)
    let mut seat_id_in_handle = policy.clone();
    seat_id_in_handle.landlords.insert(
        "unused-leak".to_string(),
        LandlordCardInput {
            display_name: "Unused Card".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Handle,
                target: "@ops_seat-alpha".to_string(),
                preferred: true,
            }],
        },
    );
    assert_eq!(
        build_compiled_policy(&topo, &seat_id_in_handle).err(),
        Some(AppError::PolicyInvalid)
    );

    let mut agent_ep_in_note = policy.clone();
    agent_ep_in_note.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@agent-alpha:fleet.example".to_string(),
            preferred: true,
        }],
    );
    agent_ep_in_note.landlords.insert(
        "unused-ep-leak".to_string(),
        LandlordCardInput {
            display_name: "Unused Card".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Note,
                target: "Ping @agent-alpha:fleet.example for ops".to_string(),
                preferred: true,
            }],
        },
    );
    assert_eq!(
        build_compiled_policy(&topo, &agent_ep_in_note).err(),
        Some(AppError::PolicyInvalid)
    );

    // 8. Guest & public gateway disjointness (including cross-kind landlord contact overlap,
    //    GatewayBinding.alias overlap, and revoked internal landlord assignment!)
    let mut gw_host = policy.clone();
    gw_host.gateways[0].channels = vec![ChannelEndpointInput {
        kind: ChannelKind::CuratorHost,
        target: "seat-gw".to_string(),
        preferred: true,
    }];
    assert_eq!(
        build_compiled_policy(&topo, &gw_host).err(),
        Some(AppError::PolicyInvalid)
    );

    // Guest sharing internal landlord ID refused
    let mut guest_shared_ll = policy.clone();
    guest_shared_ll
        .seat_landlords
        .insert("seat-guest".to_string(), "owner-alice".to_string());
    assert_eq!(
        build_compiled_policy(&topo, &guest_shared_ll).err(),
        Some(AppError::PolicyInvalid)
    );

    // Cross-kind overlap: guest note/display_name mentions internal landlord email/handle/ID
    let mut guest_cross_kind = policy.clone();
    guest_cross_kind
        .landlords
        .get_mut("client-bob")
        .ok_or("client-bob")?
        .channels
        .push(LandlordChannelInput {
            kind: LandlordChannelKind::Note,
            target: "Escalate via ALICE@EXAMPLE.INVALID".to_string(),
            preferred: false,
        });
    assert_eq!(
        build_compiled_policy(&topo, &guest_cross_kind).err(),
        Some(AppError::PolicyInvalid)
    );

    // Revoked internal seat's direct landlord is STILL protected against guest overlap!
    let mut rev_topo = topo.clone();
    rev_topo.seats.push(TopologySeat {
        id: "seat-rev-int".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    let mut rev_overlap_pol = policy.clone();
    rev_overlap_pol.revoked.push("seat-rev-int".to_string());
    rev_overlap_pol.landlords.insert(
        "owner-retired".to_string(),
        LandlordCardInput {
            display_name: "Retired Owner".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Phone,
                target: "+15550199999".to_string(),
                preferred: true,
            }],
        },
    );
    rev_overlap_pol
        .seat_landlords
        .insert("seat-rev-int".to_string(), "owner-retired".to_string());
    rev_overlap_pol
        .landlords
        .get_mut("client-bob")
        .ok_or("client-bob")?
        .channels
        .push(LandlordChannelInput {
            kind: LandlordChannelKind::Note,
            target: "Call +15550199999".to_string(),
            preferred: false,
        });
    assert_eq!(
        build_compiled_policy(&rev_topo, &rev_overlap_pol).err(),
        Some(AppError::PolicyInvalid)
    );

    // GatewayBinding.alias overlapping internal landlord ID refused
    let mut gw_alias_ll = policy.clone();
    gw_alias_ll.gateways[0].alias = "pub-owner-alice".to_string();
    assert_eq!(
        build_compiled_policy(&topo, &gw_alias_ll).err(),
        Some(AppError::PolicyInvalid)
    );

    for leaky_gw in [
        "@seat-gw:public.example",
        "!SEAT-GW-help:public.example",
        "@help:seat-gw.public.example",
        "!help:seat-gw.public.example:8448",
        "@seat-alpha:public.example",
        "@help:seat-root.public.example",
        "@owner-alice:public.example",
        "@alice-human:example.invalid",
    ] {
        let mut bad_gw = policy.clone();
        bad_gw.gateways[0].channels = vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: leaky_gw.to_string(),
            preferred: true,
        }];
        assert_eq!(
            build_compiled_policy(&topo, &bad_gw).err(),
            Some(AppError::PolicyInvalid),
            "expected PolicyInvalid for leaky gateway channel {leaky_gw:?}"
        );
    }

    let mut overlap_gw = policy.clone();
    overlap_gw.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!Shared-Room:fleet.example".to_string(),
            preferred: true,
        }],
    );
    overlap_gw.gateways[0].channels = vec![ChannelEndpointInput {
        kind: ChannelKind::Matrix,
        target: "!shared-room:fleet.example".to_string(),
        preferred: true,
    }];
    assert_eq!(
        build_compiled_policy(&topo, &overlap_gw).err(),
        Some(AppError::PolicyInvalid)
    );

    // Unknown TOML field rejected
    let bad_toml = "schema = \"pulse-policy/v1\"\npolicy_generation = 1\nunknown_flag = true\n";
    assert!(toml::from_str::<PulsePolicy>(bad_toml).is_err());

    // >8 distinct domains refused
    let mut too_many_domains = policy.clone();
    too_many_domains.domains.insert(
        "seat-alpha".to_string(),
        (0..9).map(|i| format!("dom-{i}")).collect(),
    );
    assert_eq!(
        build_compiled_policy(&topo, &too_many_domains).err(),
        Some(AppError::PolicyInvalid)
    );

    // Guest self-alias collision refused (alias == guest.id)
    let mut bad_alias = policy.clone();
    bad_alias.gateways[0].alias = "seat-guest".to_string();
    assert_eq!(
        build_compiled_policy(&topo, &bad_alias).err(),
        Some(AppError::PolicyInvalid)
    );

    // Class / execution_class mismatch refused
    let mut bad_exec = policy.clone();
    bad_exec.principals[3].execution_class = ExecutionClass::IsolatedWorker;
    assert_eq!(
        build_compiled_policy(&topo, &bad_exec).err(),
        Some(AppError::PolicyInvalid)
    );

    // Undeclared seat reference refused
    let mut bad_ref = policy.clone();
    bad_ref.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-ghost".to_string(),
        observe: true,
        message: false,
    });
    assert_eq!(
        build_compiled_policy(&topo, &bad_ref).err(),
        Some(AppError::UnknownSeatRef)
    );

    // Custody checks on TOML policy: 0o644 (group/world readable) and symlink refused
    let scratch = ScratchDir::new("pol002")?;
    let topo_path = scratch.path().join("topology.json");
    let pol_path = scratch.path().join("policy.toml");
    let sym_pol = scratch.path().join("policy-link.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o644)?;
    assert_eq!(
        compile_store(&topo_path, &pol_path, &store_path).err(),
        Some(AppError::InputCustody)
    );

    fs::set_permissions(&pol_path, fs::Permissions::from_mode(0o600))?;
    symlink(&pol_path, &sym_pol)?;
    assert_eq!(
        compile_store(&topo_path, &sym_pol, &store_path).err(),
        Some(AppError::InputCustody)
    );

    Ok(())
}

#[test]
fn cp_pol_003_complete_64x64_matrix_and_default_deny() -> Result<(), Box<dyn std::error::Error>> {
    // Construct a full 64-seat topology spanning 8 contours, operators, leads,
    // workers, gateways, and guests, then exhaustively verify all 64x64 = 4,096 pairs.
    let mut seats = Vec::with_capacity(64);
    let mut contours: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut channels: BTreeMap<String, Vec<ChannelEndpointInput>> = BTreeMap::new();
    let mut landlords: BTreeMap<String, LandlordCardInput> = default_internal_landlords(false);
    let mut seat_landlords: BTreeMap<String, String> = BTreeMap::new();
    let mut grants = Vec::new();
    let mut gateways = Vec::new();
    let mut principals = Vec::new();

    seat_landlords.insert("seat-00".to_string(), "owner-alice".to_string());
    landlords.insert(
        "owner-lead-odd".to_string(),
        LandlordCardInput {
            display_name: "Odd Lead Owner".to_string(),
            role: Some("Contour Lead".to_string()),
            cooperative_shared: false,
            channels: vec![
                LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: "odd-lead@example.invalid".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Phone,
                    target: "+15550100200".to_string(),
                    preferred: true,
                },
            ],
        },
    );

    // Seat layout:
    // 0: operator root (direct owner-alice)
    // 1..=7: contour leads supervised by 0 (odd leads have direct owner-lead-odd, even inherit owner-alice)
    // 8..=15: gateways supervised by lead (i % 7 + 1)
    // 16..=23: guests bound to gateway (8 + (i - 16)), each with disjoint guest-sponsor-XX
    // 24..=63: workers supervised by lead (1 + (i % 7))
    for i in 0..64usize {
        let id = format!("seat-{i:02}");
        let contour = format!("contour-{}", i % 8);
        contours.entry(contour).or_default().push(id.clone());

        if i % 3 == 1 {
            channels.insert(
                id.clone(),
                vec![
                    ChannelEndpointInput {
                        kind: ChannelKind::Matrix,
                        target: format!("@s{i:02}:fleet.example"),
                        preferred: false,
                    },
                    ChannelEndpointInput {
                        kind: ChannelKind::CuratorHost,
                        target: id.clone(),
                        preferred: true,
                    },
                ],
            );
        } else if i % 3 == 2 {
            channels.insert(
                id.clone(),
                vec![ChannelEndpointInput {
                    kind: ChannelKind::Matrix,
                    target: format!("!room-{i:02}:fleet.example"),
                    preferred: false,
                }],
            );
        }

        let (class, supervisor, exec_class) = if i == 0 {
            (SeatClass::Operator, None, ExecutionClass::Owner)
        } else if i <= 7 {
            if i % 2 == 1 {
                seat_landlords.insert(id.clone(), "owner-lead-odd".to_string());
            }
            (
                SeatClass::Lead,
                Some("seat-00".to_string()),
                ExecutionClass::IsolatedWorker,
            )
        } else if i <= 15 {
            let lead = format!("seat-{:02}", 1 + (i % 7));
            (SeatClass::Gateway, Some(lead), ExecutionClass::IsolatedWorker)
        } else if i <= 23 {
            let g_ll = format!("guest-sponsor-{:02}", i - 16);
            landlords.insert(
                g_ll.clone(),
                LandlordCardInput {
                    display_name: format!("Guest Sponsor {:02}", i - 16),
                    role: Some("External Sponsor".to_string()),
                    cooperative_shared: false,
                    channels: vec![LandlordChannelInput {
                        kind: LandlordChannelKind::Email,
                        target: format!("sponsor-{:02}@guest.example", i - 16),
                        preferred: true,
                    }],
                },
            );
            seat_landlords.insert(id.clone(), g_ll);
            (
                SeatClass::Guest,
                Some("seat-00".to_string()),
                ExecutionClass::Guest,
            )
        } else {
            let lead = format!("seat-{:02}", 1 + (i % 7));
            (SeatClass::Worker, Some(lead), ExecutionClass::IsolatedWorker)
        };

        if let Some(sup) = &supervisor
            && class != SeatClass::Guest
        {
            grants.push(GrantEntry {
                from: id.clone(),
                to: sup.clone(),
                observe: true,
                message: true,
            });
        }

        if class == SeatClass::Guest {
            let gw_id = format!("seat-{:02}", 8 + (i - 16));
            let alias = format!("gw-alias-{:02}", i - 16);
            gateways.push(GatewayBinding {
                guest: id.clone(),
                gateway: gw_id.clone(),
                alias,
                channels: vec![ChannelEndpointInput {
                    kind: ChannelKind::Matrix,
                    target: format!("!public-lobby-{:02}:gateway.example", i - 16),
                    preferred: true,
                }],
            });
            grants.push(GrantEntry {
                from: id.clone(),
                to: gw_id,
                observe: true,
                message: true,
            });
        }

        principals.push(PrincipalBinding {
            uid: 10_000 + u32::try_from(i)?,
            seat: id.clone(),
            execution_class: exec_class,
        });

        seats.push(TopologySeat {
            id,
            supervisor,
            class,
        });
    }

    // Add explicit non-supervisor peer grants (mix of observe-only and observe+message)
    // leaving most same-contour sibling pairs UNGRANTED to verify strict default deny.
    for i in 24..40usize {
        let from = format!("seat-{i:02}");
        let peer_msg = format!("seat-{:02}", i + 1);
        let peer_obs = format!("seat-{:02}", i + 2);
        grants.push(GrantEntry {
            from: from.clone(),
            to: peer_msg,
            observe: true,
            message: true,
        });
        grants.push(GrantEntry {
            from,
            to: peer_obs,
            observe: true,
            message: false,
        });
    }

    let topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats,
    };
    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours,
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: channels.clone(),
        landlords,
        seat_landlords,
        grants: grants.clone(),
        gateways: gateways.clone(),
        principals,
        reinstatements: vec![],
    };

    let compiled = build_compiled_policy(&topo, &policy)?;
    assert_eq!(compiled.seats.len(), 64);

    let expected_seat_channels = |seat_id: &str| -> Vec<ChannelEndpoint> {
        if let Some(inputs) = channels.get(seat_id) {
            let pref_cnt = inputs.iter().filter(|e| e.preferred).count();
            inputs
                .iter()
                .enumerate()
                .map(|(idx, ep)| ChannelEndpoint {
                    kind: ep.kind,
                    target: ep.target.clone(),
                    preferred: if pref_cnt == 0 { idx == 0 } else { ep.preferred },
                })
                .collect()
        } else {
            vec![ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: seat_id.to_string(),
                preferred: true,
            }]
        }
    };

    // Independent oracle for effective landlord (id, preferred_contact_target, inherited)
    // computed strictly from topology supervision links + policy.seat_landlords + policy.landlords.
    let topo_by_id: BTreeMap<&str, &TopologySeat> =
        topo.seats.iter().map(|s| (s.id.as_str(), s)).collect();
    let expected_landlord_pref = |ll_id: &str| -> String {
        let card = &policy.landlords[ll_id];
        card.channels
            .iter()
            .find(|c| c.preferred)
            .unwrap_or(&card.channels[0])
            .target
            .clone()
    };
    let expected_effective_landlord =
        |seat_id: &str| -> Result<(String, String, bool), &'static str> {
            let mut cur = seat_id;
            let mut inherited = false;
            loop {
                if let Some(ll_id) = policy.seat_landlords.get(cur) {
                    return Ok((ll_id.clone(), expected_landlord_pref(ll_id), inherited));
                }
                let rec = topo_by_id.get(cur).ok_or("missing topology seat")?;
                assert_ne!(rec.class, SeatClass::Guest);
                cur = rec.supervisor.as_deref().ok_or("non-root must have supervisor")?;
                inherited = true;
            }
        };

    // Exhaustive oracle over all 64 x 64 = 4,096 pairs including channel & landlord projections
    let mut explicit_obs = [[false; 64]; 64];
    let mut explicit_msg = [[false; 64]; 64];
    for g in &grants {
        let f = usize::from(*compiled.seat_index.get(&g.from).ok_or("from")?);
        let t = usize::from(*compiled.seat_index.get(&g.to).ok_or("to")?);
        explicit_obs[f][t] = g.observe;
        explicit_msg[f][t] = g.message;
    }

    let mut pairs_checked = 0usize;
    for c in 0..64u8 {
        let c_usize = usize::from(c);
        let c_seat = &compiled.seats[c_usize];
        let c_view = c_seat.view.as_ref().ok_or("active view")?;
        let topo_rec = topo_by_id
            .get(c_seat.id.as_str())
            .ok_or("missing topology seat")?;
        let expected_sup: Option<String> = if topo_rec.class == SeatClass::Guest {
            None
        } else {
            topo_rec.supervisor.clone()
        };
        assert_eq!(c_view.supervisor, expected_sup);

        let (exp_c_id, exp_c_pref, exp_c_inh) = expected_effective_landlord(&c_seat.id)?;
        let exp_c_src = if !exp_c_inh {
            Some(c_seat.id.clone())
        } else if let Some(sup) = &expected_sup {
            let (_, _, sup_inh) = expected_effective_landlord(sup)?;
            if !sup_inh { Some(sup.clone()) } else { None }
        } else {
            None
        };
        let caller_lv = c_view.landlord.as_ref().ok_or("caller landlord")?;
        assert_eq!(caller_lv.id, exp_c_id);
        assert_eq!(caller_lv.preferred_channel.target, exp_c_pref);
        assert_eq!(caller_lv.inherited, exp_c_inh);
        assert_eq!(caller_lv.source_seat, exp_c_src);

        if let Some(sup) = &expected_sup {
            assert_eq!(c_view.supervisor_channels, expected_seat_channels(sup));
            let (exp_s_id, exp_s_pref, exp_s_inh) = expected_effective_landlord(sup)?;
            let sup_lv = c_view
                .supervisor_landlord
                .as_ref()
                .ok_or("supervisor landlord")?;
            assert_eq!(sup_lv.id, exp_s_id);
            assert_eq!(sup_lv.preferred_channel.target, exp_s_pref);
            assert_eq!(sup_lv.inherited, exp_s_inh);
            assert_eq!(
                sup_lv.source_seat,
                if !exp_s_inh { Some(sup.clone()) } else { None }
            );
        } else {
            assert!(c_view.supervisor_channels.is_empty());
            assert!(c_view.supervisor_landlord.is_none());
        }
        for peer in &c_view.peers {
            let (exp_p_id, exp_p_pref, exp_p_inh) = expected_effective_landlord(&peer.seat)?;
            let peer_lv = peer.landlord.as_ref().ok_or("peer landlord")?;
            assert_eq!(peer_lv.id, exp_p_id);
            assert_eq!(peer_lv.preferred_channel.target, exp_p_pref);
            assert_eq!(peer_lv.inherited, exp_p_inh);
            assert_eq!(
                peer_lv.source_seat,
                if !exp_p_inh {
                    Some(peer.seat.clone())
                } else {
                    None
                }
            );
            if peer.can_message {
                assert_eq!(peer.channels, expected_seat_channels(&peer.seat));
                assert!(peer.preferred_channel.is_some());
            } else {
                assert!(peer.channels.is_empty());
                assert!(peer.preferred_channel.is_none());
            }
        }
        let obs_mask = pulse_core::visibility::effective_observe_mask(&compiled.graph, c)
            .map_err(AppError::from)?;
        let msg_mask = pulse_core::routing::effective_message_mask(&compiled.graph, c)
            .map_err(AppError::from)?;
        // message => observe unconditionally
        assert_eq!(msg_mask & !obs_mask, 0);

        for t in 0..64u8 {
            pairs_checked += 1;
            let t_usize = usize::from(t);
            let t_seat = &compiled.seats[t_usize];
            let expected_obs = c == t || explicit_obs[c_usize][t_usize];
            let expected_msg =
                c != t && explicit_obs[c_usize][t_usize] && explicit_msg[c_usize][t_usize];

            let actual_obs = pulse_core::visibility::can_observe(&compiled.graph, c, t)
                .map_err(AppError::from)?;
            assert_eq!(actual_obs, expected_obs);

            let full_route = pulse_core::routing::check_route(&compiled.graph, c, t);
            let local_target = if c_seat.class == SeatClass::Guest
                && c_seat.gateway_target.as_deref() == Some(t_seat.id.as_str())
            {
                c_seat.gateway_alias.as_deref().ok_or("guest alias")?
            } else {
                t_seat.id.as_str()
            };
            let local_route = route_from_view(c_view, local_target);
            let local_ll = landlord_from_view(c_view, local_target);

            // Exhaustive landlord query oracle across all 4,096 pairs (including observe-only & self!)
            if c == t {
                let ll_out = local_ll?;
                assert_eq!(&ll_out.landlord, caller_lv);
            } else if !expected_obs || c_seat.class == SeatClass::Guest {
                assert_eq!(local_ll.err(), Some(AppError::AccessDenied));
            } else {
                let ll_out = local_ll?;
                let (exp_t_id, exp_t_pref, exp_t_inh) = expected_effective_landlord(&t_seat.id)?;
                assert_eq!(ll_out.landlord.id, exp_t_id);
                assert_eq!(ll_out.landlord.preferred_channel.target, exp_t_pref);
                assert_eq!(ll_out.landlord.inherited, exp_t_inh);
                assert_eq!(
                    ll_out.landlord.source_seat,
                    if !exp_t_inh {
                        Some(t_seat.id.clone())
                    } else {
                        None
                    }
                );
            }

            if !expected_obs || c == t {
                assert_eq!(full_route.err(), Some(pulse_core::CoreError::AccessDenied));
                assert_eq!(local_route.err(), Some(AppError::AccessDenied));
            } else if !expected_msg {
                assert_eq!(full_route.err(), Some(pulse_core::CoreError::RouteDenied));
                assert_eq!(local_route.err(), Some(AppError::RouteDenied));
            } else {
                let dec = full_route.map_err(AppError::from)?;
                let loc = local_route?;
                assert_eq!(WireRouteMode::from(dec.mode), loc.mode);
                if c_seat.class == SeatClass::Guest {
                    assert_eq!(loc.mode, WireRouteMode::GatewayOnly);
                    assert!(loc.landlord.is_none());
                    let expected_gw: Vec<ChannelEndpoint> = gateways
                        .iter()
                        .find(|gw| gw.guest == c_seat.id)
                        .map(|gw| {
                            gw.channels
                                .iter()
                                .map(|ep| ChannelEndpoint {
                                    kind: ep.kind,
                                    target: ep.target.clone(),
                                    preferred: ep.preferred,
                                })
                                .collect()
                        })
                        .ok_or("missing guest gateway binding")?;
                    assert_eq!(loc.channels, expected_gw);
                } else {
                    let (exp_t_id, exp_t_pref, exp_t_inh) =
                        expected_effective_landlord(&t_seat.id)?;
                    let route_lv = loc.landlord.as_ref().ok_or("route landlord")?;
                    assert_eq!(route_lv.id, exp_t_id);
                    assert_eq!(route_lv.preferred_channel.target, exp_t_pref);
                    assert_eq!(route_lv.inherited, exp_t_inh);
                    assert_eq!(
                        route_lv.source_seat,
                        if !exp_t_inh {
                            Some(t_seat.id.clone())
                        } else {
                            None
                        }
                    );
                    assert_eq!(loc.channels, expected_seat_channels(&t_seat.id));
                }
            }
        }
    }
    assert_eq!(pairs_checked, 4_096);

    // Unbound cooperative fallback withholding + cooperative shared-card & transitive checks:
    // Remove PrincipalBinding from seat-01 (now cooperative in contour-0; seat-01 has owner-lead-odd
    // shared with restricted workers supervised by seat-01, while seat-00 has owner-alice shared with
    // restricted isolated leads/gateways).
    // 1. Without cooperative_shared = true on shared landlords -> MUST refuse PolicyInvalid!
    let mut coop_pol = policy.clone();
    coop_pol.principals.retain(|p| p.seat != "seat-01");
    coop_pol
        .contours
        .entry("contour-0".to_string())
        .or_default()
        .push("seat-01".to_string());
    coop_pol.grants.push(GrantEntry {
        from: "seat-01".to_string(),
        to: "seat-25".to_string(),
        observe: true,
        message: true,
    });
    assert_eq!(
        build_compiled_policy(&topo, &coop_pol).err(),
        Some(AppError::PolicyInvalid)
    );

    // 2. Setting cooperative_shared = true on shared cards allows compilation while withholding restricted seat-25!
    coop_pol
        .landlords
        .get_mut("owner-alice")
        .ok_or("owner-alice")?
        .cooperative_shared = true;
    coop_pol
        .landlords
        .get_mut("owner-lead-odd")
        .ok_or("owner-lead-odd")?
        .cooperative_shared = true;
    let coop_compiled = build_compiled_policy(&topo, &coop_pol)?;
    let s01_view = coop_compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-01")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing seat-01 view")?;
    assert_eq!(s01_view.caller.trust_boundary, "same_uid_cooperative");
    assert!(!s01_view.peers.iter().any(|p| p.seat == "seat-25"));
    assert_eq!(
        route_from_view(s01_view, "seat-25").err(),
        Some(AppError::AccessDenied)
    );

    // 3. Cooperative transitive inheritance refusal + free-text substring exclusion!
    // `seat-op-peer` (Operator, non-cooperative, same contour-core, non-isolated) is visible
    // to `seat-coop` (`SameUidLead`, contour-core) and supervised by restricted `seat-mid-iso`
    // (`IsolatedWorker`, contour-restricted). Walking `seat-op-peer -> seat-mid-iso -> seat-root`
    // traverses restricted `seat-mid-iso` -> MUST refuse `PolicyInvalid`!
    let coop_chain_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![
            TopologySeat {
                id: "seat-root".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-mid-iso".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-coop".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-op-peer".to_string(),
                supervisor: Some("seat-mid-iso".to_string()),
                class: SeatClass::Operator,
            },
        ],
    };
    let mut cc_contours = BTreeMap::new();
    cc_contours.insert(
        "contour-core".to_string(),
        vec![
            "seat-root".to_string(),
            "seat-coop".to_string(),
            "seat-op-peer".to_string(),
        ],
    );
    cc_contours.insert(
        "contour-restricted".to_string(),
        vec!["seat-mid-iso".to_string()],
    );
    let mut cc_landlords = default_internal_landlords(true);
    cc_landlords.insert(
        "owner-restricted".to_string(),
        LandlordCardInput {
            display_name: "Restricted Owner".to_string(),
            role: Some("Security Lead".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "sec-restricted@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut cc_seat_ll = BTreeMap::new();
    cc_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    // Transitive inheritance: seat-op-peer (visible to seat-coop) inherits through restricted seat-mid-iso -> MUST refuse PolicyInvalid!
    let cc_transitive_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: cc_contours.clone(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: cc_landlords.clone(),
        seat_landlords: cc_seat_ll.clone(),
        grants: vec![
            GrantEntry {
                from: "seat-mid-iso".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-coop".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-coop".to_string(),
                to: "seat-op-peer".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-op-peer".to_string(),
                to: "seat-mid-iso".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![],
        principals: vec![
            PrincipalBinding {
                uid: 8001,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 8002,
                seat: "seat-mid-iso".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 8003,
                seat: "seat-coop".to_string(),
                execution_class: ExecutionClass::SameUidLead,
            },
        ],
        reinstatements: vec![],
    };
    assert_eq!(
        build_compiled_policy(&coop_chain_topo, &cc_transitive_pol).err(),
        Some(AppError::PolicyInvalid)
    );

    // Free-text substring exclusion: even when seat-op-peer has direct landlord & seat-mid-iso
    // has distinct `owner-restricted`, leaking `sec-restricted@example.invalid` in `owner-alice`'s
    // note field MUST refuse PolicyInvalid!
    let mut cc_freetext_pol = cc_transitive_pol;
    cc_freetext_pol
        .seat_landlords
        .insert("seat-mid-iso".to_string(), "owner-restricted".to_string());
    cc_freetext_pol
        .seat_landlords
        .insert("seat-op-peer".to_string(), "owner-alice".to_string());
    // Without leak, it succeeds cleanly:
    assert!(build_compiled_policy(&coop_chain_topo, &cc_freetext_pol).is_ok());
    // With free-text leak of restricted landlord's email inside owner-alice's note, it refuses PolicyInvalid:
    cc_freetext_pol
        .landlords
        .get_mut("owner-alice")
        .ok_or("owner-alice")?
        .channels
        .push(LandlordChannelInput {
            kind: LandlordChannelKind::Note,
            target: "Backup is sec-restricted@example.invalid".to_string(),
            preferred: false,
        });
    assert_eq!(
        build_compiled_policy(&coop_chain_topo, &cc_freetext_pol).err(),
        Some(AppError::PolicyInvalid)
    );
    // Exhaustive 64-target differential check for unbound cooperative fallback seat-01
    let s01_idx = *coop_compiled.seat_index.get("seat-01").ok_or("seat-01 idx")?;
    for target_seat in &coop_compiled.seats {
        let full = pulse_core::routing::check_route(&coop_compiled.graph, s01_idx, target_seat.index);
        let local = route_from_view(s01_view, &target_seat.id);
        match (full, local) {
            (Ok(f), Ok(l)) => {
                assert_eq!(WireRouteMode::from(f.mode), l.mode);
                assert_eq!(l.channels, expected_seat_channels(&target_seat.id));
            }
            (Err(pulse_core::CoreError::AccessDenied), Err(AppError::AccessDenied))
            | (Err(pulse_core::CoreError::RouteDenied), Err(AppError::RouteDenied)) => {}
            (other_f, other_l) => {
                return Err(format!(
                    "unbound cooperative differential mismatch on {}: full={other_f:?} local={other_l:?}",
                    target_seat.id
                )
                .into());
            }
        }
    }

    // Negative core invariant refusals: self-supervision, cycle, message without observe,
    // guest supervising another seat, and unauthorized supervisor.
    let (base_topo, base_pol) = normative_spec001_fixtures();

    let mut self_sup_topo = base_topo.clone();
    self_sup_topo.seats[0].supervisor = Some("seat-root".to_string());
    assert_eq!(
        build_compiled_policy(&self_sup_topo, &base_pol).err(),
        Some(AppError::SelfSupervision)
    );

    let mut cycle_topo = base_topo.clone();
    cycle_topo.seats[0].supervisor = Some("seat-alpha".to_string());
    assert_eq!(
        build_compiled_policy(&cycle_topo, &base_pol).err(),
        Some(AppError::SupervisionCycle)
    );

    let mut msg_no_obs = base_pol.clone();
    msg_no_obs.grants.push(GrantEntry {
        from: "seat-root".to_string(),
        to: "seat-alpha".to_string(),
        observe: false,
        message: true,
    });
    assert_eq!(
        build_compiled_policy(&base_topo, &msg_no_obs).err(),
        Some(AppError::MessageWithoutObserve)
    );

    let mut guest_sup_topo = base_topo.clone();
    guest_sup_topo.seats[1].supervisor = Some("seat-guest".to_string());
    assert_eq!(
        build_compiled_policy(&guest_sup_topo, &base_pol).err(),
        Some(AppError::GuestDirectGrantForbidden)
    );

    let mut missing_sup_grant = base_pol.clone();
    missing_sup_grant
        .grants
        .retain(|g| !(g.from == "seat-alpha" && g.to == "seat-root"));
    assert_eq!(
        build_compiled_policy(&base_topo, &missing_sup_grant).err(),
        Some(AppError::SupervisorNotAuthorized)
    );

    // Max-density 64-seat compact v3 publish / readback / reconcile / emergency-revoke under 262144 B:
    // 64B seat IDs, 8 domains, 8 tools, 4 seat channels, max-width landlord card (64B ID/name/role + 4 contacts)
    let scratch_dense = ScratchDir::new("pol003-maxdense")?;
    let max_id = |i: usize| format!("s{i:02}-{}", "a".repeat(60));
    let d_root = max_id(0);
    let d_lead = max_id(1);
    let mut d_seats = Vec::with_capacity(64);
    let mut d_grants = Vec::new();
    let mut d_domains = BTreeMap::new();
    let mut d_tools = BTreeMap::new();
    let mut d_channels = BTreeMap::new();
    let dom8: Vec<String> = (0..8).map(|k| format!("dom-{k:02}-{}", "d".repeat(57))).collect();
    let tool8: Vec<String> = (0..8).map(|k| format!("tol-{k:02}-{}", "t".repeat(57))).collect();
    for i in 0..64usize {
        let id = max_id(i);
        d_domains.insert(id.clone(), dom8.clone());
        d_tools.insert(id.clone(), tool8.clone());
        d_channels.insert(
            id.clone(),
            vec![
                ChannelEndpointInput {
                    kind: ChannelKind::CuratorHost,
                    target: id.clone(),
                    preferred: true,
                },
                ChannelEndpointInput {
                    kind: ChannelKind::Matrix,
                    target: format!("@s{i:02}-{}:fleet.example", "m".repeat(50)),
                    preferred: false,
                },
                ChannelEndpointInput {
                    kind: ChannelKind::Matrix,
                    target: format!("!r{i:02}-{}:fleet.example", "r".repeat(50)),
                    preferred: false,
                },
                ChannelEndpointInput {
                    kind: ChannelKind::Matrix,
                    target: format!("!b{i:02}-{}:fleet.example:8448", "b".repeat(45)),
                    preferred: false,
                },
            ],
        );
        d_seats.push(TopologySeat {
            id: id.clone(),
            supervisor: if i == 0 { None } else { Some(d_root.clone()) },
            class: if i == 0 {
                SeatClass::Operator
            } else if i == 1 {
                SeatClass::Lead
            } else {
                SeatClass::Worker
            },
        });
        if i >= 1 {
            d_grants.push(GrantEntry {
                from: id.clone(),
                to: d_root.clone(),
                observe: true,
                message: true,
            });
        }
        if i >= 2 {
            d_grants.push(GrantEntry {
                from: d_lead.clone(),
                to: id,
                observe: true,
                message: true,
            });
        }
    }
    let d_ll_id = format!("owner-{}", "z".repeat(58));
    let mut d_landlords = BTreeMap::new();
    d_landlords.insert(
        d_ll_id.clone(),
        LandlordCardInput {
            display_name: format!("Alice Operator {}", "x".repeat(49)),
            role: Some(format!("Fleet Accountability Lead {}", "r".repeat(38))),
            cooperative_shared: false,
            channels: vec![
                LandlordChannelInput {
                    kind: LandlordChannelKind::Matrix,
                    target: format!("@alice-{}:{}.example", "h".repeat(56), "d".repeat(56)),
                    preferred: true,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Email,
                    target: format!("alice-{}@{}.example", "e".repeat(40), "m".repeat(50)),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Phone,
                    target: "+15550100100".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Note,
                    target: format!("On-call {}", "n".repeat(120)),
                    preferred: false,
                },
            ],
        },
    );
    let mut d_seat_ll = BTreeMap::new();
    d_seat_ll.insert(d_root, d_ll_id);
    let d_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: d_seats,
    };
    let d_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: d_domains,
        tools: d_tools,
        channels: d_channels,
        landlords: d_landlords,
        seat_landlords: d_seat_ll,
        grants: d_grants,
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    let d_topo_path = scratch_dense.path().join("topo-max.json");
    let d_pol_path = scratch_dense.path().join("pol-max.toml");
    let d_store_path = scratch_dense.path().join("store-max");
    write_mode(&d_topo_path, &serde_json::to_vec(&d_topo)?, 0o600)?;
    write_mode(&d_pol_path, toml::to_string(&d_pol)?.as_bytes(), 0o600)?;
    compile_store(&d_topo_path, &d_pol_path, &d_store_path)?;
    let lead_view_path = d_store_path.join(format!("principals/{d_lead}/view.json"));
    let lead_bytes = fs::read(&lead_view_path)?;
    assert!(
        lead_bytes.len() <= MAX_POLICY_FILE_BYTES,
        "max-density 64-seat compact v3 view exceeded 256 KiB: {} bytes",
        lead_bytes.len()
    );
    assert!(!lead_bytes.contains(&b'\n'));
    let lead_readback = load_and_verify_view(&lead_view_path)?;
    assert_eq!(lead_readback.visible_peer_count, 62);
    assert_eq!(lead_readback.guide_block.len(), 798);
    reconcile_store(&d_store_path)?;
    revoke_seat(&d_store_path, &max_id(63))?;
    let lead_after_rev = load_and_verify_view(&lead_view_path)?;
    assert_eq!(lead_after_rev.visible_peer_count, 61);

    Ok(())
}

#[test]
fn cp_pol_004_atomic_generation_publish_and_reindexed_noninterference()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("pol004")?;
    let store_path = scratch.path().join("store");
    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");

    // Generation 1: opposite-side gateway naming (`seat-a-gw < seat-guest < seat-z-gw`),
    // observe-only peer `seat-obs` for `seat-alpha`, AND a 4-hop chain `seat-c -> seat-s -> seat-h -> seat-root`
    // verifying 1-hop provenance noninterference when hidden intermediate `seat-h` toggles direct landlord!
    let topo1 = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![
            TopologySeat {
                id: "seat-root".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-a-gw".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Gateway,
            },
            TopologySeat {
                id: "seat-alpha".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-h".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-s".to_string(),
                supervisor: Some("seat-h".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-c".to_string(),
                supervisor: Some("seat-s".to_string()),
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-guest".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Guest,
            },
            TopologySeat {
                id: "seat-obs".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-rev".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };

    let mut contours1 = BTreeMap::new();
    contours1.insert(
        "contour-core".to_string(),
        vec![
            "seat-root".to_string(),
            "seat-a-gw".to_string(),
            "seat-alpha".to_string(),
            "seat-h".to_string(),
            "seat-s".to_string(),
            "seat-c".to_string(),
            "seat-obs".to_string(),
            "seat-rev".to_string(),
        ],
    );
    contours1.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);
    let mut channels1 = BTreeMap::new();
    channels1.insert(
        "seat-root".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-root".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@root-ops:fleet.example".to_string(),
                preferred: false,
            },
        ],
    );
    channels1.insert(
        "seat-a-gw".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@gw-internal-a:private.example".to_string(),
            preferred: true,
        }],
    );
    channels1.insert(
        "seat-obs".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@obs-v1:private.example".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-obs".to_string(),
                preferred: false,
            },
        ],
    );
    channels1.insert(
        "seat-rev".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@rev-v1:private.example".to_string(),
            preferred: true,
        }],
    );
    let mut landlords1 = default_landlords_with_guest(false);
    landlords1.insert(
        "gw-owner-a".to_string(),
        LandlordCardInput {
            display_name: "Gateway Owner A".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "gw-owner-a@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut seat_landlords1 = BTreeMap::new();
    seat_landlords1.insert("seat-root".to_string(), "owner-alice".to_string());
    seat_landlords1.insert("seat-a-gw".to_string(), "gw-owner-a".to_string());
    seat_landlords1.insert("seat-guest".to_string(), "client-bob".to_string());
    let public_gw_channels = vec![ChannelEndpointInput {
        kind: ChannelKind::Matrix,
        target: "!public-lobby:gateway.example".to_string(),
        preferred: true,
    }];
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec!["seat-rev".to_string()],
        contours: contours1,
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: channels1,
        landlords: landlords1,
        seat_landlords: seat_landlords1,
        grants: vec![
            GrantEntry {
                from: "seat-a-gw".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-alpha".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-alpha".to_string(),
                to: "seat-obs".to_string(),
                observe: true,
                message: false,
            },
            GrantEntry {
                from: "seat-h".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-s".to_string(),
                to: "seat-h".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-c".to_string(),
                to: "seat-s".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-obs".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-guest".to_string(),
                to: "seat-a-gw".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![GatewayBinding {
            guest: "seat-guest".to_string(),
            gateway: "seat-a-gw".to_string(),
            alias: "gw-public".to_string(),
            channels: public_gw_channels.clone(),
        }],
        principals: vec![
            PrincipalBinding {
                uid: 501,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 502,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 503,
                seat: "seat-a-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 504,
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
            PrincipalBinding {
                uid: 505,
                seat: "seat-obs".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 506,
                seat: "seat-h".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 507,
                seat: "seat-s".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 508,
                seat: "seat-c".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
        ],
        reinstatements: vec![],
    };
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;

    let s1 = compile_store(&topo1_path, &pol1_path, &store_path)?;
    assert_eq!(s1.active_generation, 1);

    let alpha_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-alpha.json"))?;
    let alpha_prin1 = fs::read(store_path.join("principals/seat-alpha/view.json"))?;
    let c_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-c.json"))?;
    let c_prin1 = fs::read(store_path.join("principals/seat-c/view.json"))?;
    let guest_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-guest.json"))?;
    let guest_prin1 = fs::read(store_path.join("principals/seat-guest/view.json"))?;
    let c_view1 = load_and_verify_view(&store_path.join("principals/seat-c/view.json"))?;
    assert!(c_view1.landlord.as_ref().is_some_and(|l| l.inherited && l.source_seat.is_none()));
    assert!(
        c_view1
            .supervisor_landlord
            .as_ref()
            .is_some_and(|l| l.inherited && l.source_seat.is_none())
    );

    // Generation 2: insert hidden seats BEFORE and AFTER seat-alpha (shifting indices!),
    // toggle hidden intermediate `seat-h` direct assignment to `owner-alice` (preserving effective
    // landlord on `seat-s` and `seat-c` — 1-hop `source_seat` MUST stay `None`!), add an unused
    // landlord card `[landlords.unused-zed]`, mutate hidden seat channels AND observe-only peer
    // `seat-obs` channels + preferred index, bump `policy_generation` to 2, and rebind `seat-guest`
    // from `seat-a-gw` (< seat-guest, `gw-owner-a`) to opposite-side `seat-z-gw` (> seat-guest,
    // `gw-owner-z`) under the IDENTICAL public alias `"gw-public"` and public Matrix channel!
    let mut topo2 = topo1.clone();
    topo2.generation = 2;
    topo2.seats.push(TopologySeat {
        id: "seat-00-hidden".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    topo2.seats.push(TopologySeat {
        id: "seat-z-gw".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Gateway,
    });
    topo2.seats.push(TopologySeat {
        id: "seat-zz-hidden".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });

    let mut pol2 = pol1.clone();
    pol2.policy_generation = 2;
    pol2.contours
        .entry("contour-core".to_string())
        .or_default()
        .extend([
            "seat-00-hidden".to_string(),
            "seat-z-gw".to_string(),
            "seat-zz-hidden".to_string(),
        ]);
    // Hidden intermediate `seat-h` toggled to direct `owner-alice`!
    pol2.seat_landlords
        .insert("seat-h".to_string(), "owner-alice".to_string());
    // Distinct internal gateway landlord on opposite-side `seat-z-gw` + unused landlord card!
    pol2.landlords.insert(
        "gw-owner-z".to_string(),
        LandlordCardInput {
            display_name: "Gateway Owner Z".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "gw-owner-z@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    pol2.landlords.insert(
        "unused-zed".to_string(),
        LandlordCardInput {
            display_name: "Unused Landlord".to_string(),
            role: Some("Standby".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Phone,
                target: "+15550100999".to_string(),
                preferred: true,
            }],
        },
    );
    pol2.seat_landlords
        .insert("seat-z-gw".to_string(), "gw-owner-z".to_string());
    pol2.channels.insert(
        "seat-00-hidden".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@hidden-before:private.example".to_string(),
            preferred: true,
        }],
    );
    pol2.channels.insert(
        "seat-z-gw".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@gw-internal-z:private.example".to_string(),
            preferred: true,
        }],
    );
    pol2.channels.insert(
        "seat-zz-hidden".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@hidden-after:private.example".to_string(),
            preferred: true,
        }],
    );
    // Mutate observe-only peer `seat-obs` channels AND preferred index, plus revoked `seat-rev`!
    pol2.channels.insert(
        "seat-obs".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@obs-v2-mutated:private.example".to_string(),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-obs".to_string(),
                preferred: true,
            },
        ],
    );
    pol2.channels.insert(
        "seat-rev".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@rev-v2-mutated:private.example".to_string(),
            preferred: true,
        }],
    );
    pol2.grants
        .retain(|g| !(g.from == "seat-guest" && g.to == "seat-a-gw"));
    pol2.grants.push(GrantEntry {
        from: "seat-00-hidden".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-z-gw".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-zz-hidden".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-guest".to_string(),
        to: "seat-z-gw".to_string(),
        observe: true,
        message: true,
    });
    pol2.gateways = vec![GatewayBinding {
        guest: "seat-guest".to_string(),
        gateway: "seat-z-gw".to_string(),
        alias: "gw-public".to_string(),
        channels: public_gw_channels,
    }];
    pol2.principals.push(PrincipalBinding {
        uid: 509,
        seat: "seat-z-gw".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });
    pol2.principals.push(PrincipalBinding {
        uid: 510,
        seat: "seat-00-hidden".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });
    pol2.principals.push(PrincipalBinding {
        uid: 511,
        seat: "seat-zz-hidden".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });

    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec_pretty(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;

    let c2_idx = build_compiled_policy(&topo2, &pol2)?;
    assert!(c2_idx.seat_index["seat-a-gw"] < c2_idx.seat_index["seat-guest"]);
    assert!(c2_idx.seat_index["seat-guest"] < c2_idx.seat_index["seat-z-gw"]);

    let s2 = compile_store(&topo2_path, &pol2_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);

    let alpha_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-alpha.json"))?;
    let alpha_prin2 = fs::read(store_path.join("principals/seat-alpha/view.json"))?;
    let c_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-c.json"))?;
    let c_prin2 = fs::read(store_path.join("principals/seat-c/view.json"))?;
    let guest_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-guest.json"))?;
    let guest_prin2 = fs::read(store_path.join("principals/seat-guest/view.json"))?;

    // Strong end-to-end byte-for-byte noninterference across re-indexing, gen bump,
    // hidden intermediate landlord toggle, unused landlord edit, observe-only channel/preferred
    // mutation, and opposite-side gateway rebinding!
    assert_eq!(alpha_gen1, alpha_gen2);
    assert_eq!(alpha_prin1, alpha_prin2);
    assert_eq!(c_gen1, c_gen2);
    assert_eq!(c_prin1, c_prin2);
    assert_eq!(guest_gen1, guest_gen2);
    assert_eq!(guest_prin1, guest_prin2);

    // Failed compile (supervision cycle) leaves current.json untouched and zero .tmp leftovers
    let mut bad_topo = topo2.clone();
    bad_topo.seats[0].supervisor = Some("seat-alpha".to_string());
    let mut bad_pol = pol2.clone();
    bad_pol.policy_generation = 3;
    let bad_topo_path = scratch.path().join("bad-topo.json");
    let bad_pol_path = scratch.path().join("bad-pol.toml");
    write_mode(&bad_topo_path, &serde_json::to_vec(&bad_topo)?, 0o600)?;
    write_mode(&bad_pol_path, toml::to_string(&bad_pol)?.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&bad_topo_path, &bad_pol_path, &store_path).err(),
        Some(AppError::SupervisionCycle)
    );

    let cur: StoreCurrent = serde_json::from_slice(&fs::read(store_path.join("current.json"))?)?;
    assert_eq!(cur.schema, SCHEMA_STORE_CURRENT);
    assert_eq!(cur.active_generation, 2);
    for entry in fs::read_dir(store_path.join("generations"))? {
        let name = entry?.file_name();
        assert!(!name.to_string_lossy().contains(".tmp."));
    }
    // Pre-commit failure MUST leave zero `.view.pending` markers and keep Mode B views readable
    for seat_id in ["seat-root", "seat-alpha", "seat-guest"] {
        assert!(!store_path.join(format!("principals/{seat_id}/.view.pending")).exists());
        assert!(load_and_verify_view(&store_path.join(format!("principals/{seat_id}/view.json"))).is_ok());
    }

    // Generation rollback and replay refused
    assert_eq!(
        compile_store(&topo2_path, &pol2_path, &store_path).err(),
        Some(AppError::GenerationRollback)
    );
    assert_eq!(
        compile_store(&topo1_path, &pol1_path, &store_path).err(),
        Some(AppError::GenerationRollback)
    );

    Ok(())
}

#[test]
fn cp_pol_005_immediate_revocation_tombstone_and_rollback_refusal()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("pol005")?;
    let store_path = scratch.path().join("store");

    let topo1 = TopologyExport {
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
                supervisor: Some("seat-alpha".to_string()),
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-peer".to_string(),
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
    let mut channels1 = BTreeMap::new();
    channels1.insert(
        "seat-alpha".to_string(),
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: "seat-alpha".to_string(),
                preferred: true,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "@alpha-ops:fleet.example".to_string(),
                preferred: false,
            },
        ],
    );
    channels1.insert(
        "seat-peer".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "!peer-room:fleet.example".to_string(),
            preferred: true,
        }],
    );
    let mut landlords1 = default_landlords_with_guest(false);
    landlords1.insert(
        "owner-lead".to_string(),
        LandlordCardInput {
            display_name: "Lead Owner".to_string(),
            role: Some("Team Lead".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "lead-owner@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut seat_landlords1 = BTreeMap::new();
    seat_landlords1.insert("seat-root".to_string(), "owner-alice".to_string());
    seat_landlords1.insert("seat-alpha".to_string(), "owner-lead".to_string());
    seat_landlords1.insert("seat-guest".to_string(), "client-bob".to_string());
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: channels1,
        landlords: landlords1,
        seat_landlords: seat_landlords1,
        grants: vec![
            GrantEntry {
                from: "seat-alpha".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-beta".to_string(),
                to: "seat-alpha".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-beta".to_string(),
                to: "seat-peer".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-peer".to_string(),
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
            channels: vec![ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: "!public-lobby:gateway.example".to_string(),
                preferred: true,
            }],
        }],
        principals: vec![
            PrincipalBinding {
                uid: 6101,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 6102,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 6103,
                seat: "seat-beta".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 6104,
                seat: "seat-peer".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 6105,
                seat: "seat-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 6106,
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
        ],
        reinstatements: vec![],
    };

    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;

    // Before revocation: seat-beta has supervisor seat-alpha, supervisor_landlord = owner-lead,
    // and caller.landlord inherited from seat-alpha with source_seat == Some("seat-alpha").
    let beta_before = load_and_verify_view(&store_path.join("principals/seat-beta/view.json"))?;
    assert_eq!(
        beta_before
            .landlord
            .as_ref()
            .and_then(|l| l.source_seat.as_deref()),
        Some("seat-alpha")
    );
    assert!(beta_before.supervisor_landlord.is_some());
    assert!(beta_before.supervisor_preferred_channel.is_some());

    // 1. Revoke supervisor seat-alpha -> clears ALL FOUR supervisor fields (supervisor,
    //    supervisor_preferred_channel, supervisor_channels, supervisor_landlord), scrubs
    //    source_seat to None, AND retains seat-beta's surviving accountable landlord!
    let ledger = revoke_seat(&store_path, "seat-alpha")?;
    assert_eq!(ledger.revocation_epoch, 1);
    assert_eq!(ledger.revoked_seats, vec!["seat-alpha"]);
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::Revoked)
    );
    let beta_after_sup_rev =
        load_and_verify_view(&store_path.join("principals/seat-beta/view.json"))?;
    assert!(beta_after_sup_rev.supervisor.is_none());
    assert!(beta_after_sup_rev.supervisor_preferred_channel.is_none());
    assert!(beta_after_sup_rev.supervisor_channels.is_empty());
    assert!(beta_after_sup_rev.supervisor_landlord.is_none());
    let beta_surviving_ll = beta_after_sup_rev
        .landlord
        .as_ref()
        .ok_or("missing surviving landlord")?;
    assert_eq!(beta_surviving_ll.id, "owner-lead");
    assert!(beta_surviving_ll.inherited);
    assert!(beta_surviving_ll.source_seat.is_none());
    assert!(
        beta_after_sup_rev
            .guide_block
            .contains("Landlord    owner-lead (lead-owner@example.invalid)\n")
    );
    let beta_raw_after_sup =
        fs::read_to_string(store_path.join("principals/seat-beta/view.json"))?;
    assert!(!beta_raw_after_sup.contains("seat-alpha"));

    // 2. Independently revoke peer seat-peer -> removes seat-peer and its channels from seat-beta!
    let ledger2 = revoke_seat(&store_path, "seat-peer")?;
    assert_eq!(ledger2.revocation_epoch, 2);
    let beta_after_peer_rev =
        load_and_verify_view(&store_path.join("principals/seat-beta/view.json"))?;
    assert!(!beta_after_peer_rev.peers.iter().any(|p| p.seat == "seat-peer"));
    let beta_raw = fs::read_to_string(store_path.join("principals/seat-beta/view.json"))?;
    assert!(!beta_raw.contains("!peer-room:fleet.example"));

    // 3. Independently revoke gateway seat-gw -> clears gateway (and public gateway channels) on seat-guest!
    let ledger3 = revoke_seat(&store_path, "seat-gw")?;
    assert_eq!(ledger3.revocation_epoch, 3);
    let guest_after_gw_rev =
        load_and_verify_view(&store_path.join("principals/seat-guest/view.json"))?;
    assert!(guest_after_gw_rev.gateway.is_none());
    let guest_raw = fs::read_to_string(store_path.join("principals/seat-guest/view.json"))?;
    assert!(!guest_raw.contains("!public-lobby:gateway.example"));

    // Un-reparented replacement compile fails cleanly without undoing revocation:
    // (a) active guest referencing revoked gateway refuses GuestDirectGrantForbidden
    let mut bad_pol2_gw = pol1.clone();
    bad_pol2_gw.policy_generation = 2;
    bad_pol2_gw.revoked = vec![
        "seat-alpha".to_string(),
        "seat-gw".to_string(),
        "seat-peer".to_string(),
    ];
    let bad_pol2_gw_path = scratch.path().join("bad-pol2-gw.toml");
    write_mode(
        &bad_pol2_gw_path,
        toml::to_string(&bad_pol2_gw)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo1_path, &bad_pol2_gw_path, &store_path).err(),
        Some(AppError::GuestDirectGrantForbidden)
    );
    // (b) revoking guest too leaves active seat-beta pointing to revoked supervisor seat-alpha -> SupervisorNotAuthorized
    let mut bad_pol2 = bad_pol2_gw.clone();
    bad_pol2.revoked.push("seat-guest".to_string());
    let bad_pol2_path = scratch.path().join("bad-pol2.toml");
    write_mode(&bad_pol2_path, toml::to_string(&bad_pol2)?.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&topo1_path, &bad_pol2_path, &store_path).err(),
        Some(AppError::SupervisorNotAuthorized)
    );
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::Revoked)
    );

    // 4. Revocation continuity across recompilation:
    // Re-parent seat-beta -> seat-root and remove seat-alpha, seat-gw, seat-guest, keeping
    // seat-peer in topology. Omitting live revocation of seat-peer MUST refuse PolicyInvalid!
    let topo2 = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 2,
        seats: vec![
            TopologySeat {
                id: "seat-root".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-beta".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-peer".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };
    let mut pol2_seat_ll = BTreeMap::new();
    pol2_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    let pol2_omit = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: default_internal_landlords(false),
        seat_landlords: pol2_seat_ll,
        grants: vec![
            GrantEntry {
                from: "seat-beta".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-beta".to_string(),
                to: "seat-peer".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-peer".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    let topo2_path = scratch.path().join("topo2.json");
    let pol2_omit_path = scratch.path().join("pol2-omit.toml");
    write_mode(&topo2_path, &serde_json::to_vec(&topo2)?, 0o600)?;
    write_mode(
        &pol2_omit_path,
        toml::to_string(&pol2_omit)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo2_path, &pol2_omit_path, &store_path).err(),
        Some(AppError::PolicyInvalid)
    );

    // Wrong expected_revocation_epoch refused
    let mut pol2_wrong_epoch = pol2_omit.clone();
    pol2_wrong_epoch.reinstatements = vec![ReinstatementEntry {
        seat: "seat-peer".to_string(),
        expected_revocation_epoch: 1,
    }];
    let pol2_wrong_path = scratch.path().join("pol2-wrong.toml");
    write_mode(
        &pol2_wrong_path,
        toml::to_string(&pol2_wrong_epoch)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo2_path, &pol2_wrong_path, &store_path).err(),
        Some(AppError::PolicyInvalid)
    );

    // Exact live epoch (3) reinstatement of seat-peer succeeds, deletes removed seat-alpha dir,
    // advances epoch to 4, AND preserves absent revoked seats ["seat-alpha", "seat-gw"] in revocations.json!
    let mut pol2_ok = pol2_omit.clone();
    pol2_ok.reinstatements = vec![ReinstatementEntry {
        seat: "seat-peer".to_string(),
        expected_revocation_epoch: 3,
    }];
    let pol2_ok_path = scratch.path().join("pol2-ok.toml");
    write_mode(&pol2_ok_path, toml::to_string(&pol2_ok)?.as_bytes(), 0o600)?;
    let s2 = compile_store(&topo2_path, &pol2_ok_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);
    assert_eq!(s2.revoked_count, 2);
    assert!(!store_path.join("principals/seat-alpha/view.json").exists());
    assert!(load_and_verify_view(&store_path.join("principals/seat-peer/view.json")).is_ok());
    let ledger4: RevocationLedger =
        serde_json::from_slice(&fs::read(store_path.join("revocations.json"))?)?;
    assert_eq!(ledger4.revocation_epoch, 4);
    assert_eq!(ledger4.revoked_seats, vec!["seat-alpha", "seat-gw"]);

    // Re-adding previously dropped revoked seat-alpha in Gen 3 WITHOUT reinstatement (or with
    // stale epoch 3) MUST refuse PolicyInvalid! Reinstating seat-alpha with live epoch 4 succeeds
    // while keeping seat-gw revoked in revocations.json!
    let mut topo3 = topo2.clone();
    topo3.generation = 3;
    topo3.seats.push(TopologySeat {
        id: "seat-alpha".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Lead,
    });
    let topo3_path = scratch.path().join("topo3.json");
    write_mode(&topo3_path, &serde_json::to_vec(&topo3)?, 0o600)?;
    let mut pol3_readd_omit = pol2_omit.clone();
    pol3_readd_omit.policy_generation = 3;
    pol3_readd_omit.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    let pol3_readd_omit_path = scratch.path().join("pol3-readd-omit.toml");
    write_mode(
        &pol3_readd_omit_path,
        toml::to_string(&pol3_readd_omit)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo3_path, &pol3_readd_omit_path, &store_path).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut pol3_readd_stale = pol3_readd_omit.clone();
    pol3_readd_stale.reinstatements = vec![ReinstatementEntry {
        seat: "seat-alpha".to_string(),
        expected_revocation_epoch: 3,
    }];
    let pol3_readd_stale_path = scratch.path().join("pol3-readd-stale.toml");
    write_mode(
        &pol3_readd_stale_path,
        toml::to_string(&pol3_readd_stale)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo3_path, &pol3_readd_stale_path, &store_path).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut pol3_readd_ok = pol3_readd_omit.clone();
    pol3_readd_ok.reinstatements = vec![ReinstatementEntry {
        seat: "seat-alpha".to_string(),
        expected_revocation_epoch: 4,
    }];
    let pol3_readd_ok_path = scratch.path().join("pol3-readd-ok.toml");
    write_mode(
        &pol3_readd_ok_path,
        toml::to_string(&pol3_readd_ok)?.as_bytes(),
        0o600,
    )?;
    let s3 = compile_store(&topo3_path, &pol3_readd_ok_path, &store_path)?;
    assert_eq!(s3.active_generation, 3);
    assert_eq!(s3.revoked_count, 1);
    let ledger5_after_readd: RevocationLedger =
        serde_json::from_slice(&fs::read(store_path.join("revocations.json"))?)?;
    assert_eq!(ledger5_after_readd.revocation_epoch, 5);
    assert_eq!(ledger5_after_readd.revoked_seats, vec!["seat-gw"]);
    assert!(load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).is_ok());

    // Absent-seat reinstatement: reinstate previously dropped `seat-gw` while STILL absent from
    // topology using live epoch 5 (clears `seat-gw` from revocations.json -> epoch 6), while
    // attempting to reinstate an unknown never-revoked absent seat refuses `PolicyInvalid`!
    let mut pol4_unknown_absent = pol3_readd_omit.clone();
    pol4_unknown_absent.policy_generation = 4;
    pol4_unknown_absent.reinstatements = vec![ReinstatementEntry {
        seat: "seat-never-existed".to_string(),
        expected_revocation_epoch: 5,
    }];
    let pol4_unknown_path = scratch.path().join("pol4-unknown-absent.toml");
    write_mode(
        &pol4_unknown_path,
        toml::to_string(&pol4_unknown_absent)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo3_path, &pol4_unknown_path, &store_path).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut pol4_absent_ok = pol3_readd_omit.clone();
    pol4_absent_ok.policy_generation = 4;
    pol4_absent_ok.reinstatements = vec![ReinstatementEntry {
        seat: "seat-gw".to_string(),
        expected_revocation_epoch: 5,
    }];
    let pol4_absent_ok_path = scratch.path().join("pol4-absent-ok.toml");
    write_mode(
        &pol4_absent_ok_path,
        toml::to_string(&pol4_absent_ok)?.as_bytes(),
        0o600,
    )?;
    let s4_absent = compile_store(&topo3_path, &pol4_absent_ok_path, &store_path)?;
    assert_eq!(s4_absent.active_generation, 4);
    assert_eq!(s4_absent.revoked_count, 0);
    let ledger6_cleared: RevocationLedger =
        serde_json::from_slice(&fs::read(store_path.join("revocations.json"))?)?;
    assert_eq!(ledger6_cleared.revocation_epoch, 6);
    assert!(ledger6_cleared.revoked_seats.is_empty());

    // Revoke seat-peer a SECOND time (epoch advances from 6 to 7) -> reusing stale
    // reinstatement epochs 3, 4, 5, or 6 on Gen 5 MUST fail with PolicyInvalid!
    let ledger7 = revoke_seat(&store_path, "seat-peer")?;
    assert_eq!(ledger7.revocation_epoch, 7);
    for stale_epoch in [3u64, 4u64, 5u64, 6u64] {
        let mut pol5_stale = pol2_omit.clone();
        pol5_stale.policy_generation = 5;
        pol5_stale.reinstatements = vec![ReinstatementEntry {
            seat: "seat-peer".to_string(),
            expected_revocation_epoch: stale_epoch,
        }];
        let pol5_path = scratch.path().join(format!("pol5-stale-{stale_epoch}.toml"));
        write_mode(
            &pol5_path,
            toml::to_string(&pol5_stale)?.as_bytes(),
            0o600,
        )?;
        assert_eq!(
            compile_store(&topo2_path, &pol5_path, &store_path).err(),
            Some(AppError::PolicyInvalid)
        );
    }

    // Rollback to gen 1 refused
    assert_eq!(
        compile_store(&topo1_path, &pol1_path, &store_path).err(),
        Some(AppError::GenerationRollback)
    );

    // 5. Legacy `directory-view/v1` store reconciliation and emergency revocation:
    // Preserves `v1` format (zero channel fields!) AND reapplies cooperative withholding
    // on an unbound lead's pre-migration `v1` projection!
    let v1_store = scratch.path().join("legacy-v1-store");
    let v1_gen_seats = v1_store.join("generations/gen-00000001/seats");
    fs::create_dir_all(&v1_gen_seats)?;
    fs::set_permissions(&v1_store, fs::Permissions::from_mode(0o700))?;
    fs::set_permissions(
        v1_store.join("generations"),
        fs::Permissions::from_mode(0o700),
    )?;
    fs::set_permissions(
        v1_store.join("generations/gen-00000001"),
        fs::Permissions::from_mode(0o700),
    )?;
    fs::set_permissions(&v1_gen_seats, fs::Permissions::from_mode(0o700))?;

    let v1_meta = GenerationMeta {
        schema: SCHEMA_GENERATION_META.to_string(),
        policy_generation: 1,
        topology_generation: 1,
        seats: vec![
            MetaSeatRecord {
                id: "seat-lead".to_string(),
                index: 0,
                class: SeatClass::Lead,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-peer".to_string(),
                index: 1,
                class: SeatClass::Worker,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-restricted".to_string(),
                index: 2,
                class: SeatClass::Worker,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-restricted".to_string()],
            },
            MetaSeatRecord {
                id: "seat-root".to_string(),
                index: 3,
                class: SeatClass::Operator,
                supervisor: None,
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
        ],
        raw_observe_masks: vec![0b1110, 0b1000, 0b1000, 0],
        raw_message_masks: vec![0b1110, 0b1000, 0b1000, 0],
        principals: vec![
            PrincipalBinding {
                uid: 9101,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 9102,
                seat: "seat-restricted".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
        ],
    };
    let v1_lead_view = DirectoryViewV1 {
        schema: SCHEMA_DIRECTORY_VIEW_V1.to_string(),
        caller: CallerSummary {
            seat: "seat-lead".to_string(),
            class: SeatClass::Lead,
            trust_boundary: "same_uid_cooperative".to_string(),
            adversarial_isolation: false,
        },
        supervisor: Some("seat-root".to_string()),
        gateway: None,
        peers: vec![
            PeerEntryV1 {
                seat: "seat-peer".to_string(),
                domains: vec![],
                tools: vec![],
                can_message: true,
                readiness: Readiness::Unknown,
            },
            PeerEntryV1 {
                seat: "seat-restricted".to_string(),
                domains: vec![],
                tools: vec![],
                can_message: true,
                readiness: Readiness::Unknown,
            },
        ],
        visible_peer_count: 2,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-lead\nSupervisor  seat-root\nPeers       seat-peer, seat-restricted\n".to_string(),
    };
    let v1_peer_view = DirectoryViewV1 {
        schema: SCHEMA_DIRECTORY_VIEW_V1.to_string(),
        caller: CallerSummary {
            seat: "seat-peer".to_string(),
            class: SeatClass::Worker,
            trust_boundary: "same_uid_cooperative".to_string(),
            adversarial_isolation: false,
        },
        supervisor: Some("seat-root".to_string()),
        gateway: None,
        peers: vec![],
        visible_peer_count: 0,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-peer\nSupervisor  seat-root\n".to_string(),
    };
    let v1_restricted_view = DirectoryViewV1 {
        schema: SCHEMA_DIRECTORY_VIEW_V1.to_string(),
        caller: CallerSummary {
            seat: "seat-restricted".to_string(),
            class: SeatClass::Worker,
            trust_boundary: "os_uid_isolated".to_string(),
            adversarial_isolation: true,
        },
        supervisor: Some("seat-root".to_string()),
        gateway: None,
        peers: vec![],
        visible_peer_count: 0,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-restricted\nSupervisor  seat-root\n".to_string(),
    };
    let v1_root_view = DirectoryViewV1 {
        schema: SCHEMA_DIRECTORY_VIEW_V1.to_string(),
        caller: CallerSummary {
            seat: "seat-root".to_string(),
            class: SeatClass::Operator,
            trust_boundary: "owner_admin".to_string(),
            adversarial_isolation: false,
        },
        supervisor: None,
        gateway: None,
        peers: vec![],
        visible_peer_count: 0,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-root\n".to_string(),
    };

    write_mode(
        &v1_gen_seats.join("seat-lead.json"),
        &serde_json::to_vec_pretty(&v1_lead_view)?,
        0o600,
    )?;
    write_mode(
        &v1_gen_seats.join("seat-peer.json"),
        &serde_json::to_vec_pretty(&v1_peer_view)?,
        0o600,
    )?;
    write_mode(
        &v1_gen_seats.join("seat-restricted.json"),
        &serde_json::to_vec_pretty(&v1_restricted_view)?,
        0o600,
    )?;
    write_mode(
        &v1_gen_seats.join("seat-root.json"),
        &serde_json::to_vec_pretty(&v1_root_view)?,
        0o600,
    )?;
    write_mode(
        &v1_store.join("generations/gen-00000001/meta.json"),
        &serde_json::to_vec(&v1_meta)?,
        0o600,
    )?;
    let v1_rev = RevocationLedger {
        schema: SCHEMA_REVOCATIONS.to_string(),
        revocation_epoch: 0,
        revoked_seats: vec![],
    };
    write_mode(
        &v1_store.join("generations/gen-00000001/revocations.json"),
        &serde_json::to_vec_pretty(&v1_rev)?,
        0o600,
    )?;
    write_mode(
        &v1_store.join("revocations.json"),
        &serde_json::to_vec_pretty(&v1_rev)?,
        0o600,
    )?;
    let v1_cur = StoreCurrent {
        schema: SCHEMA_STORE_CURRENT.to_string(),
        active_generation: 1,
        generation_dir: "gen-00000001".to_string(),
    };
    write_mode(
        &v1_store.join("current.json"),
        &serde_json::to_vec_pretty(&v1_cur)?,
        0o600,
    )?;

    // Reconcile on legacy v1 store: preserves v1 schema (zero channel fields!) AND strips
    // restricted cross-contour/isolated seat-restricted from unbound lead's regenerated export!
    reconcile_store(&v1_store)?;
    let v1_lead_raw = fs::read_to_string(v1_store.join("principals/seat-lead/view.json"))?;
    assert!(v1_lead_raw.contains("\"directory-view/v1\""));
    assert!(!v1_lead_raw.contains("channels"));
    assert!(!v1_lead_raw.contains("seat-restricted"));
    let v1_lead_loaded = load_and_verify_view(&v1_store.join("principals/seat-lead/view.json"))?;
    assert_eq!(v1_lead_loaded.schema, SCHEMA_DIRECTORY_VIEW_V1);
    assert_eq!(v1_lead_loaded.peers.len(), 1);
    assert_eq!(v1_lead_loaded.peers[0].seat, "seat-peer");

    // Emergency revoke on legacy v1 store: writes tombstone for seat-peer, keeps v1 format on seat-lead!
    revoke_seat(&v1_store, "seat-peer")?;
    assert_eq!(
        load_and_verify_view(&v1_store.join("principals/seat-peer/view.json")).err(),
        Some(AppError::Revoked)
    );
    let v1_lead_raw2 = fs::read_to_string(v1_store.join("principals/seat-lead/view.json"))?;
    assert!(v1_lead_raw2.contains("\"directory-view/v1\""));
    assert!(!v1_lead_raw2.contains("channels"));
    assert!(!v1_lead_raw2.contains("seat-peer"));
    assert!(!v1_lead_raw2.contains("seat-restricted"));
    let v1_lead_loaded2 = load_and_verify_view(&v1_store.join("principals/seat-lead/view.json"))?;
    assert_eq!(v1_lead_loaded2.schema, SCHEMA_DIRECTORY_VIEW_V1);
    assert!(v1_lead_loaded2.peers.is_empty());

    // 5b. End-to-end v1 -> v3 store upgrade preserving live revocation ledger continuity,
    // plus legacy v2 store reconcile/revoke preserving exact v2 format (zero preferred/landlord)!
    let v2_upgrade_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 2,
        seats: vec![
            TopologySeat {
                id: "seat-root".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-lead".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-peer".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };
    let mut v2_upgrade_channels = BTreeMap::new();
    v2_upgrade_channels.insert(
        "seat-peer".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@peer-v3:fleet.example".to_string(),
            preferred: true,
        }],
    );
    let mut v3_upg_seat_ll = BTreeMap::new();
    v3_upg_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    let v2_upgrade_pol_omit = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: v2_upgrade_channels,
        landlords: default_internal_landlords(false),
        seat_landlords: v3_upg_seat_ll,
        grants: vec![
            GrantEntry {
                from: "seat-lead".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-lead".to_string(),
                to: "seat-peer".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-peer".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    let v2_upg_topo_path = scratch.path().join("v2-upg-topo.json");
    let v2_upg_omit_path = scratch.path().join("v2-upg-omit.toml");
    write_mode(&v2_upg_topo_path, &serde_json::to_vec(&v2_upgrade_topo)?, 0o600)?;
    write_mode(
        &v2_upg_omit_path,
        toml::to_string(&v2_upgrade_pol_omit)?.as_bytes(),
        0o600,
    )?;
    // Omitting seat-peer's live v1 revocation MUST refuse PolicyInvalid!
    assert_eq!(
        compile_store(&v2_upg_topo_path, &v2_upg_omit_path, &v1_store).err(),
        Some(AppError::PolicyInvalid)
    );
    // Explicit live-epoch (1) reinstatement upgrades v1_store -> directory-view/v3 cleanly!
    let mut v2_upgrade_pol_ok = v2_upgrade_pol_omit;
    v2_upgrade_pol_ok.reinstatements = vec![ReinstatementEntry {
        seat: "seat-peer".to_string(),
        expected_revocation_epoch: 1,
    }];
    let v2_upg_ok_path = scratch.path().join("v2-upg-ok.toml");
    write_mode(
        &v2_upg_ok_path,
        toml::to_string(&v2_upgrade_pol_ok)?.as_bytes(),
        0o600,
    )?;
    let upg_summary = compile_store(&v2_upg_topo_path, &v2_upg_ok_path, &v1_store)?;
    assert_eq!(upg_summary.active_generation, 2);
    let upgraded_lead = load_and_verify_view(&v1_store.join("principals/seat-lead/view.json"))?;
    assert_eq!(upgraded_lead.schema, SCHEMA_DIRECTORY_VIEW_V3);
    assert_eq!(
        upgraded_lead.landlord.as_ref().map(|l| l.id.as_str()),
        Some("owner-alice")
    );
    assert_eq!(upgraded_lead.peers.len(), 1);
    assert_eq!(upgraded_lead.peers[0].seat, "seat-peer");
    assert_eq!(
        upgraded_lead.peers[0].channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@peer-v3:fleet.example".to_string(),
            preferred: true,
        }]
    );

    // 5c. Legacy `directory-view/v2` store reconciliation & emergency revocation preserves exact v2 wire format
    let v2_store = scratch.path().join("legacy-v2-store");
    let v2_gen_seats = v2_store.join("generations/gen-00000001/seats");
    fs::create_dir_all(&v2_gen_seats)?;
    fs::set_permissions(&v2_store, fs::Permissions::from_mode(0o700))?;
    fs::set_permissions(v2_store.join("generations"), fs::Permissions::from_mode(0o700))?;
    fs::set_permissions(
        v2_store.join("generations/gen-00000001"),
        fs::Permissions::from_mode(0o700),
    )?;
    fs::set_permissions(&v2_gen_seats, fs::Permissions::from_mode(0o700))?;
    let v2_meta = GenerationMeta {
        schema: SCHEMA_GENERATION_META.to_string(),
        policy_generation: 1,
        topology_generation: 1,
        seats: vec![
            MetaSeatRecord {
                id: "seat-lead".to_string(),
                index: 0,
                class: SeatClass::Lead,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec![],
            },
            MetaSeatRecord {
                id: "seat-peer".to_string(),
                index: 1,
                class: SeatClass::Worker,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec![],
            },
            MetaSeatRecord {
                id: "seat-root".to_string(),
                index: 2,
                class: SeatClass::Operator,
                supervisor: None,
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec![],
            },
        ],
        raw_observe_masks: vec![0b110, 0b100, 0],
        raw_message_masks: vec![0b110, 0b100, 0],
        principals: vec![],
    };
    let v2_lead_view = DirectoryViewV2 {
        schema: SCHEMA_DIRECTORY_VIEW_V2.to_string(),
        caller: CallerSummary {
            seat: "seat-lead".to_string(),
            class: SeatClass::Lead,
            trust_boundary: "same_uid_cooperative".to_string(),
            adversarial_isolation: false,
        },
        supervisor: Some("seat-root".to_string()),
        supervisor_channels: vec![ChannelEndpointV2 {
            kind: ChannelKind::CuratorHost,
            target: "seat-root".to_string(),
        }],
        gateway: None,
        peers: vec![PeerEntryV2 {
            seat: "seat-peer".to_string(),
            domains: vec![],
            tools: vec![],
            can_message: true,
            readiness: Readiness::Unknown,
            channels: vec![ChannelEndpointV2 {
                kind: ChannelKind::Matrix,
                target: "@peer-v2:fleet.example".to_string(),
            }],
        }],
        visible_peer_count: 1,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-lead\nSupervisor  seat-root\nPeers       seat-peer\n".to_string(),
    };
    let v2_peer_view = DirectoryViewV2 {
        schema: SCHEMA_DIRECTORY_VIEW_V2.to_string(),
        caller: CallerSummary {
            seat: "seat-peer".to_string(),
            class: SeatClass::Worker,
            trust_boundary: "same_uid_cooperative".to_string(),
            adversarial_isolation: false,
        },
        supervisor: Some("seat-root".to_string()),
        supervisor_channels: vec![ChannelEndpointV2 {
            kind: ChannelKind::CuratorHost,
            target: "seat-root".to_string(),
        }],
        gateway: None,
        peers: vec![],
        visible_peer_count: 0,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-peer\nSupervisor  seat-root\n".to_string(),
    };
    let v2_root_view = DirectoryViewV2 {
        schema: SCHEMA_DIRECTORY_VIEW_V2.to_string(),
        caller: CallerSummary {
            seat: "seat-root".to_string(),
            class: SeatClass::Operator,
            trust_boundary: "owner_admin".to_string(),
            adversarial_isolation: false,
        },
        supervisor: None,
        supervisor_channels: vec![],
        gateway: None,
        peers: vec![],
        visible_peer_count: 0,
        guide_peers_truncated: false,
        guide_block: "## Fleet Surroundings\nMe          seat-root\n".to_string(),
    };
    write_mode(&v2_gen_seats.join("seat-lead.json"), &serde_json::to_vec_pretty(&v2_lead_view)?, 0o600)?;
    write_mode(&v2_gen_seats.join("seat-peer.json"), &serde_json::to_vec_pretty(&v2_peer_view)?, 0o600)?;
    write_mode(&v2_gen_seats.join("seat-root.json"), &serde_json::to_vec_pretty(&v2_root_view)?, 0o600)?;
    write_mode(&v2_store.join("generations/gen-00000001/meta.json"), &serde_json::to_vec(&v2_meta)?, 0o600)?;
    write_mode(&v2_store.join("generations/gen-00000001/revocations.json"), &serde_json::to_vec_pretty(&v1_rev)?, 0o600)?;
    write_mode(&v2_store.join("revocations.json"), &serde_json::to_vec_pretty(&v1_rev)?, 0o600)?;
    write_mode(&v2_store.join("current.json"), &serde_json::to_vec_pretty(&v1_cur)?, 0o600)?;

    reconcile_store(&v2_store)?;
    revoke_seat(&v2_store, "seat-peer")?;
    let v2_lead_raw = fs::read_to_string(v2_store.join("principals/seat-lead/view.json"))?;
    assert!(v2_lead_raw.contains("\"directory-view/v2\""));
    assert!(!v2_lead_raw.contains("preferred"));
    assert!(!v2_lead_raw.contains("landlord"));
    assert!(!v2_lead_raw.contains("seat-peer"));
    let v2_lead_loaded = load_and_verify_view(&v2_store.join("principals/seat-lead/view.json"))?;
    assert_eq!(v2_lead_loaded.schema, SCHEMA_DIRECTORY_VIEW_V2);
    assert!(v2_lead_loaded.peers.is_empty());

    // 5b. Live v2 -> v3 upgrade via compile_store preserves revocation-epoch continuity:
    // silently omitting revoked `seat-peer` or supplying stale epoch MUST fail PolicyInvalid,
    // carrying forward `revoked = ["seat-peer"]` upgrades cleanly to directory-view/v3,
    // and explicit epoch-bound reinstatement succeeds on the next generation.
    let v2_up_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 2,
        seats: vec![
            TopologySeat {
                id: "seat-root".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-lead".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-peer".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };
    let mut v2_up_seat_ll = BTreeMap::new();
    v2_up_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    let v2_up_base_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: default_internal_landlords(false),
        seat_landlords: v2_up_seat_ll,
        grants: vec![
            GrantEntry {
                from: "seat-lead".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-peer".to_string(),
                to: "seat-root".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-lead".to_string(),
                to: "seat-peer".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    let v2_up_topo_path = scratch.path().join("v2-up-topo.json");
    write_mode(&v2_up_topo_path, &serde_json::to_vec(&v2_up_topo)?, 0o600)?;

    // Silent un-revocation MUST fail PolicyInvalid
    let v2_up_omit_path = scratch.path().join("v2-up-omit.toml");
    write_mode(
        &v2_up_omit_path,
        toml::to_string(&v2_up_base_pol)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&v2_up_topo_path, &v2_up_omit_path, &v2_store).err(),
        Some(AppError::PolicyInvalid)
    );

    // Stale reinstatement epoch (0 instead of live epoch 1) MUST fail PolicyInvalid
    let mut v2_up_stale_pol = v2_up_base_pol.clone();
    v2_up_stale_pol.reinstatements = vec![ReinstatementEntry {
        seat: "seat-peer".to_string(),
        expected_revocation_epoch: 0,
    }];
    let v2_up_stale_path = scratch.path().join("v2-up-stale.toml");
    write_mode(
        &v2_up_stale_path,
        toml::to_string(&v2_up_stale_pol)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&v2_up_topo_path, &v2_up_stale_path, &v2_store).err(),
        Some(AppError::PolicyInvalid)
    );

    // Carrying forward revocation upgrades v2 -> v3 cleanly preserving epoch 1
    let mut v2_up_keep_pol = v2_up_base_pol.clone();
    v2_up_keep_pol.revoked = vec!["seat-peer".to_string()];
    let v2_up_keep_path = scratch.path().join("v2-up-keep.toml");
    write_mode(
        &v2_up_keep_path,
        toml::to_string(&v2_up_keep_pol)?.as_bytes(),
        0o600,
    )?;
    let up_summary = compile_store(&v2_up_topo_path, &v2_up_keep_path, &v2_store)?;
    assert_eq!(up_summary.active_generation, 2);
    assert_eq!(up_summary.revoked_count, 1);
    let v3_lead_after = load_and_verify_view(&v2_store.join("principals/seat-lead/view.json"))?;
    assert_eq!(v3_lead_after.schema, SCHEMA_DIRECTORY_VIEW_V3);
    assert!(v3_lead_after.peers.is_empty());
    assert_eq!(
        v3_lead_after.landlord.as_ref().map(|l| l.id.as_str()),
        Some("owner-alice")
    );
    assert_eq!(
        load_and_verify_view(&v2_store.join("principals/seat-peer/view.json")).err(),
        Some(AppError::Revoked)
    );

    // Explicit epoch-bound reinstatement on gen-3 succeeds and advances epoch to 2
    let mut v2_up_reinstate_pol = v2_up_base_pol;
    v2_up_reinstate_pol.policy_generation = 3;
    v2_up_reinstate_pol.reinstatements = vec![ReinstatementEntry {
        seat: "seat-peer".to_string(),
        expected_revocation_epoch: 1,
    }];
    let v2_up_reinstate_path = scratch.path().join("v2-up-reinstate.toml");
    write_mode(
        &v2_up_reinstate_path,
        toml::to_string(&v2_up_reinstate_pol)?.as_bytes(),
        0o600,
    )?;
    let rein_summary = compile_store(&v2_up_topo_path, &v2_up_reinstate_path, &v2_store)?;
    assert_eq!(rein_summary.active_generation, 3);
    assert_eq!(rein_summary.revoked_count, 0);
    let v3_peer_reinstated =
        load_and_verify_view(&v2_store.join("principals/seat-peer/view.json"))?;
    assert_eq!(v3_peer_reinstated.schema, SCHEMA_DIRECTORY_VIEW_V3);
    let v3_ledger_after: RevocationLedger =
        serde_json::from_slice(&fs::read(v2_store.join("revocations.json"))?)?;
    assert_eq!(v3_ledger_after.revocation_epoch, 2);
    assert!(v3_ledger_after.revoked_seats.is_empty());

    // 6. Legacy v1 store delivery compatibility (unbound v1 seat with restricted supervisor
    // MUST NOT break unrelated delivery decisions!) + mandatory `.store.lock` on Mode A readers!
    let peer_uid = VerifiedPeerUid::from_current_process()?;
    let my_uid = peer_uid.as_raw();
    let v1_compat_store = scratch.path().join("legacy-v1-compat-store");
    let v1_compat_seats = v1_compat_store.join("generations/gen-00000001/seats");
    fs::create_dir_all(&v1_compat_seats)?;
    fs::set_permissions(&v1_compat_store, fs::Permissions::from_mode(0o700))?;
    fs::set_permissions(
        v1_compat_store.join("generations"),
        fs::Permissions::from_mode(0o700),
    )?;
    fs::set_permissions(
        v1_compat_store.join("generations/gen-00000001"),
        fs::Permissions::from_mode(0o700),
    )?;
    fs::set_permissions(&v1_compat_seats, fs::Permissions::from_mode(0o700))?;

    let v1_compat_meta = GenerationMeta {
        schema: SCHEMA_GENERATION_META.to_string(),
        policy_generation: 1,
        topology_generation: 1,
        seats: vec![
            MetaSeatRecord {
                id: "seat-gw".to_string(),
                index: 0,
                class: SeatClass::Gateway,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-iso-a".to_string(),
                index: 1,
                class: SeatClass::Worker,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-iso-b".to_string(),
                index: 2,
                class: SeatClass::Worker,
                supervisor: Some("seat-root".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-root".to_string(),
                index: 3,
                class: SeatClass::Operator,
                supervisor: None,
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
            MetaSeatRecord {
                id: "seat-unbound".to_string(),
                index: 4,
                class: SeatClass::Lead,
                supervisor: Some("seat-gw".to_string()),
                revoked: false,
                gateway_alias: None,
                gateway_target: None,
                contours: vec!["contour-core".to_string()],
            },
        ],
        // seat-gw -> seat-root (bit 3)
        // seat-iso-a -> seat-root (bit 3) + seat-iso-b (bit 2)
        // seat-iso-b -> seat-root (bit 3)
        // seat-root -> none
        // seat-unbound -> seat-gw (bit 0) (legacy v1 restricted supervisor!)
        raw_observe_masks: vec![0b01000, 0b01100, 0b01000, 0, 0b00001],
        raw_message_masks: vec![0b01000, 0b01100, 0b01000, 0, 0b00001],
        principals: vec![
            PrincipalBinding {
                uid: my_uid.wrapping_add(1),
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: my_uid,
                seat: "seat-iso-a".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(2),
                seat: "seat-iso-b".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(3),
                seat: "seat-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
        ],
    };
    for (seat_id, class, tb, iso, sup, peers, guide) in [
        (
            "seat-gw",
            SeatClass::Gateway,
            "os_uid_isolated",
            true,
            Some("seat-root"),
            vec![],
            "## Fleet Surroundings\nMe          seat-gw\nSupervisor  seat-root\n",
        ),
        (
            "seat-iso-a",
            SeatClass::Worker,
            "os_uid_isolated",
            true,
            Some("seat-root"),
            vec![PeerEntryV1 {
                seat: "seat-iso-b".to_string(),
                domains: vec![],
                tools: vec![],
                can_message: true,
                readiness: Readiness::Unknown,
            }],
            "## Fleet Surroundings\nMe          seat-iso-a\nSupervisor  seat-root\nPeers       seat-iso-b\n",
        ),
        (
            "seat-iso-b",
            SeatClass::Worker,
            "os_uid_isolated",
            true,
            Some("seat-root"),
            vec![],
            "## Fleet Surroundings\nMe          seat-iso-b\nSupervisor  seat-root\n",
        ),
        (
            "seat-root",
            SeatClass::Operator,
            "owner_admin",
            false,
            None,
            vec![],
            "## Fleet Surroundings\nMe          seat-root\n",
        ),
        (
            "seat-unbound",
            SeatClass::Lead,
            "same_uid_cooperative",
            false,
            Some("seat-gw"),
            vec![],
            "## Fleet Surroundings\nMe          seat-unbound\nSupervisor  seat-gw\n",
        ),
    ] {
        let v = DirectoryViewV1 {
            schema: SCHEMA_DIRECTORY_VIEW_V1.to_string(),
            caller: CallerSummary {
                seat: seat_id.to_string(),
                class,
                trust_boundary: tb.to_string(),
                adversarial_isolation: iso,
            },
            supervisor: sup.map(str::to_string),
            gateway: None,
            visible_peer_count: peers.len(),
            guide_peers_truncated: false,
            peers,
            guide_block: guide.to_string(),
        };
        write_mode(
            &v1_compat_seats.join(format!("{seat_id}.json")),
            &serde_json::to_vec_pretty(&v)?,
            0o600,
        )?;
    }
    write_mode(
        &v1_compat_store.join("generations/gen-00000001/meta.json"),
        &serde_json::to_vec(&v1_compat_meta)?,
        0o600,
    )?;
    write_mode(
        &v1_compat_store.join("generations/gen-00000001/revocations.json"),
        &serde_json::to_vec_pretty(&v1_rev)?,
        0o600,
    )?;
    write_mode(
        &v1_compat_store.join("revocations.json"),
        &serde_json::to_vec_pretty(&v1_rev)?,
        0o600,
    )?;
    write_mode(
        &v1_compat_store.join("current.json"),
        &serde_json::to_vec_pretty(&v1_cur)?,
        0o600,
    )?;

    // Missing `.store.lock` MUST cause BOTH Mode A readers to fail closed!
    assert_eq!(
        load_seat_from_store(&v1_compat_store, peer_uid).err(),
        Some(AppError::InputCustody)
    );
    let no_lock_dec =
        authorize_delivery_for_peer(&v1_compat_store, peer_uid, "seat-iso-b", "req-nolock");
    assert!(!no_lock_dec.permitted);
    assert_eq!(
        no_lock_dec.refusal_code,
        Some(DeliveryRefusalCode::PolicyUnavailable)
    );

    // Owner reconciliation initializes `.store.lock` under exclusive custody, normalizes
    // seat-unbound's restricted supervisor, AND allows unrelated bound delivery decisions!
    reconcile_store(&v1_compat_store)?;
    assert!(v1_compat_store.join(".store.lock").is_file());
    let compat_dec =
        authorize_delivery_for_peer(&v1_compat_store, peer_uid, "seat-iso-b", "req-compat");
    assert!(compat_dec.permitted);
    assert_eq!(compat_dec.mode, Some(WireRouteMode::AskPeer));
    let unbound_reconciled =
        load_and_verify_view(&v1_compat_store.join("principals/seat-unbound/view.json"))?;
    assert_eq!(unbound_reconciled.schema, SCHEMA_DIRECTORY_VIEW_V1);
    assert!(unbound_reconciled.supervisor.is_none());

    // Removing `.store.lock` on an active store fails closed immediately until reconciled
    fs::remove_file(v1_compat_store.join(".store.lock"))?;
    assert_eq!(
        load_seat_from_store(&v1_compat_store, peer_uid).err(),
        Some(AppError::InputCustody)
    );
    assert_eq!(
        authorize_delivery_for_peer(&v1_compat_store, peer_uid, "seat-iso-b", "req-rmlock")
            .refusal_code,
        Some(DeliveryRefusalCode::PolicyUnavailable)
    );

    // 7. Revocation ledger size bound (`MAX_COMPILE_REVOCATIONS_BYTES`) + emergency-revoke headroom:
    // Seed a finalized store's `revocations.json` just under `MAX_COMPILE_REVOCATIONS_BYTES`,
    // confirm compiling an additional revocation refuses `InputTooLarge` (leaving store untouched),
    // while emergency `revoke_seat` STILL SUCCEEDS using the reserved 8 KiB emergency headroom!
    let cap_store = scratch.path().join("ledger-cap-store");
    compile_store(&topo2_path, &pol2_omit_path, &cap_store)?;
    let mut huge_revoked = Vec::with_capacity(3800);
    for idx in 0..3780u32 {
        let label = format!("r{idx:05}-{}", "a".repeat(57)); // 64-byte valid label
        huge_revoked.push(label);
    }
    let mut idx = 3780u32;
    loop {
        let probe = RevocationLedger {
            schema: SCHEMA_REVOCATIONS.to_string(),
            revocation_epoch: 10,
            revoked_seats: huge_revoked.clone(),
        };
        let encoded_len = serde_json::to_vec(&probe)?.len();
        assert!(encoded_len <= MAX_COMPILE_REVOCATIONS_BYTES);
        let rem = MAX_COMPILE_REVOCATIONS_BYTES - encoded_len;
        if rem <= 67 {
            if rem >= 12 {
                let pad_len = rem - 4; // 8..=63 bytes -> adds (rem - 1) bytes with quotes + comma
                let pad_label = format!("z-{}", "p".repeat(pad_len - 2));
                assert_eq!(pad_label.len(), pad_len);
                huge_revoked.push(pad_label);
            }
            break;
        }
        let label = format!("r{idx:05}-{}", "a".repeat(57));
        assert_eq!(label.len(), 64);
        huge_revoked.push(label);
        idx += 1;
    }
    let seeded_ledger = RevocationLedger {
        schema: SCHEMA_REVOCATIONS.to_string(),
        revocation_epoch: 10,
        revoked_seats: huge_revoked,
    };
    let seeded_bytes = serde_json::to_vec(&seeded_ledger)?;
    assert!(seeded_bytes.len() <= MAX_COMPILE_REVOCATIONS_BYTES);
    assert!(seeded_bytes.len() + 12 > MAX_COMPILE_REVOCATIONS_BYTES);
    write_mode(&cap_store.join("revocations.json"), &seeded_bytes, 0o600)?;

    // Compiling Gen 2 with one additional revoked seat (`seat-peer`) pushes ledger over
    // `MAX_COMPILE_REVOCATIONS_BYTES` -> MUST refuse `InputTooLarge` without mutating store!
    let mut pol_cap_over = pol2_omit.clone();
    pol_cap_over.policy_generation = 3;
    pol_cap_over.revoked = vec!["seat-peer".to_string()];
    pol_cap_over
        .grants
        .retain(|g| g.from != "seat-peer" && g.to != "seat-peer");
    let pol_cap_over_path = scratch.path().join("pol-cap-over.toml");
    write_mode(
        &pol_cap_over_path,
        toml::to_string(&pol_cap_over)?.as_bytes(),
        0o600,
    )?;
    assert_eq!(
        compile_store(&topo2_path, &pol_cap_over_path, &cap_store).err(),
        Some(AppError::InputTooLarge)
    );
    let cur_after_cap: StoreCurrent =
        serde_json::from_slice(&fs::read(cap_store.join("current.json"))?)?;
    assert_eq!(cur_after_cap.active_generation, 2);

    // Emergency `revoke_seat` on active `seat-peer` MUST STILL SUCCEED via the 8 KiB headroom!
    let emerg_ledger = revoke_seat(&cap_store, "seat-peer")?;
    assert_eq!(emerg_ledger.revocation_epoch, 11);
    assert!(emerg_ledger.revoked_seats.iter().any(|s| s == "seat-peer"));
    assert_eq!(
        load_and_verify_view(&cap_store.join("principals/seat-peer/view.json")).err(),
        Some(AppError::Revoked)
    );

    // 8. Cooperative direct provenance, writer lock-identity contention, concurrent bootstrap
    // serialization, and malformed landlord registry key checks (covered inside manifest-bound CP-POL-005).
    verify_cooperative_direct_lock_contention_and_landlord_key()?;

    Ok(())
}

#[test]
fn cp_pol_dense_64x64_meta_publish_and_readback() -> Result<(), Box<dyn std::error::Error>> {
    use std::fmt::Write as _;

    let scratch = ScratchDir::new("dense64")?;
    let (sock_a, _sock_b) = UnixStream::pair()?;
    let peer = VerifiedPeerUid::from_unix_stream(&sock_a)?;
    let my_uid = peer.as_raw();

    // Dense 64-seat topology with all 64 * 63 = 4,032 directed grants using compact TOML
    // within MAX_POLICY_FILE_BYTES (256 KiB) and compact bitmask meta.json well under 32 KiB.
    let mut seats = Vec::with_capacity(64);
    for i in 0..64usize {
        seats.push(TopologySeat {
            id: format!("s{i:02}"),
            supervisor: if i == 0 {
                None
            } else {
                Some("s00".to_string())
            },
            class: if i == 0 {
                SeatClass::Operator
            } else if i == 1 {
                SeatClass::Lead
            } else {
                SeatClass::Worker
            },
        });
    }
    let topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats,
    };

    let mut toml_buf = String::with_capacity(215_000);
    toml_buf.push_str("schema = \"pulse-policy/v1\"\npolicy_generation = 1\nrevoked = []\n");
    toml_buf.push_str("grants = [\n");
    let mut grant_count = 0usize;
    for i in 0..64usize {
        for j in 0..64usize {
            if i == j {
                continue;
            }
            grant_count += 1;
            let _ = writeln!(
                toml_buf,
                "{{from=\"s{i:02}\",to=\"s{j:02}\",observe=true,message=true}},"
            );
        }
    }
    assert_eq!(grant_count, 4_032);
    toml_buf.push_str("]\n");
    toml_buf.push_str("principals = [\n");
    let _ = writeln!(
        toml_buf,
        "{{uid={},seat=\"s00\",execution_class=\"owner\"}},",
        my_uid.wrapping_add(1000)
    );
    let _ = writeln!(
        toml_buf,
        "{{uid={my_uid},seat=\"s01\",execution_class=\"isolated_worker\"}},"
    );
    for i in 2..64usize {
        let uid = my_uid.wrapping_add(1000 + u32::try_from(i)?);
        let _ = writeln!(
            toml_buf,
            "{{uid={uid},seat=\"s{i:02}\",execution_class=\"isolated_worker\"}},"
        );
    }
    toml_buf.push_str("]\n");
    toml_buf.push_str(
        "[landlords.owner-alice]\ndisplay_name = \"Alice Operator\"\nrole = \"Fleet Lead\"\nchannels = [{kind=\"matrix\",target=\"@alice-human:example.invalid\",preferred=true},{kind=\"email\",target=\"alice@example.invalid\"},{kind=\"phone\",target=\"+15550100100\"},{kind=\"handle\",target=\"@alice_ops\"}]\n[seat_landlords]\ns00 = \"owner-alice\"\n",
    );
    assert!(toml_buf.len() <= MAX_POLICY_FILE_BYTES);

    let topo_path = scratch.path().join("topo-dense.json");
    let pol_path = scratch.path().join("pol-dense.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml_buf.as_bytes(), 0o600)?;

    let summary = compile_store(&topo_path, &pol_path, &store_path)?;
    assert_eq!(summary.active_generation, 1);
    assert_eq!(summary.seat_count, 64);

    let meta_bytes = fs::read(store_path.join("generations/gen-00000001/meta.json"))?;
    assert!(meta_bytes.len() <= MAX_POLICY_FILE_BYTES);
    assert!(
        meta_bytes.len() < 32 * 1024,
        "compact bitmask GenerationMeta unexpectedly large: {} bytes",
        meta_bytes.len()
    );
    // Every compact v3 seat projection stays well under MAX_POLICY_FILE_BYTES (256 KiB)
    for i in 0..64usize {
        let view_bytes = fs::read(store_path.join(format!("principals/s{i:02}/view.json")))?;
        assert!(view_bytes.len() <= MAX_POLICY_FILE_BYTES);
        assert!(!view_bytes.contains(&b'\n'));
    }

    let view = load_seat_from_store(&store_path, peer)?;
    assert_eq!(view.schema, SCHEMA_DIRECTORY_VIEW_V3);
    assert_eq!(view.caller.seat, "s01");
    assert_eq!(view.visible_peer_count, 62);
    assert!(view.guide_peers_truncated);

    let static_view = load_and_verify_view(&store_path.join("principals/s01/view.json"))?;
    assert_eq!(static_view, view);

    let dec = authorize_delivery_for_peer(&store_path, peer, "s63", "req-dense-64x64");
    assert!(dec.permitted);
    assert_eq!(dec.mode, Some(WireRouteMode::AskPeer));
    assert_eq!(dec.bound_generation, 1);

    // Reconcile & emergency revoke on max-density 64-seat compact v3 store both succeed under 256 KiB!
    reconcile_store(&store_path)?;
    revoke_seat(&store_path, "s63")?;
    let view_after_rev = load_and_verify_view(&store_path.join("principals/s01/view.json"))?;
    assert_eq!(view_after_rev.visible_peer_count, 61);
    assert!(!view_after_rev.peers.iter().any(|p| p.seat == "s63"));

    Ok(())
}

#[test]
fn cp_pol_post_staging_fault_preserves_prior_generation() -> Result<(), Box<dyn std::error::Error>>
{
    let scratch = ScratchDir::new("fault-stage")?;
    let store_path = scratch.path().join("store");
    let (topo1, pol1) = normative_spec001_fixtures();
    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;

    // Snapshot exact committed Gen 1 state
    let gen1_cur = fs::read(store_path.join("current.json"))?;
    let gen1_rev = fs::read(store_path.join("revocations.json"))?;
    let gen1_alpha = fs::read(store_path.join("principals/seat-alpha/view.json"))?;
    let gen1_guest = fs::read(store_path.join("principals/seat-guest/view.json"))?;

    // Inject a colliding regular file at principals/seat-beta so Gen 2 fails DURING
    // principal staging (after generations/gen-00000002 is staged!).
    let collide_path = store_path.join("principals/seat-beta");
    write_mode(&collide_path, b"blocker", 0o400)?;

    let mut topo2 = topo1.clone();
    topo2.generation = 2;
    topo2.seats.push(TopologySeat {
        id: "seat-beta".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    let mut pol2 = pol1.clone();
    pol2.policy_generation = 2;
    pol2.contours
        .entry("contour-core".to_string())
        .or_default()
        .push("seat-beta".to_string());
    pol2.grants.push(GrantEntry {
        from: "seat-beta".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-beta".to_string(),
        observe: true,
        message: true,
    });
    pol2.principals.push(PrincipalBinding {
        uid: 505,
        seat: "seat-beta".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });
    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec_pretty(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;

    assert!(compile_store(&topo2_path, &pol2_path, &store_path).is_err());

    // Gen 1 current.json, revocations.json, and EVERY Gen 1 principal view remain bit-for-bit identical!
    assert_eq!(fs::read(store_path.join("current.json"))?, gen1_cur);
    assert_eq!(fs::read(store_path.join("revocations.json"))?, gen1_rev);
    assert_eq!(
        fs::read(store_path.join("principals/seat-alpha/view.json"))?,
        gen1_alpha
    );
    assert_eq!(
        fs::read(store_path.join("principals/seat-guest/view.json"))?,
        gen1_guest
    );
    assert!(!store_path.join("generations/gen-00000002").exists());
    for entry in fs::read_dir(store_path.join("principals/seat-alpha"))? {
        let name = entry?.file_name();
        assert!(!name.to_string_lossy().contains(".tmp."));
    }

    // Removing the colliding blocker allows Gen 2 compile to succeed cleanly on retry
    fs::set_permissions(&collide_path, fs::Permissions::from_mode(0o600))?;
    fs::remove_file(&collide_path)?;
    let s2 = compile_store(&topo2_path, &pol2_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);

    Ok(())
}

#[test]
fn cp_pol_crash_recovery_reconcile_store() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("crash-rec")?;
    let store_path = scratch.path().join("store");
    let (topo1, pol1) = normative_spec001_fixtures();
    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;
    let gen1_alpha = fs::read(store_path.join("principals/seat-alpha/view.json"))?;

    // Publish Gen 2 adding seat-beta visible to seat-alpha
    let mut topo2 = topo1;
    topo2.generation = 2;
    topo2.seats.push(TopologySeat {
        id: "seat-beta".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    let mut pol2 = pol1;
    pol2.policy_generation = 2;
    pol2.contours
        .entry("contour-core".to_string())
        .or_default()
        .push("seat-beta".to_string());
    pol2.grants.push(GrantEntry {
        from: "seat-beta".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-beta".to_string(),
        observe: true,
        message: true,
    });
    pol2.principals.push(PrincipalBinding {
        uid: 505,
        seat: "seat-beta".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });
    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec_pretty(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;
    compile_store(&topo2_path, &pol2_path, &store_path)?;

    // Revoke seat-gw so we also verify reconcile_store NEVER loses live revocations
    revoke_seat(&store_path, "seat-gw")?;

    // Simulate interrupted post-commit crash state:
    // - stale Gen 1 view in principals/seat-alpha/view.json
    // - leftover .view.json.tmp.99999 and .current.json.tmp.99999
    // - leftover removed principal directory principals/seat-stale/view.json
    // - stale pre-revocation view overwritten into principals/seat-gw/view.json
    write_mode(
        &store_path.join("principals/seat-alpha/view.json"),
        &gen1_alpha,
        0o640,
    )?;
    write_mode(
        &store_path.join("principals/seat-alpha/.view.json.tmp.99999.0"),
        b"partial",
        0o640,
    )?;
    write_mode(
        &store_path.join(".current.json.tmp.99999.0"),
        b"partial",
        0o600,
    )?;
    fs::create_dir_all(store_path.join("principals/seat-stale"))?;
    fs::set_permissions(
        store_path.join("principals/seat-stale"),
        fs::Permissions::from_mode(0o700),
    )?;
    write_mode(
        &store_path.join("principals/seat-stale/view.json"),
        &gen1_alpha,
        0o640,
    )?;
    write_mode(
        &store_path.join("principals/seat-gw/view.json"),
        &gen1_alpha,
        0o640,
    )?;

    // Reconcile recovers full consistency idempotently
    reconcile_store(&store_path)?;
    reconcile_store(&store_path)?;

    let recovered_alpha =
        load_and_verify_view(&store_path.join("principals/seat-alpha/view.json"))?;
    assert!(recovered_alpha.peers.iter().any(|p| p.seat == "seat-beta"));
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-gw/view.json")).err(),
        Some(AppError::Revoked)
    );
    let recovered_guest =
        load_and_verify_view(&store_path.join("principals/seat-guest/view.json"))?;
    assert!(recovered_guest.gateway.is_none());
    assert!(!store_path.join("principals/seat-stale").exists());
    assert!(!store_path.join(".current.json.tmp.99999.0").exists());
    assert!(
        !store_path
            .join("principals/seat-alpha/.view.json.tmp.99999.0")
            .exists()
    );

    Ok(())
}

#[test]
fn cp_pol_pre_commit_crash_discards_uncommitted_tmp_and_allows_retry()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("precommit-crash")?;
    let store_path = scratch.path().join("store");
    let (topo1, pol1) = normative_spec001_fixtures();
    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;

    let gen1_cur = fs::read(store_path.join("current.json"))?;
    let gen1_rev = fs::read(store_path.join("revocations.json"))?;

    // Simulate pre-commit crash during Gen 2 publication:
    // - orphaned finalized `generations/gen-00000002/` dir left behind BEFORE `current.json` switched
    // - uncommitted higher-epoch `.revocations.json.tmp.99999.0` revoking `seat-alpha`
    let orphan_gen2 = store_path.join("generations/gen-00000002");
    fs::create_dir_all(&orphan_gen2)?;
    fs::set_permissions(&orphan_gen2, fs::Permissions::from_mode(0o700))?;
    write_mode(&orphan_gen2.join("meta.json"), b"{}", 0o600)?;

    let uncommitted_ledger = RevocationLedger {
        schema: SCHEMA_REVOCATIONS.to_string(),
        revocation_epoch: 5,
        revoked_seats: vec!["seat-alpha".to_string()],
    };
    write_mode(
        &store_path.join(".revocations.json.tmp.99999.0"),
        &serde_json::to_vec_pretty(&uncommitted_ledger)?,
        0o600,
    )?;

    // Reconcile MUST discard uncommitted tmp ledger (NEVER promoting its revocations!),
    // sweep orphaned uncommitted gen-00000002, and preserve Gen 1 intact.
    reconcile_store(&store_path)?;
    assert_eq!(fs::read(store_path.join("current.json"))?, gen1_cur);
    assert_eq!(fs::read(store_path.join("revocations.json"))?, gen1_rev);
    assert!(!store_path.join(".revocations.json.tmp.99999.0").exists());
    assert!(!orphan_gen2.exists());
    assert!(load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).is_ok());

    // Retrying Gen 2 compilation MUST succeed (no false GenerationRollback!).
    let mut topo2 = topo1;
    topo2.generation = 2;
    let mut pol2 = pol1;
    pol2.policy_generation = 2;
    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec_pretty(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;
    let s2 = compile_store(&topo2_path, &pol2_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);

    Ok(())
}

#[test]
fn cp_pol_post_commit_pre_revocations_crash_consistent_snapshot()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("postcommit-rev")?;
    let (sock_a, _sock_b) = UnixStream::pair()?;
    let peer = VerifiedPeerUid::from_unix_stream(&sock_a)?;
    let my_uid = peer.as_raw();

    // Case A: peer is seat-alpha; Gen 2 revokes peer's target seat-beta.
    let topo1 = TopologyExport {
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
    let mut post_seat_ll = BTreeMap::new();
    post_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: default_internal_landlords(false),
        seat_landlords: post_seat_ll,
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
        principals: vec![
            PrincipalBinding {
                uid: my_uid.wrapping_add(1),
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: my_uid,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(2),
                seat: "seat-beta".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
        ],
        reinstatements: vec![],
    };

    let store_a = scratch.path().join("store-a");
    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_a)?;

    let gen1_rev = fs::read(store_a.join("revocations.json"))?;
    let gen1_beta_view = fs::read(store_a.join("principals/seat-beta/view.json"))?;
    let gen1_alpha_view = fs::read(store_a.join("principals/seat-alpha/view.json"))?;

    let mut pol2 = pol1.clone();
    pol2.policy_generation = 2;
    pol2.revoked = vec!["seat-beta".to_string()];
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol2_path, &store_a)?;

    // Simulate crash immediately after Phase 1c marked affected exports `.view.pending`
    // and Phase 2 switched `current.json` to Gen 2, BEFORE live `revocations.json` and
    // `principals/*/view.json` were renamed.
    write_mode(&store_a.join("revocations.json"), &gen1_rev, 0o600)?;
    write_mode(
        &store_a.join("principals/seat-beta/view.json"),
        &gen1_beta_view,
        0o640,
    )?;
    write_mode(
        &store_a.join("principals/seat-alpha/view.json"),
        &gen1_alpha_view,
        0o640,
    )?;
    write_mode(
        &store_a.join("principals/seat-beta/.view.pending"),
        b"",
        0o600,
    )?;
    write_mode(
        &store_a.join("principals/seat-alpha/.view.pending"),
        b"",
        0o600,
    )?;

    // Even BEFORE reconcile_store runs:
    // - Mode A readers see a consistent Gen-2 snapshot!
    // - Mode B readers on affected exports FAIL CLOSED (`InputCustody`) — never serving stale Gen-1 data!
    // - Mode B reader on unaffected `seat-root` remains readable!
    let view_alpha = load_seat_from_store(&store_a, peer)?;
    assert!(!view_alpha.peers.iter().any(|p| p.seat == "seat-beta"));
    let dec = authorize_delivery_for_peer(&store_a, peer, "seat-beta", "req-consistent");
    assert!(!dec.permitted);
    assert_eq!(dec.bound_generation, 2);
    assert_eq!(dec.revocation_epoch, 1);
    assert_eq!(dec.refusal_code, Some(DeliveryRefusalCode::AccessDenied));
    assert_eq!(
        load_and_verify_view(&store_a.join("principals/seat-beta/view.json")).err(),
        Some(AppError::InputCustody)
    );
    assert_eq!(
        load_and_verify_view(&store_a.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::InputCustody)
    );
    assert!(load_and_verify_view(&store_a.join("principals/seat-root/view.json")).is_ok());

    // Reconcile heals live revocations.json, updates principals/*/view.json, and clears `.view.pending`
    reconcile_store(&store_a)?;
    assert!(!store_a.join("principals/seat-beta/.view.pending").exists());
    assert!(!store_a.join("principals/seat-alpha/.view.pending").exists());
    let healed_ledger: RevocationLedger =
        serde_json::from_slice(&fs::read(store_a.join("revocations.json"))?)?;
    assert_eq!(healed_ledger.revocation_epoch, 1);
    assert_eq!(healed_ledger.revoked_seats, vec!["seat-beta"]);
    assert_eq!(
        load_and_verify_view(&store_a.join("principals/seat-beta/view.json")).err(),
        Some(AppError::Revoked)
    );
    let healed_alpha = load_and_verify_view(&store_a.join("principals/seat-alpha/view.json"))?;
    assert!(!healed_alpha.peers.iter().any(|p| p.seat == "seat-beta"));

    // Interrupted `revoke_seat` simulation: crash right after marking `.view.pending` and
    // committing `revocations.json`, BEFORE updating peer `seat-alpha/view.json`.
    let store_rev = scratch.path().join("store-rev-crash");
    compile_store(&topo1_path, &pol1_path, &store_rev)?;
    let pre_rev_alpha = fs::read(store_rev.join("principals/seat-alpha/view.json"))?;
    revoke_seat(&store_rev, "seat-beta")?;
    write_mode(
        &store_rev.join("principals/seat-alpha/view.json"),
        &pre_rev_alpha,
        0o640,
    )?;
    write_mode(
        &store_rev.join("principals/seat-alpha/.view.pending"),
        b"",
        0o600,
    )?;
    assert_eq!(
        load_and_verify_view(&store_rev.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::InputCustody)
    );
    reconcile_store(&store_rev)?;
    assert!(!store_rev.join("principals/seat-alpha/.view.pending").exists());
    let rev_healed_alpha =
        load_and_verify_view(&store_rev.join("principals/seat-alpha/view.json"))?;
    assert!(!rev_healed_alpha.peers.iter().any(|p| p.seat == "seat-beta"));

    // Privilege-independent view-first, marker-last ordering & error propagation check:
    // (privilege-independent `revoke_seat` pre-commit rollback is verified in `compiler::tests`).
    // Inside a writable (`0o700`) stale seat dir, place a directory at `view.json` (which makes
    // `unlinkat("view.json", 0)` fail with EISDIR/EPERM even as root or under CAP_DAC_OVERRIDE!)
    // alongside regular file `.view.pending` (which WOULD unlink cleanly if marker-first were attempted).
    // `reconcile_store` MUST propagate the error AND preserve `.view.pending` intact!
    let store_ro = scratch.path().join("store-stale-removal");
    compile_store(&topo1_path, &pol1_path, &store_ro)?;
    let stale_dir = store_ro.join("principals/seat-stale-removed");
    fs::create_dir_all(stale_dir.join("view.json"))?;
    fs::set_permissions(&stale_dir, fs::Permissions::from_mode(0o700))?;
    write_mode(&stale_dir.join(".view.pending"), b"", 0o600)?;
    let stale_err = reconcile_store(&store_ro).err();
    assert_eq!(stale_err, Some(AppError::AtomicPublishFailed));
    assert!(stale_dir.join(".view.pending").exists());
    assert!(stale_dir.join("view.json").is_dir());

    // Replace directory `view.json` with a regular file -> Mode B fails closed on `.view.pending`,
    // then `reconcile_store` cleanly removes `view.json`, clears `.view.pending`, and rmdirs!
    fs::remove_dir(stale_dir.join("view.json"))?;
    write_mode(&stale_dir.join("view.json"), &gen1_beta_view, 0o640)?;
    assert_eq!(
        load_and_verify_view(&stale_dir.join("view.json")).err(),
        Some(AppError::InputCustody)
    );
    reconcile_store(&store_ro)?;
    assert!(!stale_dir.exists());

    // Case B: peer itself (seat-beta) is revoked in Gen 2 -> consistent Revoked before reconcile
    let mut pol1_b = pol1;
    pol1_b.principals[1].uid = my_uid.wrapping_add(10);
    pol1_b.principals[2].uid = my_uid;
    let mut pol2_b = pol1_b.clone();
    pol2_b.policy_generation = 2;
    pol2_b.revoked = vec!["seat-beta".to_string()];

    let store_b = scratch.path().join("store-b");
    let pol1_b_path = scratch.path().join("pol1-b.toml");
    let pol2_b_path = scratch.path().join("pol2-b.toml");
    write_mode(&pol1_b_path, toml::to_string_pretty(&pol1_b)?.as_bytes(), 0o600)?;
    write_mode(&pol2_b_path, toml::to_string_pretty(&pol2_b)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_b_path, &store_b)?;
    let gen1_b_rev = fs::read(store_b.join("revocations.json"))?;
    compile_store(&topo1_path, &pol2_b_path, &store_b)?;
    write_mode(&store_b.join("revocations.json"), &gen1_b_rev, 0o600)?;

    assert_eq!(
        load_seat_from_store(&store_b, peer).err(),
        Some(AppError::Revoked)
    );
    let dec_self = authorize_delivery_for_peer(&store_b, peer, "seat-root", "req-self-rev");
    assert!(!dec_self.permitted);
    assert_eq!(dec_self.bound_generation, 2);
    assert_eq!(dec_self.revocation_epoch, 1);
    assert_eq!(dec_self.refusal_code, Some(DeliveryRefusalCode::Revoked));

    Ok(())
}

#[test]
fn cp_pol_missing_current_preserves_existing_history_and_fails_closed()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("miss_cur")?;
    let peer = VerifiedPeerUid::from_current_process()?;
    let my_uid = peer.as_raw();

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
                class: SeatClass::Worker,
            },
        ],
    };
    let mut miss_seat_ll = BTreeMap::new();
    miss_seat_ll.insert("seat-root".to_string(), "owner-alice".to_string());
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: default_internal_landlords(false),
        seat_landlords: miss_seat_ll,
        grants: vec![GrantEntry {
            from: "seat-alpha".to_string(),
            to: "seat-root".to_string(),
            observe: true,
            message: true,
        }],
        gateways: vec![],
        principals: vec![
            PrincipalBinding {
                uid: my_uid.wrapping_add(1),
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: my_uid,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
        ],
        reinstatements: vec![],
    };
    let mut pol2 = pol1.clone();
    pol2.policy_generation = 2;

    let topo_path = scratch.path().join("topo.json");
    let pol1_path = scratch.path().join("pol1.toml");
    let pol2_path = scratch.path().join("pol2.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec_pretty(&topo)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;

    compile_store(&topo_path, &pol1_path, &store_path)?;
    revoke_seat(&store_path, "seat-alpha")?;

    // Delete current.json and leave an uncommitted tmp file: reconciliation MUST clean only
    // the tmp file, preserve revocations.json + gen-00000001 intact, and fail closed.
    let saved_rev = fs::read(store_path.join("revocations.json"))?;
    write_mode(
        &store_path.join(".current.json.tmp.4242.0"),
        b"partial",
        0o600,
    )?;
    fs::remove_file(store_path.join("current.json"))?;

    assert_eq!(reconcile_store(&store_path).err(), Some(AppError::InputCustody));
    assert_eq!(
        compile_store(&topo_path, &pol2_path, &store_path).err(),
        Some(AppError::InputCustody)
    );
    assert_eq!(
        load_seat_from_store(&store_path, peer).err(),
        Some(AppError::InputCustody)
    );
    let dec = authorize_delivery_for_peer(&store_path, peer, "seat-root", "req-no-cur");
    assert!(!dec.permitted);
    assert_eq!(dec.refusal_code, Some(DeliveryRefusalCode::PolicyUnavailable));

    // Existing history & revocations MUST NOT have been wiped
    assert!(!store_path.join(".current.json.tmp.4242.0").exists());
    assert_eq!(fs::read(store_path.join("revocations.json"))?, saved_rev);
    assert!(store_path.join("generations/gen-00000001/meta.json").is_file());
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::Revoked)
    );

    Ok(())
}

#[test]
fn cp_pol_concurrent_publication_reader_snapshot_consistency()
-> Result<(), Box<dyn std::error::Error>> {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    let scratch = ScratchDir::new("conc_pub")?;
    let peer = VerifiedPeerUid::from_current_process()?;
    let my_uid = peer.as_raw();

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
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-beta".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };
    let make_pol = |policy_gen: u64, beta_revoked: bool| {
        let mut seat_landlords = BTreeMap::new();
        seat_landlords.insert("seat-root".to_string(), "owner-alice".to_string());
        PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: policy_gen,
            revoked: if beta_revoked {
                vec!["seat-beta".to_string()]
            } else {
                vec![]
            },
            contours: BTreeMap::new(),
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
            landlords: default_internal_landlords(false),
            seat_landlords,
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
            principals: vec![
                PrincipalBinding {
                    uid: my_uid.wrapping_add(1),
                    seat: "seat-root".to_string(),
                    execution_class: ExecutionClass::Owner,
                },
                PrincipalBinding {
                    uid: my_uid,
                    seat: "seat-alpha".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
                PrincipalBinding {
                    uid: my_uid.wrapping_add(2),
                    seat: "seat-beta".to_string(),
                    execution_class: ExecutionClass::IsolatedWorker,
                },
            ],
            reinstatements: if !beta_revoked && policy_gen >= 3 {
                vec![ReinstatementEntry {
                    seat: "seat-beta".to_string(),
                    expected_revocation_epoch: policy_gen - 2,
                }]
            } else {
                vec![]
            },
        }
    };

    let topo_path = scratch.path().join("topo.json");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec_pretty(&topo)?, 0o600)?;

    let mut pol_paths = Vec::new();
    for policy_gen in 1u64..=8 {
        let p = scratch.path().join(format!("pol-{policy_gen}.toml"));
        let beta_rev = policy_gen.is_multiple_of(2);
        write_mode(
            &p,
            toml::to_string_pretty(&make_pol(policy_gen, beta_rev))?.as_bytes(),
            0o600,
        )?;
        pol_paths.push(p);
    }
    compile_store(&topo_path, &pol_paths[0], &store_path)?;

    let done = Arc::new(AtomicBool::new(false));
    let reader_done = Arc::clone(&done);
    let reader_store = store_path.clone();
    let reader = std::thread::spawn(move || -> Result<usize, String> {
        let mut checks = 0usize;
        while !reader_done.load(Ordering::Acquire) || checks < 20 {
            let dec = authorize_delivery_for_peer(&reader_store, peer, "seat-beta", "req-conc");
            if dec.bound_generation == 0 {
                return Err(format!("unexpected unavailable decision: {dec:?}"));
            }
            let expected_revoked = dec.bound_generation.is_multiple_of(2);
            if expected_revoked {
                if dec.permitted || dec.refusal_code != Some(DeliveryRefusalCode::AccessDenied) {
                    return Err(format!(
                        "inconsistent revoked snapshot at gen {}: {dec:?}",
                        dec.bound_generation
                    ));
                }
            } else if !dec.permitted || dec.refusal_code.is_some() {
                return Err(format!(
                    "inconsistent active snapshot at gen {}: {dec:?}",
                    dec.bound_generation
                ));
            }
            let view = load_seat_from_store(&reader_store, peer)
                .map_err(|e| format!("load_seat_from_store failed during concurrent publish: {e:?}"))?;
            if view.caller.seat != "seat-alpha" {
                return Err("wrong caller seat".to_string());
            }
            checks += 1;
        }
        Ok(checks)
    });

    for p in &pol_paths[1..] {
        compile_store(&topo_path, p, &store_path)?;
    }
    done.store(true, Ordering::Release);
    let checks = reader.join().map_err(|_| "reader thread panicked")??;
    assert!(checks >= 20);

    Ok(())
}

proptest! {
    #[test]
    fn prop_hidden_graph_noninterference_and_bounds(
        n in 2usize..=16,
        obs_bits in prop::collection::vec(any::<u16>(), 16),
        msg_bits in prop::collection::vec(any::<u16>(), 16),
        extra_hidden in 1usize..=4,
    ) {
        let mut seats1 = Vec::with_capacity(n);
        let mut grants1 = Vec::new();
        for i in 0..n {
            let id = format!("seat-{:02}", i * 2 + 2);
            let sup = if i == 0 {
                None
            } else {
                let p = format!("seat-{:02}", (i - 1) * 2 + 2);
                grants1.push(GrantEntry {
                    from: id.clone(),
                    to: p.clone(),
                    observe: true,
                    message: true,
                });
                Some(p)
            };
            seats1.push(TopologySeat {
                id,
                supervisor: sup,
                class: if i == 0 { SeatClass::Operator } else { SeatClass::Worker },
            });
        }
        // Add random peer grants for seat index 1..n where message => observe
        let mut seen = std::collections::BTreeSet::new();
        for g in &grants1 {
            seen.insert((g.from.clone(), g.to.clone()));
        }
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let from = seats1[i].id.clone();
                let to = seats1[j].id.clone();
                if seen.contains(&(from.clone(), to.clone())) {
                    continue;
                }
                let obs = ((obs_bits[i] >> j) & 1) != 0;
                let msg = obs && (((msg_bits[i] >> j) & 1) != 0);
                if obs {
                    seen.insert((from.clone(), to.clone()));
                    grants1.push(GrantEntry { from, to, observe: true, message: msg });
                }
            }
        }

        let topo1 = TopologyExport {
            schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
            generation: 1,
            seats: seats1.clone(),
        };
        let mut prop_seat_ll = BTreeMap::new();
        prop_seat_ll.insert("seat-02".to_string(), "owner-alice".to_string());
        let pol1 = PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: 1,
            revoked: vec![],
            contours: BTreeMap::new(),
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
            landlords: default_internal_landlords(false),
            seat_landlords: prop_seat_ll,
            grants: grants1.clone(),
            gateways: vec![],
            principals: vec![],
            reinstatements: vec![],
        };
        let Ok(c1) = build_compiled_policy(&topo1, &pol1) else {
            return Err(TestCaseError::fail("valid graph 1 failed to compile"));
        };

        // Insert hidden seats with lexicographically interleaved IDs shifting indices,
        // and bump policy_generation to 2, without granting existing seats observe on them.
        let mut seats2 = seats1;
        let mut grants2 = grants1;
        for h in 0..extra_hidden {
            let hid = format!("seat-{:02}", h * 2 + 1);
            seats2.push(TopologySeat {
                id: hid.clone(),
                supervisor: Some("seat-02".to_string()),
                class: SeatClass::Worker,
            });
            grants2.push(GrantEntry {
                from: hid,
                to: "seat-02".to_string(),
                observe: true,
                message: true,
            });
        }
        let topo2 = TopologyExport {
            schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
            generation: 2,
            seats: seats2,
        };
        let pol2 = PulsePolicy {
            policy_generation: 2,
            grants: grants2,
            ..pol1
        };
        let Ok(c2) = build_compiled_policy(&topo2, &pol2) else {
            return Err(TestCaseError::fail("valid graph 2 failed to compile"));
        };

        for s1 in &c1.seats {
            let Some(v1) = &s1.view else {
                return Err(TestCaseError::fail("missing view in c1"));
            };
            let Some(s2) = c2.seats.iter().find(|s| s.id == s1.id) else {
                return Err(TestCaseError::fail("missing seat in c2"));
            };
            let Some(v2) = &s2.view else {
                return Err(TestCaseError::fail("missing view in c2"));
            };
            prop_assert_eq!(v1, v2);
            prop_assert!(v1.guide_block.len() <= MAX_GUIDE_BYTES);
            let guide_peer_count = v1.peers.len().min(MAX_GUIDE_PEERS);
            prop_assert!(guide_peer_count <= MAX_GUIDE_PEERS);

            let Ok(obs) = pulse_core::visibility::effective_observe_mask(&c1.graph, s1.index) else {
                return Err(TestCaseError::fail("observe mask failed"));
            };
            let Ok(msg) = pulse_core::routing::effective_message_mask(&c1.graph, s1.index) else {
                return Err(TestCaseError::fail("message mask failed"));
            };
            prop_assert_eq!(msg & !obs, 0);

            let Ok(chain) = pulse_core::supervision::escalation_chain(&c1.graph, s1.index) else {
                return Err(TestCaseError::fail("escalation chain failed"));
            };
            prop_assert!(chain.terminates_at_root);
            prop_assert!(chain.len >= 1 && chain.len <= c1.graph.seat_count);
            prop_assert_eq!(chain.hops[usize::from(chain.len) - 1], 0);
            prop_assert_eq!(c1.graph.supervisors[0], NO_SEAT);
        }
    }
}

fn verify_cooperative_direct_lock_contention_and_landlord_key()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("gate2-rem")?;
    let my_uid = VerifiedPeerUid::from_current_process()?;

    // 1. P0 #1: Root `same_uid_lead` with empty contours + direct landlord AND
    // unbound `Gateway` with direct landlord MUST preserve self direct provenance across
    // compile, Mode A store read, reconcile, gen-2 compile, and unrelated seat revocation.
    let topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![
            TopologySeat {
                id: "seat-lead-root".to_string(),
                supervisor: None,
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-gw-unbound".to_string(),
                supervisor: None,
                class: SeatClass::Gateway,
            },
            TopologySeat {
                id: "seat-other".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
        ],
    };
    let mut landlords = BTreeMap::new();
    landlords.insert(
        "owner-lead".to_string(),
        LandlordCardInput {
            display_name: "Lead Owner".to_string(),
            role: Some("Primary".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "lead-owner@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    landlords.insert(
        "owner-gw".to_string(),
        LandlordCardInput {
            display_name: "Gateway Owner".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Matrix,
                target: "@gw-owner:example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    landlords.insert(
        "owner-other".to_string(),
        LandlordCardInput {
            display_name: "Other Owner".to_string(),
            role: None,
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "other-owner@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut seat_landlords = BTreeMap::new();
    seat_landlords.insert("seat-lead-root".to_string(), "owner-lead".to_string());
    seat_landlords.insert("seat-gw-unbound".to_string(), "owner-gw".to_string());
    seat_landlords.insert("seat-other".to_string(), "owner-other".to_string());

    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords: landlords.clone(),
        seat_landlords: seat_landlords.clone(),
        grants: vec![],
        gateways: vec![],
        principals: vec![
            PrincipalBinding {
                uid: my_uid.as_raw(),
                seat: "seat-lead-root".to_string(),
                execution_class: ExecutionClass::SameUidLead,
            },
            PrincipalBinding {
                uid: my_uid.as_raw().wrapping_add(1),
                seat: "seat-other".to_string(),
                execution_class: ExecutionClass::Owner,
            },
        ],
        reinstatements: vec![],
    };

    let topo_path = scratch.path().join("topo.json");
    let pol1_path = scratch.path().join("pol1.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string(&pol1)?.as_bytes(), 0o600)?;

    compile_store(&topo_path, &pol1_path, &store_path)?;

    let check_direct_provenance = |store: &Path| -> Result<(), Box<dyn std::error::Error>> {
        let lead_mode_a = load_seat_from_store(store, my_uid)?;
        let lead_ll = lead_mode_a.landlord.as_ref().ok_or("lead landlord")?;
        assert!(!lead_ll.inherited);
        assert_eq!(lead_ll.source_seat.as_deref(), Some("seat-lead-root"));

        let lead_mode_b = load_and_verify_view(&store.join("principals/seat-lead-root/view.json"))?;
        let lead_b_ll = lead_mode_b.landlord.as_ref().ok_or("lead b landlord")?;
        assert!(!lead_b_ll.inherited);
        assert_eq!(lead_b_ll.source_seat.as_deref(), Some("seat-lead-root"));

        let gw_mode_b =
            load_and_verify_view(&store.join("principals/seat-gw-unbound/view.json"))?;
        let gw_ll = gw_mode_b.landlord.as_ref().ok_or("gw landlord")?;
        assert!(!gw_ll.inherited);
        assert_eq!(gw_ll.source_seat.as_deref(), Some("seat-gw-unbound"));
        Ok(())
    };

    check_direct_provenance(&store_path)?;
    reconcile_store(&store_path)?;
    check_direct_provenance(&store_path)?;

    // Gen-2 compile MUST reconcile and succeed without failing direct caller verification
    let mut pol2 = pol1.clone();
    pol2.policy_generation = 2;
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&pol2_path, toml::to_string(&pol2)?.as_bytes(), 0o600)?;
    let sum2 = compile_store(&topo_path, &pol2_path, &store_path)?;
    assert_eq!(sum2.active_generation, 2);
    check_direct_provenance(&store_path)?;

    // Unrelated seat revocation MUST NOT fail on direct cooperative callers
    let rev_ledger = revoke_seat(&store_path, "seat-other")?;
    assert_eq!(rev_ledger.revoked_seats, vec!["seat-other".to_string()]);
    check_direct_provenance(&store_path)?;

    // 2. P1 #2: Deleting `.store.lock` on a finalized store MUST cause BOTH writer paths
    // (`revoke_seat` and subsequent `compile_store`) to fail closed with `InputCustody`
    // WITHOUT silently recreating `.store.lock`!
    let lock_path = store_path.join(".store.lock");
    assert!(lock_path.is_file());
    fs::remove_file(&lock_path)?;
    assert!(!lock_path.exists());

    assert_eq!(
        revoke_seat(&store_path, "seat-lead-root").err(),
        Some(AppError::InputCustody)
    );
    assert!(
        !lock_path.exists(),
        "revoke_seat must not recreate missing .store.lock"
    );

    let mut pol3 = pol2;
    pol3.policy_generation = 3;
    pol3.revoked = vec!["seat-other".to_string()];
    let pol3_path = scratch.path().join("pol3.toml");
    write_mode(&pol3_path, toml::to_string(&pol3)?.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&topo_path, &pol3_path, &store_path).err(),
        Some(AppError::InputCustody)
    );
    assert!(
        !lock_path.exists(),
        "compile_store must not recreate missing .store.lock on finalized store"
    );

    // Explicit owner recovery via reconcile_store recreates `.store.lock`, unblocking gen-3 compile
    reconcile_store(&store_path)?;
    assert!(lock_path.is_file());
    let sum3 = compile_store(&topo_path, &pol3_path, &store_path)?;
    assert_eq!(sum3.active_generation, 3);
    check_direct_provenance(&store_path)?;

    // 2b. P1 #1 transaction-lifetime exclusion under mid-flight `.store.lock` unlink:
    // While an admitted writer holds `StoreLockGuard` (`dir_fd: LOCK_SH` + `.store.lock: LOCK_EX`),
    // externally unlinking `.store.lock` and launching `reconcile_store` MUST block on `dir_fd`
    // (cannot recreate `.store.lock` or sweep active staging artifacts!) until the writer drops
    // its `StoreLockGuard`.
    {
        let cur_before = fs::read(store_path.join("current.json"))?;
        let rev_before = fs::read(store_path.join("revocations.json"))?;
        let lead_view_before = fs::read(store_path.join("principals/seat-lead-root/view.json"))?;
        let gw_view_before = fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?;

        let store_dir = DirHandle::open_existing(&store_path, true)?;
        let old_ino = fs::symlink_metadata(&lock_path)?.ino();
        let active_writer_guard = store_dir.lock_exclusive_required(".store.lock")?;
        assert!(
            !store_dir.try_lock_dir_exclusive_nb()?,
            "active writer StoreLockGuard must retain dir_fd LOCK_SH blocking LOCK_EX"
        );

        // Simulate active staging artifact and external mid-transaction unlink of `.store.lock`.
        let active_stage = store_path.join(".current.json.tmp.999999.1");
        write_mode(&active_stage, b"{}", 0o600)?;
        fs::remove_file(&lock_path)?;
        assert!(!lock_path.exists());
        assert!(!store_dir.try_lock_dir_exclusive_nb()?);

        let rec_entered = Arc::new(Barrier::new(2));
        let rec_entered_t = Arc::clone(&rec_entered);
        let rec_done = Arc::new(AtomicBool::new(false));
        let rec_done_t = Arc::clone(&rec_done);
        let store_c = store_path.clone();
        let rec_handle = thread::spawn(move || {
            rec_entered_t.wait();
            let res = reconcile_store(&store_c);
            rec_done_t.store(true, Ordering::SeqCst);
            res
        });
        rec_entered.wait();
        for _ in 0..32 {
            thread::yield_now();
        }
        assert!(
            !rec_done.load(Ordering::SeqCst),
            "reconcile_store must not overlap active writer transaction"
        );
        assert!(
            !lock_path.exists(),
            "reconcile_store must not recreate .store.lock while writer holds dir_fd LOCK_SH"
        );
        assert!(
            active_stage.exists(),
            "reconcile_store must not sweep active writer staging artifact"
        );

        // Writer cleans up its own staging file and finishes transaction -> reconcile unblocks!
        fs::remove_file(&active_stage)?;
        drop(active_writer_guard);
        rec_handle.join().map_err(|_| "reconcile thread panicked")??;
        assert!(rec_done.load(Ordering::SeqCst));
        let new_ino = fs::symlink_metadata(&lock_path)?.ino();
        assert_ne!(old_ino, new_ino);
        assert_eq!(fs::symlink_metadata(&lock_path)?.nlink(), 1);
        assert_eq!(fs::read(store_path.join("current.json"))?, cur_before);
        assert_eq!(fs::read(store_path.join("revocations.json"))?, rev_before);
        assert_eq!(
            fs::read(store_path.join("principals/seat-lead-root/view.json"))?,
            lead_view_before
        );
        assert_eq!(
            fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?,
            gw_view_before
        );
    }

    // 2c. P2 deterministic post-open/pre-flock contention verification (zero sleeps!):
    // Synchronize via explicit post-open/pre-flock checkpoint proving BOTH `revoke_seat` and
    // gen-4 `compile_store` opened & validated `old_ino` before `.store.lock` is unlinked and
    // replaced with a distinct inode; post-acquisition `verify_locked_inode` MUST fail closed
    // with `InputCustody` while preserving generation, ledger, and managed views byte-for-byte!
    {
        let cur_before = fs::read(store_path.join("current.json"))?;
        let rev_before = fs::read(store_path.join("revocations.json"))?;
        let lead_view_before = fs::read(store_path.join("principals/seat-lead-root/view.json"))?;
        let gw_view_before = fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?;

        let store_dir = DirHandle::open_existing(&store_path, true)?;
        let old_ino = fs::symlink_metadata(&lock_path)?.ino();
        let ext_file_lock = store_dir.lock_file_only_for_test(".store.lock")?;
        let post_open = Arc::new(Barrier::new(2));
        let post_open_t = Arc::clone(&post_open);
        let store_c = store_path.clone();
        let waiter = thread::spawn(move || {
            revoke_seat_with_lock_hook(&store_c, "seat-lead-root", move || {
                post_open_t.wait();
            })
        });
        // Deterministic checkpoint: waiter has opened & validated `old_ino`, immediately before `flock`.
        post_open.wait();
        fs::remove_file(&lock_path)?;
        write_mode(&lock_path, b"", 0o600)?;
        let new_ino = fs::symlink_metadata(&lock_path)?.ino();
        assert_ne!(old_ino, new_ino);
        drop(ext_file_lock);
        let rev_res = waiter.join().map_err(|_| "revoke waiter panicked")?;
        assert_eq!(rev_res.err(), Some(AppError::InputCustody));
        assert_eq!(fs::read(store_path.join("current.json"))?, cur_before);
        assert_eq!(fs::read(store_path.join("revocations.json"))?, rev_before);
        assert_eq!(
            fs::read(store_path.join("principals/seat-lead-root/view.json"))?,
            lead_view_before
        );
        assert_eq!(
            fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?,
            gw_view_before
        );
        check_direct_provenance(&store_path)?;
    }

    {
        let mut pol4 = pol3.clone();
        pol4.policy_generation = 4;
        let pol4_path = scratch.path().join("pol4.toml");
        write_mode(&pol4_path, toml::to_string(&pol4)?.as_bytes(), 0o600)?;

        let cur_before = fs::read(store_path.join("current.json"))?;
        let rev_before = fs::read(store_path.join("revocations.json"))?;
        let lead_view_before = fs::read(store_path.join("principals/seat-lead-root/view.json"))?;
        let gw_view_before = fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?;

        let store_dir = DirHandle::open_existing(&store_path, true)?;
        let old_ino = fs::symlink_metadata(&lock_path)?.ino();
        let ext_file_lock = store_dir.lock_file_only_for_test(".store.lock")?;
        let post_open = Arc::new(Barrier::new(2));
        let post_open_t = Arc::clone(&post_open);
        let topo_c = topo_path.clone();
        let pol4_c = pol4_path.clone();
        let store_c = store_path.clone();
        let waiter = thread::spawn(move || {
            compile_store_with_lock_hook(&topo_c, &pol4_c, &store_c, move || {
                post_open_t.wait();
            })
        });
        post_open.wait();
        fs::remove_file(&lock_path)?;
        write_mode(&lock_path, b"", 0o600)?;
        let new_ino = fs::symlink_metadata(&lock_path)?.ino();
        assert_ne!(old_ino, new_ino);
        drop(ext_file_lock);
        let comp_res = waiter.join().map_err(|_| "compile waiter panicked")?;
        assert_eq!(comp_res.err(), Some(AppError::InputCustody));
        assert_eq!(fs::read(store_path.join("current.json"))?, cur_before);
        assert_eq!(fs::read(store_path.join("revocations.json"))?, rev_before);
        assert_eq!(
            fs::read(store_path.join("principals/seat-lead-root/view.json"))?,
            lead_view_before
        );
        assert_eq!(
            fs::read(store_path.join("principals/seat-gw-unbound/view.json"))?,
            gw_view_before
        );
    }

    // 2d. P1 #1 concurrent fresh bootstrap serialization (8 barrier-synchronized pairs):
    for iter in 0..8usize {
        let boot_store = scratch.path().join(format!("concurrent-boot-store-{iter}"));
        fs::create_dir_all(&boot_store)?;
        fs::set_permissions(&boot_store, fs::Permissions::from_mode(0o700))?;
        let barrier = Arc::new(Barrier::new(2));
        let mut handles = Vec::with_capacity(2);
        for _ in 0..2 {
            let b = Arc::clone(&barrier);
            let t = topo_path.clone();
            let p = pol1_path.clone();
            let s = boot_store.clone();
            handles.push(thread::spawn(move || {
                b.wait();
                compile_store(&t, &p, &s)
            }));
        }
        let mut results = Vec::with_capacity(2);
        for h in handles {
            results.push(h.join().map_err(|_| "bootstrap thread panicked")?);
        }
        let ok_count = results.iter().filter(|r| r.is_ok()).count();
        let rb_count = results
            .iter()
            .filter(|r| matches!(r, Err(AppError::GenerationRollback)))
            .count();
        assert_eq!(ok_count, 1, "iter {iter}: {results:?}");
        assert_eq!(rb_count, 1, "iter {iter}: {results:?}");
        assert_eq!(fs::symlink_metadata(boot_store.join(".store.lock"))?.nlink(), 1);
        check_direct_provenance(&boot_store)?;
    }

    // 2e. P3 orphan `.store.lock.init.<pid>.<seq>` EEXIST collision recovery fixture:
    // Pre-seed orphaned initializer files matching the next PID/sequence numbers; bootstrap
    // MUST retry with fresh sequence numbers, publish gen-1 cleanly, and sweep the orphans!
    {
        let orphan_store = scratch.path().join("orphan-init-collision-store");
        fs::create_dir_all(&orphan_store)?;
        fs::set_permissions(&orphan_store, fs::Permissions::from_mode(0o700))?;
        let pid = std::process::id();
        let seq = next_tmp_seq_for_test();
        let orphan0 = orphan_store.join(format!(".store.lock.init.{pid}.{seq}"));
        let orphan1 = orphan_store.join(format!(".store.lock.init.{pid}.{}", seq + 1));
        write_mode(&orphan0, b"", 0o600)?;
        write_mode(&orphan1, b"", 0o600)?;

        let sum = compile_store(&topo_path, &pol1_path, &orphan_store)?;
        assert_eq!(sum.active_generation, 1);
        assert!(orphan_store.join(".store.lock").is_file());
        assert_eq!(fs::symlink_metadata(orphan_store.join(".store.lock"))?.nlink(), 1);
        assert!(!orphan0.exists(), "orphan initializer 0 must be swept");
        assert!(!orphan1.exists(), "orphan initializer 1 must be swept");
        check_direct_provenance(&orphan_store)?;
    }

    // 3. P2 #5: Malformed `[landlords."bad..id"]` registry key returns deterministic `LandlordInvalid`
    // in BOTH `compile_store` and offline `simulate_route`.
    let bad_ll_pol_toml = r#"
schema = "pulse-policy/v1"
policy_generation = 1

[landlords."bad..id"]
display_name = "Bad Key Owner"
channels = [{ kind = "email", target = "bad-key@example.invalid", preferred = true }]

[seat_landlords]
seat-other = "bad..id"
"#;
    let bad_ll_pol_path = scratch.path().join("bad-ll-key.toml");
    let bad_ll_store = scratch.path().join("bad-ll-store");
    write_mode(&bad_ll_pol_path, bad_ll_pol_toml.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&topo_path, &bad_ll_pol_path, &bad_ll_store).err(),
        Some(AppError::LandlordInvalid)
    );
    assert_eq!(
        simulate_route(&topo_path, &bad_ll_pol_path, "seat-other", "seat-lead-root").err(),
        Some(AppError::LandlordInvalid)
    );

    Ok(())
}

#[test]
fn cp_gate2_remediation_cooperative_direct_lock_and_landlord_key()
-> Result<(), Box<dyn std::error::Error>> {
    verify_cooperative_direct_lock_contention_and_landlord_key()
}

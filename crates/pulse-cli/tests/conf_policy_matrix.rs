use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use proptest::prelude::*;
use pulse_cli::compiler::{
    authorize_delivery_for_peer, build_compiled_policy, compile_store, load_and_verify_view,
    load_seat_from_store, reconcile_store, revoke_seat, route_from_view,
};
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::schema::{
    CallerSummary, ChannelEndpoint, ChannelKind, DeliveryRefusalCode, DirectoryViewV1,
    ExecutionClass, GatewayBinding, GenerationMeta, GrantEntry, MAX_COMPILE_REVOCATIONS_BYTES,
    MAX_POLICY_FILE_BYTES, MetaSeatRecord, PeerEntryV1, PrincipalBinding, PulsePolicy, Readiness, ReinstatementEntry,
    RevocationLedger, SCHEMA_DIRECTORY_VIEW_V1, SCHEMA_DIRECTORY_VIEW_V2, SCHEMA_GENERATION_META,
    SCHEMA_PULSE_POLICY, SCHEMA_REVOCATIONS, SCHEMA_STORE_CURRENT, SCHEMA_TOPOLOGY_EXPORT,
    SeatClass, StoreCurrent, TopologyExport, TopologySeat, WireRouteMode,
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
    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours,
        domains,
        tools,
        channels: BTreeMap::new(),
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
    let single_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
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
    // Default omitted [channels] entry yields [curator_host(seat_id)]
    assert_eq!(
        alpha_peer.channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "seat-alpha".to_string(),
        }]
    );

    // Positive channel configuration: dual-channel priority order preserved (Matrix first,
    // CuratorHost second), Room ID with uppercase & port boundaries 1/65535, max 4 endpoints,
    // exact 128-byte Matrix target, and public Matrix gateway channels.
    let target_128 = format!("@{}:{}.example", "a".repeat(64), "b".repeat(54));
    assert_eq!(target_128.len(), 128);
    let mut chan_pol = policy.clone();
    chan_pol.channels.insert(
        "seat-root".to_string(),
        vec![
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@seat-root:fleet.example:1".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: "seat-root".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "!Room_Root-1:fleet.example:65535".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: target_128.clone(),
            },
        ],
    );
    chan_pol.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!AlphaRoom:fleet.example".to_string(),
        }],
    );
    chan_pol.gateways[0].channels = vec![ChannelEndpoint {
        kind: ChannelKind::Matrix,
        target: "!public-lobby:gateway.example".to_string(),
    }];
    let chan_compiled = build_compiled_policy(&topo, &chan_pol)?;
    let alpha_v = chan_compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-alpha")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing alpha view")?;
    // Priority order strictly preserved (Matrix first, CuratorHost second, then Room ID & 128B)
    assert_eq!(alpha_v.supervisor_channels.len(), 4);
    assert_eq!(alpha_v.supervisor_channels[0].kind, ChannelKind::Matrix);
    assert_eq!(
        alpha_v.supervisor_channels[0].target,
        "@seat-root:fleet.example:1"
    );
    assert_eq!(
        alpha_v.supervisor_channels[1].kind,
        ChannelKind::CuratorHost
    );
    assert_eq!(alpha_v.supervisor_channels[1].target, "seat-root");
    assert_eq!(alpha_v.supervisor_channels[3].target, target_128);
    let guest_v = chan_compiled
        .seats
        .iter()
        .find(|s| s.id == "seat-guest")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing guest view")?;
    assert_eq!(
        guest_v.gateway.as_ref().map(|g| g.channels.as_slice()),
        Some(
            &[ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "!public-lobby:gateway.example".to_string(),
            }][..]
        )
    );

    // Negative channel tests:
    // 1. Explicit empty [] fails
    let mut empty_ch = policy.clone();
    empty_ch.channels.insert("seat-alpha".to_string(), vec![]);
    assert_eq!(
        build_compiled_policy(&topo, &empty_ch).err(),
        Some(AppError::PolicyInvalid)
    );

    // 2. 5 endpoints (> MAX_CHANNELS_PER_SEAT=4) fails
    let mut five_ch = policy.clone();
    five_ch.channels.insert(
        "seat-alpha".to_string(),
        vec![
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: "seat-alpha".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a2:fleet.example".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a3:fleet.example".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a4:fleet.example".to_string(),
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
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@a1:fleet.example".to_string(),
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
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@ghost:fleet.example".to_string(),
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
        vec![ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "seat-root".to_string(),
        }],
    );
    assert_eq!(
        build_compiled_policy(&topo, &mismatch_host).err(),
        Some(AppError::PolicyInvalid)
    );
    let mut overlong_host = policy.clone();
    overlong_host.channels.insert(
        "seat-alpha".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "a".repeat(65),
        }],
    );
    assert_eq!(
        build_compiled_policy(&topo, &overlong_host).err(),
        Some(AppError::LabelInvalid)
    );

    // 6. Malformed Matrix targets: 129B, 64B DNS label, IPv4, ports 0/65536/08448,
    // control/ANSI/newlines/whitespace/URL delimiters/creds/traversal/single-label host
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
            vec![ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: bad.to_string(),
            }],
        );
        assert_eq!(
            build_compiled_policy(&topo, &bad_pol).err(),
            Some(AppError::PolicyInvalid),
            "expected PolicyInvalid for bad matrix target {bad:?}"
        );
    }

    // 7. Guest gateway channel rules: curator_host forbidden, internal seat ID substring
    // in localpart OR DNS server name forbidden, and public/private Matrix overlap forbidden!
    let mut gw_host = policy.clone();
    gw_host.gateways[0].channels = vec![ChannelEndpoint {
        kind: ChannelKind::CuratorHost,
        target: "seat-gw".to_string(),
    }];
    assert_eq!(
        build_compiled_policy(&topo, &gw_host).err(),
        Some(AppError::PolicyInvalid)
    );

    for leaky_gw in [
        "@seat-gw:public.example",
        "!SEAT-GW-help:public.example",
        "@help:seat-gw.public.example",
        "!help:seat-gw.public.example:8448",
        "@seat-alpha:public.example",
        "@help:seat-root.public.example",
    ] {
        let mut bad_gw = policy.clone();
        bad_gw.gateways[0].channels = vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: leaky_gw.to_string(),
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
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!Shared-Room:fleet.example".to_string(),
        }],
    );
    overlap_gw.gateways[0].channels = vec![ChannelEndpoint {
        kind: ChannelKind::Matrix,
        target: "!shared-room:fleet.example".to_string(),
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
    let mut channels: BTreeMap<String, Vec<ChannelEndpoint>> = BTreeMap::new();
    let mut grants = Vec::new();
    let mut gateways = Vec::new();
    let mut principals = Vec::new();

    // Seat layout:
    // 0: operator root
    // 1..=7: contour leads supervised by 0
    // 8..=15: gateways supervised by lead (i % 7 + 1)
    // 16..=23: guests bound to gateway (8 + (i - 16))
    // 24..=63: workers supervised by lead (1 + (i % 7))
    for i in 0..64usize {
        let id = format!("seat-{i:02}");
        let contour = format!("contour-{}", i % 8);
        contours.entry(contour).or_default().push(id.clone());

        if i % 3 == 1 {
            channels.insert(
                id.clone(),
                vec![
                    ChannelEndpoint {
                        kind: ChannelKind::Matrix,
                        target: format!("@s{i:02}:fleet.example"),
                    },
                    ChannelEndpoint {
                        kind: ChannelKind::CuratorHost,
                        target: id.clone(),
                    },
                ],
            );
        } else if i % 3 == 2 {
            channels.insert(
                id.clone(),
                vec![ChannelEndpoint {
                    kind: ChannelKind::Matrix,
                    target: format!("!room-{i:02}:fleet.example"),
                }],
            );
        }

        let (class, supervisor, exec_class) = if i == 0 {
            (SeatClass::Operator, None, ExecutionClass::Owner)
        } else if i <= 7 {
            (
                SeatClass::Lead,
                Some("seat-00".to_string()),
                ExecutionClass::IsolatedWorker,
            )
        } else if i <= 15 {
            let lead = format!("seat-{:02}", 1 + (i % 7));
            (SeatClass::Gateway, Some(lead), ExecutionClass::IsolatedWorker)
        } else if i <= 23 {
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
                channels: vec![ChannelEndpoint {
                    kind: ChannelKind::Matrix,
                    target: format!("!public-lobby-{:02}:gateway.example", i - 16),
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
        grants: grants.clone(),
        gateways: gateways.clone(),
        principals,
        reinstatements: vec![],
    };

    let compiled = build_compiled_policy(&topo, &policy)?;
    assert_eq!(compiled.seats.len(), 64);

    let expected_seat_channels = |seat_id: &str| -> Vec<ChannelEndpoint> {
        channels.get(seat_id).cloned().unwrap_or_else(|| {
            vec![ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: seat_id.to_string(),
            }]
        })
    };

    // Exhaustive oracle over all 64 x 64 = 4,096 pairs including channel projections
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
        if let Some(sup) = &c_view.supervisor {
            assert_eq!(c_view.supervisor_channels, expected_seat_channels(sup));
        } else {
            assert!(c_view.supervisor_channels.is_empty());
        }
        for peer in &c_view.peers {
            if peer.can_message {
                assert_eq!(peer.channels, expected_seat_channels(&peer.seat));
            } else {
                assert!(peer.channels.is_empty());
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
                    let expected_gw = gateways
                        .iter()
                        .find(|gw| gw.guest == c_seat.id)
                        .map(|gw| gw.channels.clone())
                        .ok_or("missing guest gateway binding")?;
                    assert_eq!(loc.channels, expected_gw);
                } else {
                    assert_eq!(loc.channels, expected_seat_channels(&t_seat.id));
                }
            }
        }
    }
    assert_eq!(pairs_checked, 4_096);

    // Unbound cooperative fallback withholding check: remove PrincipalBinding from seat-01
    // (same contour as seat-00; grant to cross-contour isolated seat-25) -> restricted peer & channels withheld!
    let mut coop_pol = policy.clone();
    coop_pol.principals.retain(|p| p.seat != "seat-01");
    coop_pol.contours.entry("contour-0".to_string()).or_default().push("seat-01".to_string());
    coop_pol.grants.push(GrantEntry {
        from: "seat-01".to_string(),
        to: "seat-25".to_string(),
        observe: true,
        message: true,
    });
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
    // plus an observe-only peer `seat-obs` for `seat-alpha`.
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
            "seat-obs".to_string(),
            "seat-rev".to_string(),
        ],
    );
    contours1.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);
    let mut channels1 = BTreeMap::new();
    channels1.insert(
        "seat-root".to_string(),
        vec![
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: "seat-root".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@root-ops:fleet.example".to_string(),
            },
        ],
    );
    channels1.insert(
        "seat-a-gw".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@gw-internal-a:private.example".to_string(),
        }],
    );
    channels1.insert(
        "seat-obs".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@obs-v1:private.example".to_string(),
        }],
    );
    channels1.insert(
        "seat-rev".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@rev-v1:private.example".to_string(),
        }],
    );
    let public_gw_channels = vec![ChannelEndpoint {
        kind: ChannelKind::Matrix,
        target: "!public-lobby:gateway.example".to_string(),
    }];
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec!["seat-rev".to_string()],
        contours: contours1,
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: channels1,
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
        ],
        reinstatements: vec![],
    };
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;

    let s1 = compile_store(&topo1_path, &pol1_path, &store_path)?;
    assert_eq!(s1.active_generation, 1);

    let alpha_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-alpha.json"))?;
    let alpha_prin1 = fs::read(store_path.join("principals/seat-alpha/view.json"))?;
    let guest_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-guest.json"))?;
    let guest_prin1 = fs::read(store_path.join("principals/seat-guest/view.json"))?;

    // Generation 2: insert hidden seats BEFORE and AFTER seat-alpha (shifting indices!),
    // mutate hidden seat channels AND observe-only peer `seat-obs` channels, bump
    // `policy_generation` to 2, and rebind `seat-guest` from `seat-a-gw` (< seat-guest) to
    // opposite-side `seat-z-gw` (> seat-guest) with different internal channels under the
    // IDENTICAL public alias `"gw-public"` and public Matrix channel!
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
    pol2.channels.insert(
        "seat-00-hidden".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@hidden-before:private.example".to_string(),
        }],
    );
    pol2.channels.insert(
        "seat-z-gw".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@gw-internal-z:private.example".to_string(),
        }],
    );
    pol2.channels.insert(
        "seat-zz-hidden".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@hidden-after:private.example".to_string(),
        }],
    );
    // Mutate observe-only peer `seat-obs` AND revoked seat `seat-rev` channels —
    // MUST NOT alter `seat-alpha` or `seat-guest` view bytes!
    pol2.channels.insert(
        "seat-obs".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@obs-v2-mutated:private.example".to_string(),
        }],
    );
    pol2.channels.insert(
        "seat-rev".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@rev-v2-mutated:private.example".to_string(),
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
    let guest_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-guest.json"))?;
    let guest_prin2 = fs::read(store_path.join("principals/seat-guest/view.json"))?;

    // Strong end-to-end byte-for-byte noninterference across re-indexing, gen bump,
    // hidden & observe-only channel mutations, and opposite-side gateway rebinding!
    assert_eq!(alpha_gen1, alpha_gen2);
    assert_eq!(alpha_prin1, alpha_prin2);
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
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: "seat-alpha".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@alpha-ops:fleet.example".to_string(),
            },
        ],
    );
    channels1.insert(
        "seat-peer".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!peer-room:fleet.example".to_string(),
        }],
    );
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: channels1,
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
            channels: vec![ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "!public-lobby:gateway.example".to_string(),
            }],
        }],
        principals: vec![],
        reinstatements: vec![],
    };

    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;

    // 1. Revoke supervisor seat-alpha -> clears BOTH supervisor AND supervisor_channels on seat-beta!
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
    assert!(beta_after_sup_rev.supervisor_channels.is_empty());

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
    let pol2_omit = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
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

    // 5b. End-to-end v1 -> v2 store upgrade preserving live revocation ledger continuity:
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
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@peer-v2:fleet.example".to_string(),
        }],
    );
    let v2_upgrade_pol_omit = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: v2_upgrade_channels,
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
    // Explicit live-epoch (1) reinstatement upgrades v1_store -> directory-view/v2 cleanly!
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
    assert_eq!(upgraded_lead.schema, SCHEMA_DIRECTORY_VIEW_V2);
    assert_eq!(upgraded_lead.peers.len(), 1);
    assert_eq!(upgraded_lead.peers[0].seat, "seat-peer");
    assert_eq!(
        upgraded_lead.peers[0].channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@peer-v2:fleet.example".to_string(),
        }]
    );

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

    let mut toml_buf = String::with_capacity(210_000);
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

    let view = load_seat_from_store(&store_path, peer)?;
    assert_eq!(view.caller.seat, "s01");
    assert_eq!(view.visible_peer_count, 62);
    assert!(view.guide_peers_truncated);

    let static_view = load_and_verify_view(&store_path.join("principals/s01/view.json"))?;
    assert_eq!(static_view, view);

    let dec = authorize_delivery_for_peer(&store_path, peer, "s63", "req-dense-64x64");
    assert!(dec.permitted);
    assert_eq!(dec.mode, Some(WireRouteMode::AskPeer));
    assert_eq!(dec.bound_generation, 1);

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
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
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

    // Fault-injected pre-commit rollback in `revoke_seat` (non-root filesystem fault check;
    // privilege-independent hook-injected rollback is also verified in `compiler::tests`):
    let store_ro = scratch.path().join("store-rev-rollback");
    compile_store(&topo1_path, &pol1_path, &store_ro)?;
    if my_uid != 0 {
        fs::set_permissions(&store_ro, fs::Permissions::from_mode(0o500))?;
        let ro_err = revoke_seat(&store_ro, "seat-beta").err();
        fs::set_permissions(&store_ro, fs::Permissions::from_mode(0o700))?;
        assert_eq!(ro_err, Some(AppError::AtomicPublishFailed));
        assert!(!store_ro.join("principals/seat-beta/.view.pending").exists());
        assert!(!store_ro.join("principals/seat-alpha/.view.pending").exists());
        assert!(load_and_verify_view(&store_ro.join("principals/seat-beta/view.json")).is_ok());
        assert!(load_and_verify_view(&store_ro.join("principals/seat-alpha/view.json")).is_ok());
    }

    // Privilege-independent view-first, marker-last ordering & error propagation check:
    // inside a writable (`0o700`) stale seat dir, place a directory at `view.json` (which makes
    // `unlinkat("view.json", 0)` fail with EISDIR/EPERM even as root!) alongside regular file
    // `.view.pending` (which WOULD unlink cleanly if marker-first were attempted).
    // `reconcile_store` MUST propagate the error AND preserve `.view.pending` intact!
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
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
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
    let make_pol = |policy_gen: u64, beta_revoked: bool| PulsePolicy {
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
        let pol1 = PulsePolicy {
            schema: SCHEMA_PULSE_POLICY.to_string(),
            policy_generation: 1,
            revoked: vec![],
            contours: BTreeMap::new(),
            domains: BTreeMap::new(),
            tools: BTreeMap::new(),
            channels: BTreeMap::new(),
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

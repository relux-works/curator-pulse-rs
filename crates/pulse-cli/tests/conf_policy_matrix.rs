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
    DeliveryRefusalCode, ExecutionClass, GatewayBinding, GrantEntry, MAX_POLICY_FILE_BYTES,
    PrincipalBinding, PulsePolicy, RevocationLedger, SCHEMA_PULSE_POLICY, SCHEMA_REVOCATIONS,
    SCHEMA_STORE_CURRENT, SCHEMA_TOPOLOGY_EXPORT, SeatClass, StoreCurrent, TopologyExport,
    TopologySeat, WireRouteMode,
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
        grants: vec![],
        gateways: vec![],
        principals: vec![],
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
        grants: grants.clone(),
        gateways,
        principals,
    };

    let compiled = build_compiled_policy(&topo, &policy)?;
    assert_eq!(compiled.seats.len(), 64);

    // Exhaustive oracle over all 64 x 64 = 4,096 pairs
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
            let expected_msg = c != t && explicit_obs[c_usize][t_usize] && explicit_msg[c_usize][t_usize];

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
                }
            }
        }
    }
    assert_eq!(pairs_checked, 4_096);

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

    let (topo1, pol1) = normative_spec001_fixtures();
    write_mode(&topo1_path, &serde_json::to_vec_pretty(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string_pretty(&pol1)?.as_bytes(), 0o600)?;

    let s1 = compile_store(&topo1_path, &pol1_path, &store_path)?;
    assert_eq!(s1.active_generation, 1);

    let alpha_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-alpha.json"))?;
    let guest_gen1 = fs::read(store_path.join("generations/gen-00000001/seats/seat-guest.json"))?;

    // Generation 2: insert hidden seats BEFORE and AFTER seat-alpha (shifting indices!),
    // bump policy_generation to 2, and rebind seat-guest to a NEW internal gateway seat-gw-b
    // under the SAME public alias "gw-public".
    let mut topo2 = topo1.clone();
    topo2.generation = 2;
    topo2.seats.push(TopologySeat {
        id: "seat-00-hidden".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    topo2.seats.push(TopologySeat {
        id: "seat-gw-b".to_string(),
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
    pol2.grants
        .retain(|g| !(g.from == "seat-guest" && g.to == "seat-gw"));
    pol2.grants.push(GrantEntry {
        from: "seat-00-hidden".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol2.grants.push(GrantEntry {
        from: "seat-gw-b".to_string(),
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
        to: "seat-gw-b".to_string(),
        observe: true,
        message: true,
    });
    pol2.gateways = vec![GatewayBinding {
        guest: "seat-guest".to_string(),
        gateway: "seat-gw-b".to_string(),
        alias: "gw-public".to_string(),
    }];

    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec_pretty(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string_pretty(&pol2)?.as_bytes(), 0o600)?;

    let s2 = compile_store(&topo2_path, &pol2_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);

    let alpha_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-alpha.json"))?;
    let guest_gen2 = fs::read(store_path.join("generations/gen-00000002/seats/seat-guest.json"))?;

    // Strong end-to-end byte-for-byte noninterference across re-indexing, gen bump, and gateway rebinding!
    assert_eq!(alpha_gen1, alpha_gen2);
    assert_eq!(guest_gen1, guest_gen2);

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
        ],
    };
    let pol1 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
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
        ],
        gateways: vec![],
        principals: vec![],
    };

    let topo1_path = scratch.path().join("topo1.json");
    let pol1_path = scratch.path().join("pol1.toml");
    write_mode(&topo1_path, &serde_json::to_vec(&topo1)?, 0o600)?;
    write_mode(&pol1_path, toml::to_string(&pol1)?.as_bytes(), 0o600)?;
    compile_store(&topo1_path, &pol1_path, &store_path)?;

    // Immediately revoke supervisor seat-alpha even before re-parenting seat-beta!
    let ledger = revoke_seat(&store_path, "seat-alpha")?;
    assert_eq!(ledger.revocation_epoch, 1);
    assert_eq!(ledger.revoked_seats, vec!["seat-alpha"]);

    // Tombstone immediately fails closed on per-principal view read
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-alpha/view.json")).err(),
        Some(AppError::Revoked)
    );

    // Un-reparented replacement compile fails cleanly without undoing revocation
    let mut bad_pol2 = pol1.clone();
    bad_pol2.policy_generation = 2;
    bad_pol2.revoked = vec!["seat-alpha".to_string()];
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

    // Valid Generation 2 removes seat-alpha and re-parents seat-beta -> old principal dir deleted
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
        ],
    };
    let pol2 = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 2,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        grants: vec![GrantEntry {
            from: "seat-beta".to_string(),
            to: "seat-root".to_string(),
            observe: true,
            message: true,
        }],
        gateways: vec![],
        principals: vec![],
    };
    let topo2_path = scratch.path().join("topo2.json");
    let pol2_path = scratch.path().join("pol2.toml");
    write_mode(&topo2_path, &serde_json::to_vec(&topo2)?, 0o600)?;
    write_mode(&pol2_path, toml::to_string(&pol2)?.as_bytes(), 0o600)?;
    let s2 = compile_store(&topo2_path, &pol2_path, &store_path)?;
    assert_eq!(s2.active_generation, 2);
    assert!(!store_path.join("principals/seat-alpha/view.json").exists());

    // Rollback to gen 1 refused
    assert_eq!(
        compile_store(&topo1_path, &pol1_path, &store_path).err(),
        Some(AppError::GenerationRollback)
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

    // Simulate crash immediately after `current.json` switched to Gen 2,
    // BEFORE live `revocations.json` and `principals/*/view.json` were renamed.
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

    // Even BEFORE reconcile_store runs, Mode A readers see a consistent Gen-2 snapshot!
    let view_alpha = load_seat_from_store(&store_a, peer)?;
    assert!(!view_alpha.peers.iter().any(|p| p.seat == "seat-beta"));
    let dec = authorize_delivery_for_peer(&store_a, peer, "seat-beta", "req-consistent");
    assert!(!dec.permitted);
    assert_eq!(dec.bound_generation, 2);
    assert_eq!(dec.revocation_epoch, 1);
    assert_eq!(dec.refusal_code, Some(DeliveryRefusalCode::AccessDenied));

    // Reconcile heals live revocations.json and principals/*/view.json idempotently
    reconcile_store(&store_a)?;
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
            grants: grants1.clone(),
            gateways: vec![],
            principals: vec![],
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

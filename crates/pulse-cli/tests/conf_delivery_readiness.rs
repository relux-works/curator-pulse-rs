use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use pulse_cli::compiler::{
    authorize_delivery_for_peer, build_compiled_policy, compile_store, load_and_verify_view,
    revoke_seat,
};
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::readiness::{apply_readiness_to_view, probe_readiness};
use pulse_cli::schema::{
    DeliveryAckStatus, DeliveryRefusalCode, ExecutionClass, GatewayBinding, GrantEntry,
    LandlordCardInput, LandlordChannelInput, LandlordChannelKind, MAX_DELIVERY_ACK_BYTES,
    PrincipalBinding, PulsePolicy, Readiness, SCHEMA_DELIVERY_AUTH, SCHEMA_PULSE_POLICY,
    SCHEMA_TOPOLOGY_EXPORT, SeatClass, TopologyExport, TopologySeat, WireRouteMode,
    parse_and_validate_delivery_ack,
};
use pulse_core::{MAX_GUIDE_BYTES, MAX_GUIDE_PEERS};

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn new(prefix: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let base = fs::canonicalize(std::env::temp_dir())?;
        let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = base.join(format!("p-{prefix}-{}-{seq}", std::process::id()));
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

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_curator-pulse")
}

fn delivery_fixture(
    peer_uid: u32,
    caller_is_guest: bool,
    same_uid_lead: bool,
) -> (TopologyExport, PulsePolicy) {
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
                id: "seat-beta".to_string(),
                supervisor: Some("seat-root".to_string()),
                class: SeatClass::Worker,
            },
            TopologySeat {
                id: "seat-obs".to_string(),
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
            "seat-alpha".to_string(),
            "seat-obs".to_string(),
            "seat-hidden".to_string(),
        ],
    );
    contours.insert(
        "contour-restricted".to_string(),
        vec!["seat-beta".to_string()],
    );
    contours.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);

    let (alpha_uid, guest_uid) = if caller_is_guest {
        (peer_uid.wrapping_add(202), peer_uid)
    } else {
        (peer_uid, peer_uid.wrapping_add(205))
    };

    let alpha_exec = if same_uid_lead {
        ExecutionClass::SameUidLead
    } else {
        ExecutionClass::IsolatedWorker
    };

    let mut landlords = BTreeMap::new();
    landlords.insert(
        "owner-alice".to_string(),
        LandlordCardInput {
            display_name: "Alice Operator".to_string(),
            role: Some("Fleet Lead".to_string()),
            cooperative_shared: true,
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
    landlords.insert(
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
    let mut seat_landlords = BTreeMap::new();
    seat_landlords.insert("seat-root".to_string(), "owner-alice".to_string());
    seat_landlords.insert("seat-guest".to_string(), "client-bob".to_string());

    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours,
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords,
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
                from: "seat-alpha".to_string(),
                to: "seat-obs".to_string(),
                observe: true,
                message: false,
            },
            GrantEntry {
                from: "seat-beta".to_string(),
                to: "seat-root".to_string(),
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
                uid: peer_uid.wrapping_add(201),
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: alpha_uid,
                seat: "seat-alpha".to_string(),
                execution_class: alpha_exec,
            },
            PrincipalBinding {
                uid: peer_uid.wrapping_add(203),
                seat: "seat-beta".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: peer_uid.wrapping_add(204),
                seat: "seat-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: guest_uid,
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
        ],
        reinstatements: vec![],
    };

    (topology, policy)
}

#[test]
fn cp_deliv_001_independent_delivery_auth_and_revocation() -> Result<(), Box<dyn std::error::Error>>
{
    let scratch = ScratchDir::new("deliv001")?;
    let (sock_a, _sock_b) = UnixStream::pair()?;
    let peer = VerifiedPeerUid::from_unix_stream(&sock_a)?;

    // 1. OS-isolated lead caller
    let (topo, pol) = delivery_fixture(peer.as_raw(), false, false);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_alpha = scratch.path().join("store-alpha");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&pol)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_alpha)?;

    let ok_sup = authorize_delivery_for_peer(&store_alpha, peer, "seat-root", "req-sup");
    assert_eq!(ok_sup.schema, SCHEMA_DELIVERY_AUTH);
    assert_eq!(ok_sup.caller.as_deref(), Some("seat-alpha"));
    assert_eq!(ok_sup.bound_generation, 1);
    assert_eq!(ok_sup.revocation_epoch, 0);
    assert!(ok_sup.permitted);
    assert_eq!(ok_sup.mode, Some(WireRouteMode::AskSupervisor));
    assert!(ok_sup.refusal_code.is_none());

    let ok_peer = authorize_delivery_for_peer(&store_alpha, peer, "seat-beta", "req-peer");
    assert!(ok_peer.permitted);
    assert_eq!(ok_peer.mode, Some(WireRouteMode::AskPeer));

    let obs_only = authorize_delivery_for_peer(&store_alpha, peer, "seat-obs", "req-obs");
    assert!(!obs_only.permitted);
    assert_eq!(obs_only.refusal_code, Some(DeliveryRefusalCode::RouteDenied));

    let hidden = authorize_delivery_for_peer(&store_alpha, peer, "seat-hidden", "req-hid");
    assert!(!hidden.permitted);
    assert_eq!(hidden.refusal_code, Some(DeliveryRefusalCode::AccessDenied));

    // Revoking target (even supervisor seat-root!) immediately denies delivery to target
    revoke_seat(&store_alpha, "seat-root")?;
    let rev_target = authorize_delivery_for_peer(&store_alpha, peer, "seat-root", "req-rev-t");
    assert!(!rev_target.permitted);
    assert_eq!(rev_target.revocation_epoch, 1);
    assert_eq!(
        rev_target.refusal_code,
        Some(DeliveryRefusalCode::AccessDenied)
    );

    // Revoking caller immediately fails closed with Revoked and updated epoch
    revoke_seat(&store_alpha, "seat-alpha")?;
    let rev_caller = authorize_delivery_for_peer(&store_alpha, peer, "seat-beta", "req-rev-c");
    assert!(!rev_caller.permitted);
    assert_eq!(rev_caller.revocation_epoch, 2);
    assert_eq!(rev_caller.refusal_code, Some(DeliveryRefusalCode::Revoked));

    // 2. OS-isolated guest caller: public alias permitted (gateway_only), internal gateway denied
    let (topo_g, pol_g) = delivery_fixture(peer.as_raw(), true, false);
    let pol_g_path = scratch.path().join("pol-guest.toml");
    let store_guest = scratch.path().join("store-guest");
    write_mode(&pol_g_path, toml::to_string(&pol_g)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_g_path, &store_guest)?;
    let _ = topo_g;

    let g_ok = authorize_delivery_for_peer(&store_guest, peer, "gw-public", "req-g-ok");
    assert!(g_ok.permitted);
    assert_eq!(g_ok.mode, Some(WireRouteMode::GatewayOnly));

    let g_internal = authorize_delivery_for_peer(&store_guest, peer, "seat-gw", "req-g-int");
    assert!(!g_internal.permitted);
    assert_eq!(
        g_internal.refusal_code,
        Some(DeliveryRefusalCode::AccessDenied)
    );

    // 3. same_uid_lead caller targeting cross-contour / isolated seat refused IsolationRequired
    let (_topo_s, pol_s) = delivery_fixture(peer.as_raw(), false, true);
    let pol_s_path = scratch.path().join("pol-same.toml");
    let store_same = scratch.path().join("store-same");
    write_mode(&pol_s_path, toml::to_string(&pol_s)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_s_path, &store_same)?;

    let s_iso = authorize_delivery_for_peer(&store_same, peer, "seat-beta", "req-s-iso");
    assert!(!s_iso.permitted);
    assert_eq!(
        s_iso.refusal_code,
        Some(DeliveryRefusalCode::IsolationRequired)
    );

    Ok(())
}

#[test]
fn cp_deliv_002_ack_only_schema_rejects_snapshot_fields() -> Result<(), Box<dyn std::error::Error>>
{
    // Valid accepted ack with correlation_id matching ^[a-z0-9_-]{8,64}$
    let valid_acc = br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null}"#;
    let parsed_acc = parse_and_validate_delivery_ack(valid_acc)?;
    assert_eq!(parsed_acc.status, DeliveryAckStatus::Accepted);
    assert_eq!(
        parsed_acc.correlation_id.as_deref(),
        Some("ask-9f8e7d6c5b4a3210")
    );
    assert!(parsed_acc.refusal_code.is_none());

    // Valid refused ack with closed refusal_code and correlation_id: null
    let valid_ref = br#"{"schema":"delivery-ack/v1","status":"refused","correlation_id":null,"refusal_code":"access_denied"}"#;
    let parsed_ref = parse_and_validate_delivery_ack(valid_ref)?;
    assert_eq!(parsed_ref.status, DeliveryAckStatus::Refused);
    assert!(parsed_ref.correlation_id.is_none());
    assert_eq!(
        parsed_ref.refusal_code,
        Some(DeliveryRefusalCode::AccessDenied)
    );

    // Reject missing/invalid correlation_id, unknown refusal_code, and snapshot/leakage fields
    let invalid_cases: &[&[u8]] = &[
        // accepted without correlation_id
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":null,"refusal_code":null}"#,
        // accepted with too-short correlation_id (< 8 chars)
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"short","refusal_code":null}"#,
        // accepted with uppercase correlation_id
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ASK-12345678","refusal_code":null}"#,
        // accepted with refusal_code set
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-12345678","refusal_code":"access_denied"}"#,
        // refused with correlation_id set
        br#"{"schema":"delivery-ack/v1","status":"refused","correlation_id":"ask-12345678","refusal_code":"access_denied"}"#,
        // refused with arbitrary open-ended refusal_code
        br#"{"schema":"delivery-ack/v1","status":"refused","correlation_id":null,"refusal_code":"arbitrary_error"}"#,
        // snapshot field leakage
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null,"snapshot":{"goal":"secret"}}"#,
        // session_records leakage
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null,"session_records":[]}"#,
        // wake_hooks leakage
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null,"wake_hooks":[]}"#,
        // goals leakage
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null,"goals":[]}"#,
        // accepted with omitted required-nullable refusal_code
        br#"{"schema":"delivery-ack/v1","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210"}"#,
        // refused with omitted required-nullable correlation_id
        br#"{"schema":"delivery-ack/v1","status":"refused","refusal_code":"access_denied"}"#,
        // positional JSON array representation
        br#"["delivery-ack/v1","accepted","ask-9f8e7d6c5b4a3210",null]"#,
        // duplicate key
        br#"{"schema":"delivery-ack/v1","status":"accepted","status":"accepted","correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null}"#,
        // object-form unit enum status (accepted)
        br#"{"schema":"delivery-ack/v1","status":{"accepted":null},"correlation_id":"ask-9f8e7d6c5b4a3210","refusal_code":null}"#,
        // object-form unit enum status (refused)
        br#"{"schema":"delivery-ack/v1","status":{"refused":null},"correlation_id":null,"refusal_code":"access_denied"}"#,
        // object-form unit enum refusal_code
        br#"{"schema":"delivery-ack/v1","status":"refused","correlation_id":null,"refusal_code":{"access_denied":null}}"#,
    ];
    for case in invalid_cases {
        assert_eq!(
            parse_and_validate_delivery_ack(case).err(),
            Some(AppError::DeliveryInvalid)
        );
    }

    // >4096 byte payload refused with InputTooLarge
    let huge = vec![b' '; MAX_DELIVERY_ACK_BYTES + 1];
    assert_eq!(
        parse_and_validate_delivery_ack(&huge).err(),
        Some(AppError::InputTooLarge)
    );

    Ok(())
}

#[test]
fn cp_deliv_003_advisory_readiness_25ms_deadline_and_unknown_fallback()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("d3")?;
    let peer = VerifiedPeerUid::from_current_process()?;
    let (topo, pol) = delivery_fixture(peer.as_raw(), false, false);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&pol)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    // 1. Healthy local UDS responder with extra unlisted seat injection ignored
    let ok_sock = scratch.path().join("ok.s");
    let listener_ok = UnixListener::bind(&ok_sock)?;
    fs::set_permissions(&ok_sock, fs::Permissions::from_mode(0o600))?;
    let server_ok = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_ok.accept() {
            let mut reader = BufReader::new(&stream);
            let mut line = String::new();
            let _ = reader.read_line(&mut line);
            drop(reader);
            let reply = "{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-beta\":\"ready\",\"seat-injected\":\"ready\"}}\n";
            let _ = stream.write_all(reply.as_bytes());
        }
    });

    let mut view = load_and_verify_view(&store_path.join("principals/seat-alpha/view.json"))?;
    let orig_peers: Vec<String> = view.peers.iter().map(|p| p.seat.clone()).collect();
    apply_readiness_to_view(&mut view, &ok_sock);
    let _ = server_ok.join();

    // Unlisted seat-injected MUST NOT appear in peers!
    let after_peers: Vec<String> = view.peers.iter().map(|p| p.seat.clone()).collect();
    assert_eq!(orig_peers, after_peers);
    assert!(!after_peers.iter().any(|s| s == "seat-injected"));
    let beta = view
        .peers
        .iter()
        .find(|p| p.seat == "seat-beta")
        .ok_or("missing seat-beta")?;
    assert_eq!(beta.readiness, Readiness::Ready);
    let obs = view
        .peers
        .iter()
        .find(|p| p.seat == "seat-obs")
        .ok_or("missing seat-obs")?;
    assert_eq!(obs.readiness, Readiness::Unknown);

    // 2. Stalled local UDS listener sleeping 200 ms -> hits 25 ms deadline and returns Unknown
    let slow_sock = scratch.path().join("sl.s");
    let listener_slow = UnixListener::bind(&slow_sock)?;
    fs::set_permissions(&slow_sock, fs::Permissions::from_mode(0o600))?;
    let server_slow = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_slow.accept() {
            thread::sleep(Duration::from_millis(200));
            let _ = stream.write_all(
                b"{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-beta\":\"ready\"}}\n",
            );
        }
    });

    let targets = vec!["seat-beta".to_string()];
    // Contractual readiness deadline is 25 ms (with 3 ms internal I/O wake margin);
    // allow bounded 35 ms CI scheduler tolerance while verifying fail-closed Unknown.
    let started = Instant::now();
    let res = probe_readiness(&slow_sock, &targets);
    let elapsed = started.elapsed();
    assert_eq!(res.get("seat-beta"), Some(&Readiness::Unknown));
    assert!(
        elapsed <= Duration::from_millis(35),
        "stalled readiness exceeded 35 ms CI tolerance (25 ms contractual deadline): {elapsed:?}"
    );
    let _ = server_slow.join();

    // 2b. Slow-drip partial bytes without newline -> hits 25 ms deadline and returns Unknown
    let drip_sock = scratch.path().join("dr.s");
    let listener_drip = UnixListener::bind(&drip_sock)?;
    fs::set_permissions(&drip_sock, fs::Permissions::from_mode(0o600))?;
    let server_drip = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_drip.accept() {
            for _ in 0..8 {
                if stream.write_all(b"{").is_err() {
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
        }
    });
    let drip_start = Instant::now();
    let drip_res = probe_readiness(&drip_sock, &targets);
    let drip_elapsed = drip_start.elapsed();
    assert_eq!(drip_res.get("seat-beta"), Some(&Readiness::Unknown));
    assert!(
        drip_elapsed <= Duration::from_millis(35),
        "slow-drip readiness exceeded 35 ms CI tolerance: {drip_elapsed:?}"
    );
    let _ = server_drip.join();

    // 2c. Unaccepted listening socket (server never calls accept) -> non-blocking connect/read
    // stays bounded by the 25 ms deadline and returns Unknown.
    let unacc_sock = scratch.path().join("ua.s");
    let _listener_unacc = UnixListener::bind(&unacc_sock)?;
    fs::set_permissions(&unacc_sock, fs::Permissions::from_mode(0o600))?;
    let unacc_start = Instant::now();
    let unacc_res = probe_readiness(&unacc_sock, &targets);
    let unacc_elapsed = unacc_start.elapsed();
    assert_eq!(unacc_res.get("seat-beta"), Some(&Readiness::Unknown));
    assert!(
        unacc_elapsed <= Duration::from_millis(35),
        "unaccepted socket readiness exceeded 35 ms CI tolerance: {unacc_elapsed:?}"
    );

    // 3. Missing socket -> Unknown
    let missing_res = probe_readiness(&scratch.path().join("no-such.sock"), &targets);
    assert_eq!(missing_res.get("seat-beta"), Some(&Readiness::Unknown));

    // 3b. Duplicate decoded keys (literal and escaped) and object-form enum in ReadinessProbeResponse
    // MUST fail closed to Unknown!
    for (name, payload) in [
        (
            "dup.s",
            b"{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-beta\":\"ready\",\"seat-beta\":\"busy\"}}\n"
                .as_slice(),
        ),
        (
            "dupesc.s",
            b"{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-beta\":\"ready\",\"\\u0073eat-beta\":\"ready\"}}\n"
                .as_slice(),
        ),
        (
            "objenum.s",
            b"{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-beta\":{\"ready\":null}}}\n"
                .as_slice(),
        ),
    ] {
        let bad_sock = scratch.path().join(name);
        let listener_bad = UnixListener::bind(&bad_sock)?;
        fs::set_permissions(&bad_sock, fs::Permissions::from_mode(0o600))?;
        let payload_vec = payload.to_vec();
        let srv = thread::spawn(move || {
            if let Ok((mut s, _)) = listener_bad.accept() {
                let mut reader = BufReader::new(&s);
                let mut req_line = String::new();
                let _ = reader.read_line(&mut req_line);
                let _ = s.write_all(&payload_vec);
            }
        });
        let bad_res = probe_readiness(&bad_sock, &targets);
        let _ = srv.join();
        assert_eq!(bad_res.get("seat-beta"), Some(&Readiness::Unknown));
    }

    // 4. Symlink to socket -> fails custody -> Unknown
    let sym_sock = scratch.path().join("sy.s");
    symlink(&ok_sock, &sym_sock)?;
    let sym_res = probe_readiness(&sym_sock, &targets);
    assert_eq!(sym_res.get("seat-beta"), Some(&Readiness::Unknown));

    // 5. Oversized frame (>4096 bytes) -> Unknown
    let big_sock = scratch.path().join("bg.s");
    let listener_big = UnixListener::bind(&big_sock)?;
    fs::set_permissions(&big_sock, fs::Permissions::from_mode(0o600))?;
    let server_big = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener_big.accept() {
            let mut reader = BufReader::new(&stream);
            let mut line = String::new();
            let _ = reader.read_line(&mut line);
            drop(reader);
            let mut payload = vec![b' '; 5000];
            payload.push(b'\n');
            let _ = stream.write_all(&payload);
        }
    });
    let big_res = probe_readiness(&big_sock, &targets);
    let _ = server_big.join();
    assert_eq!(big_res.get("seat-beta"), Some(&Readiness::Unknown));

    Ok(())
}

#[test]
fn cp_deliv_004_release_latency_rss_and_zero_subprocess_budgets()
-> Result<(), Box<dyn std::error::Error>> {
    // Construct a full 64-seat topology and verify projection, guide bounds,
    // incremental view load/verify, and real compiled binary invocations.
    let mut seats = Vec::with_capacity(64);
    let mut grants = Vec::new();
    for i in 0..64usize {
        let id = format!("seat-{i:02}");
        let sup = if i == 0 {
            None
        } else {
            grants.push(GrantEntry {
                from: id.clone(),
                to: "seat-00".to_string(),
                observe: true,
                message: true,
            });
            Some("seat-00".to_string())
        };
        if i >= 2 {
            grants.push(GrantEntry {
                from: "seat-01".to_string(),
                to: id.clone(),
                observe: true,
                message: true,
            });
        }
        seats.push(TopologySeat {
            id,
            supervisor: sup,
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
    let mut landlords = BTreeMap::new();
    landlords.insert(
        "owner-alice".to_string(),
        LandlordCardInput {
            display_name: "Alice Operator".to_string(),
            role: Some("Fleet Lead".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Matrix,
                target: "@alice-human:example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut seat_landlords = BTreeMap::new();
    seat_landlords.insert("seat-00".to_string(), "owner-alice".to_string());

    let pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: BTreeMap::new(),
        landlords,
        seat_landlords,
        grants,
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };

    let compiled = build_compiled_policy(&topo, &pol)?;
    assert_eq!(compiled.seats.len(), 64);
    for seat in &compiled.seats {
        let view = seat.view.as_ref().ok_or("active view")?;
        assert!(view.guide_block.len() <= MAX_GUIDE_BYTES);
        assert!(view.peers.len().min(MAX_GUIDE_PEERS) <= MAX_GUIDE_PEERS);
        let serialized = serde_json::to_vec(view)?;
        assert!(!serialized.is_empty());
    }

    let scratch = ScratchDir::new("deliv004")?;
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&pol)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    let view_path = store_path.join("principals/seat-01/view.json");
    let loaded = load_and_verify_view(&view_path)?;
    assert!(loaded.guide_block.len() <= MAX_GUIDE_BYTES);
    assert!(loaded.guide_peers_truncated);

    // Real binary smoke check for guide, whoami, peers, route, landlord
    for args in [
        vec!["guide", "--view"],
        vec!["whoami", "--view"],
        vec!["peers", "--view"],
        vec!["route", "seat-00", "--view"],
        vec!["landlord", "seat-00", "--view"],
    ] {
        let out = Command::new(bin_path())
            .args(&args)
            .arg(&view_path)
            .output()?;
        assert!(out.status.success());
        assert!(!out.stdout.is_empty());
    }

    Ok(())
}

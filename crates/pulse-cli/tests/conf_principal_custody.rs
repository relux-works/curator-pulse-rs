use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use pulse_cli::compiler::{
    authorize_delivery_for_peer, build_compiled_policy, compile_store, load_and_verify_view,
    load_seat_from_store, reconcile_store, revoke_seat,
};
use pulse_cli::custody::read_regular_file_anchored;
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::schema::{
    AttachmentRequest, AttachmentResponse, AttachmentStatus, ChannelEndpointInput, ChannelKind,
    DeliveryRefusalCode, ExecutionClass, GatewayBinding, GrantEntry, LandlordCardInput,
    LandlordChannelInput, LandlordChannelKind, MAX_POLICY_FILE_BYTES,
    PROTOCOL_ATTACHMENT_PROVIDER, PrincipalBinding, PulsePolicy, SCHEMA_PULSE_POLICY,
    SCHEMA_TOPOLOGY_EXPORT, SLOT_DIRECTORY, SeatClass, TopologyExport, TopologySeat,
};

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

fn build_fixture(my_uid: u32, alpha_exec: ExecutionClass) -> (TopologyExport, PulsePolicy) {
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
        vec!["seat-root".to_string(), "seat-alpha".to_string()],
    );
    contours.insert(
        "contour-restricted".to_string(),
        vec!["seat-restricted".to_string(), "seat-hidden".to_string()],
    );
    contours.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);

    let owner_uid = my_uid.wrapping_add(101);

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
                uid: owner_uid,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: my_uid,
                seat: "seat-alpha".to_string(),
                execution_class: alpha_exec,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(102),
                seat: "seat-restricted".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(105),
                seat: "seat-hidden".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(103),
                seat: "seat-gw".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: my_uid.wrapping_add(104),
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
        ],
        reinstatements: vec![],
    };
    (topology, policy)
}

#[test]
fn cp_auth_001_ambient_env_cwd_arg_spoofing_ignored_and_refused()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("auth001")?;
    let my_uid = VerifiedPeerUid::from_current_process()?.as_raw();
    let (topo, policy) = build_fixture(my_uid, ExecutionClass::IsolatedWorker);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    let alpha_view = store_path.join("principals/seat-alpha/view.json");
    let alt_cwd = scratch.path().join("seat-root");
    fs::create_dir_all(&alt_cwd)?;

    // Ambient env vars and CWD carry zero authorization weight
    let out = Command::new(bin_path())
        .args(["whoami", "--view"])
        .arg(&alpha_view)
        .current_dir(&alt_cwd)
        .env("CURATOR_PULSE_AGENT", "seat-root")
        .env("A2A_AGENT", "seat-root")
        .env("USER", "seat-root")
        .output()?;
    assert!(out.status.success());
    let val: serde_json::Value = serde_json::from_slice(&out.stdout)?;
    assert_eq!(val["caller"]["seat"], "seat-alpha");

    // Missing --view/--store refuses with exit 2 even when ambient env vars are set
    let out_missing = Command::new(bin_path())
        .args(["whoami"])
        .env("CURATOR_PULSE_AGENT", "seat-root")
        .env("A2A_AGENT", "seat-root")
        .output()?;
    assert_eq!(out_missing.status.code(), Some(2));
    assert!(out_missing.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&out_missing.stderr), "ERR usage\n");

    // Authoritative --caller-uid or --seat flags on agent commands are refused (exit 2)
    for bad_args in [
        vec![
            "whoami".to_string(),
            "--caller-uid".to_string(),
            "0".to_string(),
            "--store".to_string(),
            store_path.to_string_lossy().into_owned(),
        ],
        vec![
            "whoami".to_string(),
            "--seat".to_string(),
            "seat-root".to_string(),
            "--store".to_string(),
            store_path.to_string_lossy().into_owned(),
        ],
        vec![
            "route".to_string(),
            "seat-root".to_string(),
            "--caller-uid".to_string(),
            "0".to_string(),
            "--view".to_string(),
            alpha_view.to_string_lossy().into_owned(),
        ],
        vec![
            "landlord".to_string(),
            "seat-root".to_string(),
            "--caller-uid".to_string(),
            "0".to_string(),
            "--view".to_string(),
            alpha_view.to_string_lossy().into_owned(),
        ],
    ] {
        let out_bad = Command::new(bin_path()).args(&bad_args).output()?;
        assert_eq!(out_bad.status.code(), Some(2));
        assert!(out_bad.stdout.is_empty());
        assert_eq!(String::from_utf8_lossy(&out_bad.stderr), "ERR usage\n");
    }

    // Spoofing AttachmentRequest.seat does not authorize a revoked view
    revoke_seat(&store_path, "seat-alpha")?;
    let mut params = BTreeMap::new();
    params.insert("view".to_string(), alpha_view.to_string_lossy().into_owned());
    let req = AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "prepare".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "seat-root".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params,
    };
    let mut child = Command::new(bin_path())
        .arg("attach-provider")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(&serde_json::to_vec(&req)?)?;
    }
    let attach_out = child.wait_with_output()?;
    assert!(attach_out.status.success());
    let resp: AttachmentResponse = serde_json::from_slice(&attach_out.stdout)?;
    assert_eq!(resp.status, AttachmentStatus::Unavailable);
    assert_eq!(
        resp.error.as_ref().map(|e| e.code.as_str()),
        Some("view_revoked")
    );
    assert!(resp.env.is_empty());

    Ok(())
}

#[test]
fn cp_auth_002_peercred_uds_and_dirfd_custody_checks() -> Result<(), Box<dyn std::error::Error>> {
    let cur_uid = VerifiedPeerUid::from_current_process()?;

    // Real UnixStream::pair LOCAL_PEERCRED / SO_PEERCRED verification
    let (s_a, s_b) = UnixStream::pair()?;
    assert_eq!(VerifiedPeerUid::from_unix_stream(&s_a)?, cur_uid);
    assert_eq!(VerifiedPeerUid::from_unix_stream(&s_b)?, cur_uid);

    // Real connected UnixListener / UnixStream peercred verification
    let scratch = ScratchDir::new("a2")?;
    let sock_path = scratch.path().join("p.s");
    let listener = UnixListener::bind(&sock_path)?;
    let client = UnixStream::connect(&sock_path)?;
    let (server, _) = listener.accept()?;
    assert_eq!(VerifiedPeerUid::from_unix_stream(&server)?, cur_uid);
    assert_eq!(VerifiedPeerUid::from_unix_stream(&client)?, cur_uid);

    // Descriptor-anchored dirfd/openat/O_NOFOLLOW/fstat custody checks
    let real_dir = scratch.path().join("real");
    fs::create_dir_all(&real_dir)?;
    fs::set_permissions(&real_dir, fs::Permissions::from_mode(0o700))?;
    let real_file = real_dir.join("data.json");
    write_mode(&real_file, b"{}", 0o600)?;

    // Valid anchored read succeeds
    assert_eq!(read_regular_file_anchored(&real_file, 1024, true)?, b"{}");

    // Intermediate symlink refused
    let sym_dir = scratch.path().join("symdir");
    symlink(&real_dir, &sym_dir)?;
    assert_eq!(
        read_regular_file_anchored(&sym_dir.join("data.json"), 1024, false).err(),
        Some(AppError::InputCustody)
    );

    // Final symlink refused
    let sym_file = real_dir.join("link.json");
    symlink(&real_file, &sym_file)?;
    assert_eq!(
        read_regular_file_anchored(&sym_file, 1024, false).err(),
        Some(AppError::InputCustody)
    );

    // Group-writable and world-writable regular files refused
    let gw_file = real_dir.join("gw.json");
    write_mode(&gw_file, b"{}", 0o660)?;
    assert_eq!(
        read_regular_file_anchored(&gw_file, 1024, false).err(),
        Some(AppError::InputCustody)
    );
    let ww_file = real_dir.join("ww.json");
    write_mode(&ww_file, b"{}", 0o666)?;
    assert_eq!(
        read_regular_file_anchored(&ww_file, 1024, false).err(),
        Some(AppError::InputCustody)
    );

    // Group-writable parent directory refused
    let bad_dir = scratch.path().join("bad-parent");
    fs::create_dir_all(&bad_dir)?;
    fs::set_permissions(&bad_dir, fs::Permissions::from_mode(0o770))?;
    let inner_file = bad_dir.join("ok.json");
    write_mode(&inner_file, b"{}", 0o600)?;
    assert_eq!(
        read_regular_file_anchored(&inner_file, 1024, false).err(),
        Some(AppError::InputCustody)
    );

    // >256 KiB payload refused with InputTooLarge
    let big_file = real_dir.join("big.json");
    write_mode(&big_file, &vec![b'x'; MAX_POLICY_FILE_BYTES + 1], 0o600)?;
    assert_eq!(
        read_regular_file_anchored(&big_file, MAX_POLICY_FILE_BYTES, false).err(),
        Some(AppError::InputTooLarge)
    );

    Ok(())
}

#[test]
fn cp_auth_003_execution_class_isolation_and_ambiguous_denial()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("auth003")?;
    let (sock_a, _sock_b) = UnixStream::pair()?;
    let peer = VerifiedPeerUid::from_unix_stream(&sock_a)?;
    let my_uid = peer.as_raw();

    // 1. same_uid_lead discloses adversarial_isolation: false, withholds restricted
    // directory discovery, refuses restricted cross-contour delivery (IsolationRequired),
    // and keeps ungranted hidden seats indistinguishable (AccessDenied).
    let (topo, policy) = build_fixture(my_uid, ExecutionClass::SameUidLead);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_same = scratch.path().join("store-same");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_same)?;

    let view = load_seat_from_store(&store_same, peer)?;
    assert_eq!(view.caller.trust_boundary, "same_uid_cooperative");
    assert!(!view.caller.adversarial_isolation);
    assert!(!view.peers.iter().any(|p| p.seat == "seat-restricted"));
    assert!(!view.guide_block.contains("seat-restricted"));
    assert_eq!(view.visible_peer_count, 0);

    let static_same = load_and_verify_view(&store_same.join("principals/seat-alpha/view.json"))?;
    assert!(!static_same.peers.iter().any(|p| p.seat == "seat-restricted"));
    assert!(!static_same.guide_block.contains("seat-restricted"));

    let cross_contour = authorize_delivery_for_peer(&store_same, peer, "seat-restricted", "req-1");
    assert!(!cross_contour.permitted);
    assert_eq!(
        cross_contour.refusal_code,
        Some(DeliveryRefusalCode::IsolationRequired)
    );

    let hidden_refusal = authorize_delivery_for_peer(&store_same, peer, "seat-hidden", "req-hid");
    assert!(!hidden_refusal.permitted);
    assert_eq!(
        hidden_refusal.refusal_code,
        Some(DeliveryRefusalCode::AccessDenied)
    );

    // Same-contour cooperative delivery to owner succeeds when granted
    let same_contour = authorize_delivery_for_peer(&store_same, peer, "seat-root", "req-2");
    assert!(same_contour.permitted);

    // 1b. OS-isolated worker with distinct UID CAN discover & deliver to granted cross-contour seat,
    // while ungranted hidden seats remain denied.
    let (topo_iso, pol_iso) = build_fixture(my_uid, ExecutionClass::IsolatedWorker);
    let pol_iso_path = scratch.path().join("pol-iso.toml");
    let store_iso = scratch.path().join("store-iso");
    write_mode(&pol_iso_path, toml::to_string(&pol_iso)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_iso_path, &store_iso)?;
    let _ = topo_iso;

    let iso_view = load_seat_from_store(&store_iso, peer)?;
    assert_eq!(iso_view.caller.trust_boundary, "os_uid_isolated");
    assert!(iso_view.caller.adversarial_isolation);
    assert!(iso_view.peers.iter().any(|p| p.seat == "seat-restricted"));
    assert!(iso_view.guide_block.contains("seat-restricted"));
    assert!(!iso_view.peers.iter().any(|p| p.seat == "seat-hidden"));
    let iso_deliv = authorize_delivery_for_peer(&store_iso, peer, "seat-restricted", "req-iso");
    assert!(iso_deliv.permitted);
    let iso_hidden = authorize_delivery_for_peer(&store_iso, peer, "seat-hidden", "req-iso-hid");
    assert!(!iso_hidden.permitted);
    assert_eq!(
        iso_hidden.refusal_code,
        Some(DeliveryRefusalCode::AccessDenied)
    );

    // 1c. Unbound cooperative fallback (no PrincipalBinding on seat-alpha, classified as
    // same_uid_cooperative) MUST withhold restricted cross-contour, isolated, gateway, and
    // guest targets (and their channels!) identically to explicit same_uid_lead.
    let (mut topo_unbound, mut pol_unbound) = build_fixture(my_uid, ExecutionClass::SameUidLead);
    topo_unbound.seats.push(TopologySeat {
        id: "seat-cross-unbound".to_string(),
        supervisor: Some("seat-root".to_string()),
        class: SeatClass::Worker,
    });
    pol_unbound
        .contours
        .entry("contour-restricted".to_string())
        .or_default()
        .push("seat-cross-unbound".to_string());
    pol_unbound.principals.retain(|p| p.seat != "seat-alpha");
    pol_unbound.principals.push(PrincipalBinding {
        uid: my_uid.wrapping_add(106),
        seat: "seat-cross-unbound".to_string(),
        execution_class: ExecutionClass::IsolatedWorker,
    });
    pol_unbound.grants.push(GrantEntry {
        from: "seat-cross-unbound".to_string(),
        to: "seat-root".to_string(),
        observe: true,
        message: true,
    });
    pol_unbound.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-cross-unbound".to_string(),
        observe: true,
        message: true,
    });
    pol_unbound.grants.push(GrantEntry {
        from: "seat-alpha".to_string(),
        to: "seat-gw".to_string(),
        observe: true,
        message: true,
    });
    pol_unbound.channels.insert(
        "seat-restricted".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@restricted:secret.example".to_string(),
            preferred: true,
        }],
    );
    pol_unbound.channels.insert(
        "seat-gw".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@gateway-priv:secret.example".to_string(),
            preferred: true,
        }],
    );
    pol_unbound.channels.insert(
        "seat-cross-unbound".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@cross-priv:secret.example".to_string(),
            preferred: true,
        }],
    );
    let topo_unbound_path = scratch.path().join("topo-unbound.json");
    let pol_unbound_path = scratch.path().join("pol-unbound.toml");
    let store_unbound = scratch.path().join("store-unbound");
    write_mode(&topo_unbound_path, &serde_json::to_vec(&topo_unbound)?, 0o600)?;
    write_mode(
        &pol_unbound_path,
        toml::to_string(&pol_unbound)?.as_bytes(),
        0o600,
    )?;
    compile_store(&topo_unbound_path, &pol_unbound_path, &store_unbound)?;

    let unbound_view_path = store_unbound.join("principals/seat-alpha/view.json");
    let raw_unbound = fs::read_to_string(&unbound_view_path)?;
    assert!(!raw_unbound.contains("seat-restricted"));
    assert!(!raw_unbound.contains("seat-cross-unbound"));
    assert!(!raw_unbound.contains("seat-gw"));
    assert!(!raw_unbound.contains("secret.example"));
    let unbound_view = load_and_verify_view(&unbound_view_path)?;
    assert_eq!(unbound_view.caller.trust_boundary, "same_uid_cooperative");
    assert!(!unbound_view.caller.adversarial_isolation);
    assert_eq!(unbound_view.supervisor.as_deref(), Some("seat-root"));
    assert_eq!(unbound_view.visible_peer_count, 0);
    assert!(unbound_view.peers.is_empty());

    // 1d. Purely cross-contour withholding on unbound cooperative lead even when target is NOT isolated
    let pure_cross_topo = TopologyExport {
        schema: SCHEMA_TOPOLOGY_EXPORT.to_string(),
        generation: 1,
        seats: vec![
            TopologySeat {
                id: "seat-root-a".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-root-b".to_string(),
                supervisor: None,
                class: SeatClass::Operator,
            },
            TopologySeat {
                id: "seat-lead-a".to_string(),
                supervisor: Some("seat-root-a".to_string()),
                class: SeatClass::Lead,
            },
            TopologySeat {
                id: "seat-worker-b".to_string(),
                supervisor: Some("seat-root-b".to_string()),
                class: SeatClass::Worker,
            },
        ],
    };
    let mut pure_contours = BTreeMap::new();
    pure_contours.insert(
        "contour-a".to_string(),
        vec!["seat-root-a".to_string(), "seat-lead-a".to_string()],
    );
    pure_contours.insert(
        "contour-b".to_string(),
        vec!["seat-root-b".to_string(), "seat-worker-b".to_string()],
    );
    let mut pure_channels = BTreeMap::new();
    pure_channels.insert(
        "seat-worker-b".to_string(),
        vec![ChannelEndpointInput {
            kind: ChannelKind::Matrix,
            target: "@worker-b:contour-b.example".to_string(),
            preferred: true,
        }],
    );
    let mut pure_landlords = BTreeMap::new();
    pure_landlords.insert(
        "owner-alpha".to_string(),
        LandlordCardInput {
            display_name: "Alpha Owner".to_string(),
            role: Some("Contour A Lead".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "alpha-owner@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    pure_landlords.insert(
        "owner-beta".to_string(),
        LandlordCardInput {
            display_name: "Beta Owner".to_string(),
            role: Some("Contour B Lead".to_string()),
            cooperative_shared: false,
            channels: vec![LandlordChannelInput {
                kind: LandlordChannelKind::Email,
                target: "beta-owner@example.invalid".to_string(),
                preferred: true,
            }],
        },
    );
    let mut pure_seat_landlords = BTreeMap::new();
    pure_seat_landlords.insert("seat-root-a".to_string(), "owner-alpha".to_string());
    pure_seat_landlords.insert("seat-root-b".to_string(), "owner-beta".to_string());
    let pure_cross_pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: pure_contours,
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels: pure_channels,
        landlords: pure_landlords,
        seat_landlords: pure_seat_landlords,
        grants: vec![
            GrantEntry {
                from: "seat-lead-a".to_string(),
                to: "seat-root-a".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-lead-a".to_string(),
                to: "seat-worker-b".to_string(),
                observe: true,
                message: true,
            },
            GrantEntry {
                from: "seat-worker-b".to_string(),
                to: "seat-root-b".to_string(),
                observe: true,
                message: true,
            },
        ],
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    let compiled_pure = build_compiled_policy(&pure_cross_topo, &pure_cross_pol)?;
    let lead_a_view = compiled_pure
        .seats
        .iter()
        .find(|s| s.id == "seat-lead-a")
        .and_then(|s| s.view.as_ref())
        .ok_or("missing lead-a view")?;
    assert_eq!(lead_a_view.caller.trust_boundary, "same_uid_cooperative");
    assert!(lead_a_view.peers.is_empty());
    assert!(!lead_a_view.guide_block.contains("seat-worker-b"));

    // 2. Duplicate UID across two isolated_worker/guest principals refuses CallerAmbiguous
    let mut dup_pol = policy.clone();
    dup_pol.principals[1].execution_class = ExecutionClass::IsolatedWorker;
    dup_pol.principals[2].uid = my_uid;
    assert_eq!(
        build_compiled_policy(&topo, &dup_pol).err(),
        Some(AppError::CallerAmbiguous)
    );

    // 3. Unmapped UID refuses CallerUnknown
    let mut unmapped_pol = policy;
    unmapped_pol.principals[1].uid = my_uid.wrapping_add(777);
    let unmapped_path = scratch.path().join("pol-unmapped.toml");
    let store_unmapped = scratch.path().join("store-unmapped");
    write_mode(
        &unmapped_path,
        toml::to_string(&unmapped_pol)?.as_bytes(),
        0o600,
    )?;
    compile_store(&topo_path, &unmapped_path, &store_unmapped)?;

    assert_eq!(
        load_seat_from_store(&store_unmapped, peer).err(),
        Some(AppError::CallerUnknown)
    );
    let dec = authorize_delivery_for_peer(&store_unmapped, peer, "seat-root", "req-3");
    assert!(!dec.permitted);
    assert_eq!(dec.refusal_code, Some(DeliveryRefusalCode::CallerUnknown));

    Ok(())
}

#[test]
fn cp_auth_004_symlink_traversal_and_revocation_fail_closed()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("auth004")?;
    let my_uid = VerifiedPeerUid::from_current_process()?.as_raw();
    let (topo, policy) = build_fixture(my_uid, ExecutionClass::IsolatedWorker);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    // Per-principal view directory contains strictly ONLY view.json (zero sibling files/manifests)
    let alpha_dir = store_path.join("principals/seat-alpha");
    let mut entries: Vec<String> = fs::read_dir(&alpha_dir)?
        .map(|e| Ok(e?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<_, std::io::Error>>()?;
    entries.sort();
    assert_eq!(entries, vec!["view.json".to_string()]);

    // Path traversal targets and paths refused before open
    assert_eq!(
        read_regular_file_anchored(&alpha_dir.join("../seat-root/view.json"), 65536, false).err(),
        Some(AppError::InputCustody)
    );
    for bad_seat in ["../root", "a/b", "a\\b", "bad\0seat"] {
        assert_eq!(
            revoke_seat(&store_path, bad_seat).err(),
            Some(AppError::LabelInvalid)
        );
    }

    // Symlink view refused
    let sym_view = scratch.path().join("view-link.json");
    symlink(alpha_dir.join("view.json"), &sym_view)?;
    assert_eq!(
        load_and_verify_view(&sym_view).err(),
        Some(AppError::InputCustody)
    );

    // Revocation fails closed on both --view and --store CLI invocations with exit 1, ERR revoked, empty stdout
    revoke_seat(&store_path, "seat-alpha")?;

    let out_view = Command::new(bin_path())
        .args(["whoami", "--view"])
        .arg(alpha_dir.join("view.json"))
        .output()?;
    assert_eq!(out_view.status.code(), Some(1));
    assert!(out_view.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&out_view.stderr), "ERR revoked\n");

    let out_store = Command::new(bin_path())
        .args(["guide", "--store"])
        .arg(&store_path)
        .output()?;
    assert_eq!(out_store.status.code(), Some(1));
    assert!(out_store.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&out_store.stderr), "ERR revoked\n");

    Ok(())
}

#[test]
fn appsec_pentest_remediation_regressions() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("appsec-reg")?;
    let my_uid = VerifiedPeerUid::from_current_process()?.as_raw();
    let (topo, policy) = build_fixture(my_uid, ExecutionClass::IsolatedWorker);
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    let alpha_view = store_path.join("principals/seat-alpha/view.json");
    let root_view = store_path.join("principals/seat-root/view.json");

    // 1. FIFO fails closed immediately via O_NONBLOCK without hanging
    let fifo_path = scratch.path().join("view.fifo");
    let mkfifo_status = Command::new("mkfifo")
        .args(["-m", "0600"])
        .arg(&fifo_path)
        .status()?;
    assert!(mkfifo_status.success());
    assert_eq!(
        load_and_verify_view(&fifo_path).err(),
        Some(AppError::InputCustody)
    );

    // 2. Hardlink (st_nlink > 1) refused
    let copy_view = scratch.path().join("copy-view.json");
    write_mode(&copy_view, &fs::read(&alpha_view)?, 0o600)?;
    let hardlink_view = scratch.path().join("hl-view.json");
    fs::hard_link(&copy_view, &hardlink_view)?;
    assert_eq!(
        load_and_verify_view(&hardlink_view).err(),
        Some(AppError::InputCustody)
    );
    fs::remove_file(&hardlink_view)?;
    assert!(load_and_verify_view(&copy_view).is_ok());

    // 3. World-readable view (0o644) and world-traversable parent dir (0o755) refused
    fs::set_permissions(&copy_view, fs::Permissions::from_mode(0o644))?;
    assert_eq!(
        load_and_verify_view(&copy_view).err(),
        Some(AppError::InputCustody)
    );
    fs::set_permissions(&copy_view, fs::Permissions::from_mode(0o640))?;
    assert!(load_and_verify_view(&copy_view).is_ok());

    let world_dir = scratch.path().join("world-parent");
    fs::create_dir(&world_dir)?;
    fs::set_permissions(&world_dir, fs::Permissions::from_mode(0o755))?;
    let view_in_world_dir = world_dir.join("view.json");
    write_mode(&view_in_world_dir, &fs::read(&alpha_view)?, 0o600)?;
    assert_eq!(
        load_and_verify_view(&view_in_world_dir).err(),
        Some(AppError::InputCustody)
    );

    // 4. Relative path under a world-writable ancestor (0o777/child-0o700) refused
    let anc777 = scratch.path().join("anc777");
    fs::create_dir(&anc777)?;
    fs::set_permissions(&anc777, fs::Permissions::from_mode(0o777))?;
    let child700 = anc777.join("child700");
    fs::create_dir(&child700)?;
    fs::set_permissions(&child700, fs::Permissions::from_mode(0o700))?;
    write_mode(&child700.join("view.json"), &fs::read(&alpha_view)?, 0o600)?;
    let out_rel = Command::new(bin_path())
        .current_dir(&child700)
        .args(["whoami", "--view", "view.json"])
        .output()?;
    assert_eq!(out_rel.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&out_rel.stderr),
        "ERR input_custody\n"
    );
    fs::set_permissions(&anc777, fs::Permissions::from_mode(0o700))?;

    // 5. attach-provider binds view.caller.seat == req.seat, validates req.seat,
    // rejects view+store together, and validates params.view during op=check
    let run_attach = |req: &AttachmentRequest| -> Result<AttachmentResponse, Box<dyn std::error::Error>> {
        let mut child = Command::new(bin_path())
            .arg("attach-provider")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(&serde_json::to_vec(req)?)?;
        }
        let out = child.wait_with_output()?;
        assert!(out.status.success());
        Ok(serde_json::from_slice(&out.stdout)?)
    };

    let mut mismatch_params = BTreeMap::new();
    mismatch_params.insert("view".to_string(), root_view.to_string_lossy().into_owned());
    let mismatch_resp = run_attach(&AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "prepare".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "seat-alpha".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params: mismatch_params,
    })?;
    assert_eq!(mismatch_resp.status, AttachmentStatus::Unavailable);
    assert_eq!(
        mismatch_resp.error.as_ref().map(|d| d.code.as_str()),
        Some("principal_mismatch")
    );

    let mut bad_seat_params = BTreeMap::new();
    bad_seat_params.insert("view".to_string(), alpha_view.to_string_lossy().into_owned());
    let bad_seat_resp = run_attach(&AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "prepare".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "../evil\x1b[31m".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params: bad_seat_params.clone(),
    })?;
    assert_eq!(bad_seat_resp.status, AttachmentStatus::Unavailable);
    assert_eq!(
        bad_seat_resp.error.as_ref().map(|d| d.code.as_str()),
        Some("invalid_request")
    );

    let mut both_params = bad_seat_params;
    both_params.insert("store".to_string(), store_path.to_string_lossy().into_owned());
    let both_resp = run_attach(&AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "prepare".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "seat-alpha".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params: both_params,
    })?;
    assert_eq!(both_resp.status, AttachmentStatus::Unavailable);
    assert_eq!(
        both_resp.error.as_ref().map(|d| d.code.as_str()),
        Some("invalid_request")
    );

    let sym_view = scratch.path().join("check-sym.json");
    symlink(&alpha_view, &sym_view)?;
    let mut check_sym_params = BTreeMap::new();
    check_sym_params.insert("view".to_string(), sym_view.to_string_lossy().into_owned());
    let check_sym_resp = run_attach(&AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "check".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "check".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params: check_sym_params,
    })?;
    assert_eq!(check_sym_resp.status, AttachmentStatus::Unavailable);
    assert_eq!(
        check_sym_resp.error.as_ref().map(|d| d.code.as_str()),
        Some("custody_failed")
    );

    // 6. Tampered (class, trust_boundary, adversarial_isolation) tuple rejected
    let mut bad_tuple_val: serde_json::Value = serde_json::from_slice(&fs::read(&alpha_view)?)?;
    bad_tuple_val["caller"]["trust_boundary"] = serde_json::json!("same_uid_cooperative");
    bad_tuple_val["caller"]["adversarial_isolation"] = serde_json::json!(true);
    let bad_tuple_path = scratch.path().join("bad-tuple.json");
    write_mode(&bad_tuple_path, &serde_json::to_vec(&bad_tuple_val)?, 0o600)?;
    assert_eq!(
        load_and_verify_view(&bad_tuple_path).err(),
        Some(AppError::ViewInvalid)
    );

    // 7. Gateway alias colliding with any real seat ID rejected
    let mut bad_alias_policy = policy.clone();
    bad_alias_policy.gateways = vec![GatewayBinding {
        guest: "seat-guest".to_string(),
        gateway: "seat-gw".to_string(),
        alias: "seat-gw".to_string(),
        channels: vec![],
    }];
    assert_eq!(
        build_compiled_policy(&topo, &bad_alias_policy).err(),
        Some(AppError::PolicyInvalid)
    );

    // 8. revoke_seat rejects unknown seats (no orphan dirs) and scrubs peer static views
    assert_eq!(
        revoke_seat(&store_path, "seat-ghost-typo").err(),
        Some(AppError::UnknownSeatRef)
    );
    assert!(!store_path.join("principals/seat-ghost-typo").exists());

    // 9. load_seat_from_store and reconcile_store detect seat file swap -> PrincipalMismatch
    let peer = VerifiedPeerUid::from_current_process()?;
    let gen_alpha = store_path.join("generations/gen-00000001/seats/seat-alpha.json");
    let gen_root = store_path.join("generations/gen-00000001/seats/seat-root.json");
    let saved_alpha = fs::read(&gen_alpha)?;
    write_mode(&gen_alpha, &fs::read(&gen_root)?, 0o600)?;
    assert_eq!(
        load_seat_from_store(&store_path, peer).err(),
        Some(AppError::PrincipalMismatch)
    );
    assert_eq!(
        reconcile_store(&store_path).err(),
        Some(AppError::PrincipalMismatch)
    );
    write_mode(&gen_alpha, &saved_alpha, 0o600)?;
    assert!(load_seat_from_store(&store_path, peer).is_ok());

    // 10. Deleting revocations.json from an active store fails closed across ALL entrypoints
    // (never resurrecting stale generation revocations or dropping dynamic revocations)
    revoke_seat(&store_path, "seat-gw")?;
    let guest_view_after = load_and_verify_view(&store_path.join("principals/seat-guest/view.json"))?;
    assert!(guest_view_after.gateway.is_none());

    let rev_path = store_path.join("revocations.json");
    let saved_rev = fs::read(&rev_path)?;
    fs::remove_file(&rev_path)?;
    assert_eq!(
        load_seat_from_store(&store_path, peer).err(),
        Some(AppError::InputCustody)
    );
    assert_eq!(
        reconcile_store(&store_path).err(),
        Some(AppError::InputCustody)
    );
    assert_eq!(
        revoke_seat(&store_path, "seat-guest").err(),
        Some(AppError::InputCustody)
    );
    let mut pol_gen2 = policy.clone();
    pol_gen2.policy_generation = 2;
    let pol2_path = scratch.path().join("pol-gen2.toml");
    write_mode(&pol2_path, toml::to_string(&pol_gen2)?.as_bytes(), 0o600)?;
    assert_eq!(
        compile_store(&topo_path, &pol2_path, &store_path).err(),
        Some(AppError::InputCustody)
    );
    assert!(!rev_path.exists());
    assert_eq!(
        load_and_verify_view(&store_path.join("principals/seat-gw/view.json")).err(),
        Some(AppError::Revoked)
    );
    let dec = authorize_delivery_for_peer(&store_path, peer, "seat-root", "req-missing-rev");
    assert!(!dec.permitted);
    assert_eq!(
        dec.refusal_code,
        Some(DeliveryRefusalCode::PolicyUnavailable)
    );
    write_mode(&rev_path, &saved_rev, 0o600)?;

    Ok(())
}

/// Operator-gated real-OS distinct-UID UDS deployment acceptance harness.
///
/// Unprivileged single-UID hosts cannot forge a distinct kernel
/// `LOCAL_PEERCRED`/`SO_PEERCRED` UID without OS privilege separation. This
/// test is explicitly `#[ignore]` so default single-UID `cargo test` runs
/// report it honestly as `ignored` rather than a false-positive `PASS`.
///
/// To execute as an operator release gate (`AXIOM-001` / `CONF-002`):
///   PULSE_ACCEPTANCE_PEER_UID=<distinct_uid> \
///   PULSE_ACCEPTANCE_HELPER_CMD=<path_to_distinct_uid_helper> \
///   cargo test --test conf_principal_custody distinct_uid_os_deployment_acceptance -- --ignored
///
/// The helper runs under `PULSE_ACCEPTANCE_PEER_UID` (sharing a readable group
/// for the exported `0o750`/`0o640` principal view) and receives 4 arguments:
///   `argv[1]`: local Unix socket path (`0o755` dir, `0o666` socket) to connect to
///   `argv[2]`: path to `curator-pulse` binary
///   `argv[3]`: path to exported per-principal `view.json` (`0o640` inside `0o750` dir)
///   `argv[4]`: path to owner-only `<store>/current.json` (`0o600` inside `0o700` store)
/// The helper MUST connect to `argv[1]`, run `argv[2] whoami --view argv[3]`
/// expecting exit 0, attempt to read `argv[4]` expecting `EACCES`, and exit 0.
#[test]
#[ignore = "requires two distinct OS UIDs (operator release gate per AXIOM-001/CONF-002)"]
fn distinct_uid_os_deployment_acceptance() -> Result<(), Box<dyn std::error::Error>> {
    let helper_cmd = std::env::var_os("PULSE_ACCEPTANCE_HELPER_CMD")
        .ok_or("PULSE_ACCEPTANCE_HELPER_CMD must be set to run distinct-UID acceptance")?;
    let peer_uid_str = std::env::var_os("PULSE_ACCEPTANCE_PEER_UID")
        .ok_or("PULSE_ACCEPTANCE_PEER_UID must be set to run distinct-UID acceptance")?;

    let expected_peer_uid: u32 = peer_uid_str.to_string_lossy().parse()?;
    let my_uid = VerifiedPeerUid::from_current_process()?.as_raw();
    assert_ne!(
        expected_peer_uid, my_uid,
        "deployment acceptance requires a distinct OS UID"
    );

    // Deployment-compatible directory layout:
    // - scratch root: 0o755 (traversable by distinct UID, non-group/world writable)
    // - store/:       0o700 (strictly owner-only; distinct UID receives EACCES)
    // - sock/:        0o755 with 0o666 socket (connectable by distinct UID)
    // - export/seat-alpha/: 0o750 with 0o640 view.json (Mode B per-principal view)
    let scratch = ScratchDir::new("muid")?;
    fs::set_permissions(scratch.path(), fs::Permissions::from_mode(0o755))?;

    let sock_dir = scratch.path().join("sock");
    fs::create_dir_all(&sock_dir)?;
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o755))?;
    let sock_path = sock_dir.join("peer.s");
    let listener = UnixListener::bind(&sock_path)?;
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o666))?;

    let (topo, mut policy) = build_fixture(expected_peer_uid, ExecutionClass::IsolatedWorker);
    let synth_base = my_uid.max(expected_peer_uid).wrapping_add(1_000);
    for (idx, binding) in policy.principals.iter_mut().enumerate() {
        match binding.seat.as_str() {
            "seat-root" => binding.uid = my_uid,
            "seat-alpha" => binding.uid = expected_peer_uid,
            _ => binding.uid = synth_base.wrapping_add(u32::try_from(idx)?),
        }
    }
    let owner_inputs = scratch.path().join("owner");
    fs::create_dir_all(&owner_inputs)?;
    fs::set_permissions(&owner_inputs, fs::Permissions::from_mode(0o700))?;
    let topo_path = owner_inputs.join("topo.json");
    let pol_path = owner_inputs.join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    let export_root = scratch.path().join("export");
    let seat_export_dir = export_root.join("seat-alpha");
    fs::create_dir_all(&seat_export_dir)?;
    fs::set_permissions(&export_root, fs::Permissions::from_mode(0o755))?;
    fs::set_permissions(&seat_export_dir, fs::Permissions::from_mode(0o750))?;
    let exported_view = seat_export_dir.join("view.json");
    write_mode(
        &exported_view,
        &fs::read(store_path.join("principals/seat-alpha/view.json"))?,
        0o640,
    )?;

    let mut child = Command::new(helper_cmd)
        .arg(&sock_path)
        .arg(bin_path())
        .arg(&exported_view)
        .arg(store_path.join("current.json"))
        .spawn()?;
    let (stream, _) = listener.accept()?;
    let peer = VerifiedPeerUid::from_unix_stream(&stream)?;
    assert_eq!(peer.as_raw(), expected_peer_uid);
    let helper_status = child.wait()?;
    assert!(
        helper_status.success(),
        "distinct-UID helper failed custody/whoami/EACCES check: {helper_status}"
    );

    let view = load_seat_from_store(&store_path, peer)?;
    assert_eq!(view.caller.seat, "seat-alpha");
    assert!(view.caller.adversarial_isolation);
    assert!(view.peers.iter().any(|p| p.seat == "seat-restricted"));
    assert!(!view.peers.iter().any(|p| p.seat == "seat-hidden"));

    let ok = authorize_delivery_for_peer(&store_path, peer, "seat-restricted", "req-os-muid");
    assert!(ok.permitted);
    let denied = authorize_delivery_for_peer(&store_path, peer, "seat-hidden", "req-os-hid");
    assert!(!denied.permitted);
    assert_eq!(denied.refusal_code, Some(DeliveryRefusalCode::AccessDenied));

    revoke_seat(&store_path, "seat-alpha")?;
    let rev = authorize_delivery_for_peer(&store_path, peer, "seat-restricted", "req-os-rev");
    assert!(!rev.permitted);
    assert_eq!(rev.refusal_code, Some(DeliveryRefusalCode::Revoked));

    Ok(())
}

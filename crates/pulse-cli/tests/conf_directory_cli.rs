use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use pulse_cli::compiler::{build_compiled_policy, compile_store, load_and_verify_view, revoke_seat};
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::schema::{
    AttachmentRequest, AttachmentResponse, AttachmentStatus, ChannelEndpoint, ChannelKind,
    DirectoryView, DirectoryViewV1, ExecutionClass, GatewayBinding, GrantEntry,
    MAX_ATTACH_STDIN_BYTES, MAX_ATTACH_STDOUT_BYTES, PROTOCOL_ATTACHMENT_PROVIDER, PROVIDER_NAME,
    PrincipalBinding, PulsePolicy, ROUTE_MODE_GATEWAY_ONLY, SCHEMA_DIRECTORY_VIEW,
    SCHEMA_DIRECTORY_VIEW_V1, SCHEMA_DIRECTORY_VIEW_V2, SCHEMA_PULSE_POLICY,
    SCHEMA_TOPOLOGY_EXPORT, SLOT_DIRECTORY, SeatClass, TopologyExport, TopologySeat,
    label_from_str, validate_matrix_target, validate_seat_channel_endpoint,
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

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_curator-pulse")
}

fn rich_cli_fixture() -> (TopologyExport, PulsePolicy) {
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
                id: "seat-remote".to_string(),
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

    let mut domains = BTreeMap::new();
    domains.insert("seat-beta".to_string(), vec!["domain-core".to_string()]);
    let mut tools = BTreeMap::new();
    tools.insert("seat-beta".to_string(), vec!["tool-cli".to_string()]);
    let mut channels = BTreeMap::new();
    channels.insert(
        "seat-root".to_string(),
        vec![
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: "seat-root".to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "@seat-root:fleet.example".to_string(),
            },
        ],
    );
    channels.insert(
        "seat-obs".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@obs-priv:fleet.example".to_string(),
        }],
    );
    channels.insert(
        "seat-remote".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!remote-room:fleet.example".to_string(),
        }],
    );
    channels.insert(
        "seat-gw".to_string(),
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@gw-internal:private.example".to_string(),
        }],
    );

    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains,
        tools,
        channels,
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
                from: "seat-alpha".to_string(),
                to: "seat-remote".to_string(),
                observe: true,
                message: true,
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
                from: "seat-remote".to_string(),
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
            channels: vec![ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: "!public-lobby:gateway.example".to_string(),
            }],
        }],
        principals: vec![
            PrincipalBinding {
                uid: 6001,
                seat: "seat-root".to_string(),
                execution_class: ExecutionClass::Owner,
            },
            PrincipalBinding {
                uid: 6002,
                seat: "seat-alpha".to_string(),
                execution_class: ExecutionClass::IsolatedWorker,
            },
            PrincipalBinding {
                uid: 6003,
                seat: "seat-guest".to_string(),
                execution_class: ExecutionClass::Guest,
            },
        ],
        reinstatements: vec![],
    };

    (topology, policy)
}

#[test]
fn cp_view_001_directory_view_v1_closed_schema_and_guest_isolation()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("view001")?;
    let (topo, policy) = rich_cli_fixture();
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    // Alpha view is directory-view/v2 with ZERO policy_generation and ZERO observe-only channel leaks
    let alpha_path = store_path.join("principals/seat-alpha/view.json");
    let raw_alpha = fs::read_to_string(&alpha_path)?;
    assert!(!raw_alpha.contains("policy_generation"));
    assert!(!raw_alpha.contains("@obs-priv:fleet.example"));
    let alpha_view = load_and_verify_view(&alpha_path)?;
    assert_eq!(alpha_view.schema, SCHEMA_DIRECTORY_VIEW);
    assert_eq!(alpha_view.schema, SCHEMA_DIRECTORY_VIEW_V2);
    assert_eq!(alpha_view.supervisor.as_deref(), Some("seat-root"));
    assert_eq!(alpha_view.supervisor_channels.len(), 2);
    assert_eq!(
        alpha_view.supervisor_channels[0],
        ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "seat-root".to_string(),
        }
    );
    assert_eq!(
        alpha_view.supervisor_channels[1],
        ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "@seat-root:fleet.example".to_string(),
        }
    );
    assert!(alpha_view.gateway.is_none());
    assert_eq!(alpha_view.visible_peer_count, 3);
    assert_eq!(alpha_view.peers[0].seat, "seat-beta");
    assert_eq!(
        alpha_view.peers[0].channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::CuratorHost,
            target: "seat-beta".to_string(),
        }]
    );
    assert_eq!(alpha_view.peers[1].seat, "seat-obs");
    assert!(!alpha_view.peers[1].can_message);
    assert!(alpha_view.peers[1].channels.is_empty());
    assert_eq!(alpha_view.peers[2].seat, "seat-remote");
    assert_eq!(
        alpha_view.peers[2].channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!remote-room:fleet.example".to_string(),
        }]
    );

    // Guest isolation: supervisor == None, supervisor_channels == [], peers == [],
    // visible_peer_count == 0, gateway == gw-public/gateway_only with public Matrix channel ONLY,
    // zero internal gateway seat ID or internal gateway channel leaked!
    let guest_path = store_path.join("principals/seat-guest/view.json");
    let raw_guest = fs::read_to_string(&guest_path)?;
    assert!(!raw_guest.contains("seat-gw"));
    assert!(!raw_guest.contains("@gw-internal:private.example"));
    assert!(!raw_guest.contains("policy_generation"));
    let guest_view = load_and_verify_view(&guest_path)?;
    assert_eq!(guest_view.schema, SCHEMA_DIRECTORY_VIEW_V2);
    assert!(guest_view.supervisor.is_none());
    assert!(guest_view.supervisor_channels.is_empty());
    assert!(guest_view.peers.is_empty());
    assert_eq!(guest_view.visible_peer_count, 0);
    assert!(!guest_view.guide_peers_truncated);
    let gw = guest_view.gateway.as_ref().ok_or("missing guest gateway")?;
    assert_eq!(gw.alias, "gw-public");
    assert_eq!(gw.route_mode, ROUTE_MODE_GATEWAY_ONLY);
    assert_eq!(
        gw.channels,
        vec![ChannelEndpoint {
            kind: ChannelKind::Matrix,
            target: "!public-lobby:gateway.example".to_string(),
        }]
    );
    assert!(guest_view.guide_block.contains("Gateway     gw-public\n"));
    assert!(!guest_view.guide_block.contains("Supervisor"));
    assert!(!guest_view.guide_block.contains("Peers"));

    // Valid strict legacy directory-view/v1 fixture (zero channel fields!) accepted by dual-reader
    let mut alpha_v1_obj = DirectoryViewV1::from_view(&alpha_view);
    alpha_v1_obj.schema = SCHEMA_DIRECTORY_VIEW_V1.to_string();
    let v1_alpha_path = scratch.path().join("v1-alpha.json");
    write_mode(
        &v1_alpha_path,
        &serde_json::to_vec_pretty(&alpha_v1_obj)?,
        0o600,
    )?;
    let loaded_v1 = load_and_verify_view(&v1_alpha_path)?;
    assert_eq!(loaded_v1.schema, SCHEMA_DIRECTORY_VIEW_V1);
    assert!(loaded_v1.supervisor_channels.is_empty());
    assert!(loaded_v1.peers.iter().all(|p| p.channels.is_empty()));

    let mut guest_v1_obj = DirectoryViewV1::from_view(&guest_view);
    guest_v1_obj.schema = SCHEMA_DIRECTORY_VIEW_V1.to_string();
    let v1_guest_path = scratch.path().join("v1-guest.json");
    write_mode(
        &v1_guest_path,
        &serde_json::to_vec_pretty(&guest_v1_obj)?,
        0o600,
    )?;
    let loaded_guest_v1 = load_and_verify_view(&v1_guest_path)?;
    assert_eq!(loaded_guest_v1.schema, SCHEMA_DIRECTORY_VIEW_V1);
    assert!(
        loaded_guest_v1
            .gateway
            .as_ref()
            .is_some_and(|g| g.channels.is_empty())
    );

    // Negative dual-reader & channel cardinality/grammar refusals (ALL -> ViewInvalid)
    let bad_view_path = scratch.path().join("bad-view.json");
    let assert_view_invalid = |val: &serde_json::Value, label: &str| -> Result<(), Box<dyn std::error::Error>> {
        write_mode(&bad_view_path, &serde_json::to_vec(val)?, 0o600)?;
        assert_eq!(
            load_and_verify_view(&bad_view_path).err(),
            Some(AppError::ViewInvalid),
            "expected ViewInvalid for case: {label}"
        );
        Ok(())
    };

    // 1. policy_generation injected into v2
    let mut v2_pg: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    if let Some(obj) = v2_pg.as_object_mut() {
        obj.insert("policy_generation".to_string(), serde_json::json!(1));
    }
    assert_view_invalid(&v2_pg, "v2 with policy_generation")?;

    // 2. Missing mandatory v2 arrays: supervisor_channels, peer.channels, gateway.channels
    let mut v2_no_sup_ch: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    if let Some(obj) = v2_no_sup_ch.as_object_mut() {
        obj.remove("supervisor_channels");
    }
    assert_view_invalid(&v2_no_sup_ch, "v2 missing supervisor_channels")?;

    let mut v2_no_peer_ch: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    if let Some(obj) = v2_no_peer_ch["peers"][0].as_object_mut() {
        obj.remove("channels");
    }
    assert_view_invalid(&v2_no_peer_ch, "v2 missing peer.channels")?;

    let mut v2_no_gw_ch: serde_json::Value = serde_json::from_str(&raw_guest)?;
    if let Some(obj) = v2_no_gw_ch["gateway"].as_object_mut() {
        obj.remove("channels");
    }
    assert_view_invalid(&v2_no_gw_ch, "v2 missing gateway.channels")?;

    // 3. Mixed v1 with channel fields refused
    let mut v1_with_sup_ch: serde_json::Value = serde_json::to_value(&alpha_v1_obj)?;
    if let Some(obj) = v1_with_sup_ch.as_object_mut() {
        obj.insert("supervisor_channels".to_string(), serde_json::json!([]));
    }
    assert_view_invalid(&v1_with_sup_ch, "v1 with supervisor_channels")?;

    let mut v1_with_peer_ch: serde_json::Value = serde_json::to_value(&alpha_v1_obj)?;
    if let Some(obj) = v1_with_peer_ch["peers"][0].as_object_mut() {
        obj.insert("channels".to_string(), serde_json::json!([]));
    }
    assert_view_invalid(&v1_with_peer_ch, "v1 with peer.channels")?;

    let mut v1_with_gw_ch: serde_json::Value = serde_json::to_value(&guest_v1_obj)?;
    if let Some(obj) = v1_with_gw_ch["gateway"].as_object_mut() {
        obj.insert("channels".to_string(), serde_json::json!([]));
    }
    assert_view_invalid(&v1_with_gw_ch, "v1 with gateway.channels")?;

    // 4. Unknown nested channel field refused
    let mut v2_nested_unknown: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    v2_nested_unknown["supervisor_channels"] = serde_json::json!([
        {"kind": "curator_host", "target": "seat-root", "rogue": true}
    ]);
    assert_view_invalid(&v2_nested_unknown, "v2 unknown nested channel field")?;

    // 5. Cardinality violations: empty on present supervisor / messageable peer, non-empty on absent supervisor / observe-only peer
    let mut v2_empty_sup: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    v2_empty_sup["supervisor_channels"] = serde_json::json!([]);
    assert_view_invalid(&v2_empty_sup, "v2 empty supervisor_channels on present supervisor")?;

    let mut v2_nonempty_guest_sup: serde_json::Value = serde_json::from_str(&raw_guest)?;
    v2_nonempty_guest_sup["supervisor_channels"] =
        serde_json::json!([{"kind": "matrix", "target": "@sup:fleet.example"}]);
    assert_view_invalid(&v2_nonempty_guest_sup, "v2 non-empty supervisor_channels on guest")?;

    let mut v2_empty_msg_peer: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    v2_empty_msg_peer["peers"][0]["channels"] = serde_json::json!([]);
    assert_view_invalid(&v2_empty_msg_peer, "v2 empty channels on messageable peer")?;

    let mut v2_nonempty_obs_peer: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    v2_nonempty_obs_peer["peers"][1]["channels"] =
        serde_json::json!([{"kind": "curator_host", "target": "seat-obs"}]);
    assert_view_invalid(&v2_nonempty_obs_peer, "v2 non-empty channels on observe-only peer")?;

    // 6. curator_host target mismatch refused on peer and supervisor
    let mut v2_host_mismatch: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    v2_host_mismatch["peers"][0]["channels"] =
        serde_json::json!([{"kind": "curator_host", "target": "seat-root"}]);
    assert_view_invalid(&v2_host_mismatch, "v2 curator_host mismatch on peer")?;

    // 7. Guest curator_host gateway channel refused
    let mut v2_gw_host: serde_json::Value = serde_json::from_str(&raw_guest)?;
    v2_gw_host["gateway"]["channels"] =
        serde_json::json!([{"kind": "curator_host", "target": "gw-public"}]);
    assert_view_invalid(&v2_gw_host, "v2 guest curator_host gateway channel")?;

    Ok(())
}

fn invoke_attach(stdin_bytes: &[u8]) -> Result<std::process::Output, Box<dyn std::error::Error>> {
    let mut child = Command::new(bin_path())
        .arg("attach-provider")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(stdin_bytes)?;
    }
    Ok(child.wait_with_output()?)
}

#[test]
fn cp_view_002_spec025_attach_provider_slot_directory_parity()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = ScratchDir::new("view002")?;
    let (topo, policy) = rich_cli_fixture();
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    // 1. op == "check" with placeholder seat == "check" -> ok, env == {}, 7 closed fields
    let check_req = AttachmentRequest {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        op: "check".to_string(),
        slot: SLOT_DIRECTORY.to_string(),
        seat: "check".to_string(),
        profile: "default".to_string(),
        workspace: "/".to_string(),
        session_dir: "/".to_string(),
        params: BTreeMap::new(),
    };
    let out_check = invoke_attach(&serde_json::to_vec(&check_req)?)?;
    assert!(out_check.status.success());
    assert!(out_check.stdout.len() <= MAX_ATTACH_STDOUT_BYTES);
    let raw_obj: serde_json::Value = serde_json::from_slice(&out_check.stdout)?;
    let obj_map = raw_obj.as_object().ok_or("response not object")?;
    assert_eq!(obj_map.len(), 7);
    let parsed: AttachmentResponse = serde_json::from_slice(&out_check.stdout)?;
    parsed.validate()?;
    assert_eq!(parsed.protocol, PROTOCOL_ATTACHMENT_PROVIDER);
    assert_eq!(parsed.provider, PROVIDER_NAME);
    assert_eq!(parsed.status, AttachmentStatus::Ok);
    assert!(parsed.env.is_empty());
    assert!(!parsed.ingress);
    assert!(parsed.error.is_none());
    assert!(!String::from_utf8_lossy(&out_check.stdout).contains("CURATOR_"));

    // 2. op == "prepare" with valid precomputed v2 view -> ok, env == {}
    let alpha_view = store_path.join("principals/seat-alpha/view.json");
    let mut params = BTreeMap::new();
    params.insert("view".to_string(), alpha_view.to_string_lossy().into_owned());
    let prep_req = AttachmentRequest {
        op: "prepare".to_string(),
        seat: "seat-alpha".to_string(),
        params,
        ..check_req.clone()
    };
    let out_prep = invoke_attach(&serde_json::to_vec(&prep_req)?)?;
    assert!(out_prep.status.success());
    let parsed_prep: AttachmentResponse = serde_json::from_slice(&out_prep.stdout)?;
    parsed_prep.validate()?;
    assert_eq!(parsed_prep.status, AttachmentStatus::Ok);
    assert!(parsed_prep.env.is_empty());

    // 2b. op == "prepare" with params.store on v2 store (kernel UID bound to seat-alpha) -> ok
    let my_uid = VerifiedPeerUid::from_current_process()?.as_raw();
    let (_, mut store_pol) = rich_cli_fixture();
    store_pol.principals[0].uid = my_uid.wrapping_add(11);
    store_pol.principals[1].uid = my_uid;
    store_pol.principals[2].uid = my_uid.wrapping_add(12);
    let store_pol_path = scratch.path().join("pol-store.toml");
    let store_b = scratch.path().join("store-b");
    write_mode(
        &store_pol_path,
        toml::to_string(&store_pol)?.as_bytes(),
        0o600,
    )?;
    compile_store(&topo_path, &store_pol_path, &store_b)?;
    let mut store_params = BTreeMap::new();
    store_params.insert("store".to_string(), store_b.to_string_lossy().into_owned());
    let prep_store_req = AttachmentRequest {
        op: "prepare".to_string(),
        seat: "seat-alpha".to_string(),
        params: store_params,
        ..check_req.clone()
    };
    let out_store_prep = invoke_attach(&serde_json::to_vec(&prep_store_req)?)?;
    assert!(out_store_prep.status.success());
    let parsed_store_prep: AttachmentResponse = serde_json::from_slice(&out_store_prep.stdout)?;
    parsed_store_prep.validate()?;
    assert_eq!(parsed_store_prep.status, AttachmentStatus::Ok);
    assert!(parsed_store_prep.env.is_empty());

    // 2c. Malformed channel in v2 view -> exit 0, status == unavailable, code == "custody_failed",
    // env == {}, ingress == false, and ZERO channel endpoint strings leaked in diagnostics!
    let mut malformed_ch_val: serde_json::Value = serde_json::from_slice(&fs::read(&alpha_view)?)?;
    malformed_ch_val["supervisor_channels"] = serde_json::json!([
        {"kind": "matrix", "target": "@leak-sentinel-endpoint:127.0.0.1"}
    ]);
    let malformed_ch_path = scratch.path().join("bad-chan-view.json");
    write_mode(
        &malformed_ch_path,
        &serde_json::to_vec(&malformed_ch_val)?,
        0o600,
    )?;
    let mut bad_ch_params = BTreeMap::new();
    bad_ch_params.insert(
        "view".to_string(),
        malformed_ch_path.to_string_lossy().into_owned(),
    );
    let bad_ch_req = AttachmentRequest {
        op: "prepare".to_string(),
        seat: "seat-alpha".to_string(),
        params: bad_ch_params,
        ..check_req.clone()
    };
    let out_bad_ch = invoke_attach(&serde_json::to_vec(&bad_ch_req)?)?;
    assert!(out_bad_ch.status.success());
    let bad_ch_stdout = String::from_utf8_lossy(&out_bad_ch.stdout);
    let bad_ch_stderr = String::from_utf8_lossy(&out_bad_ch.stderr);
    assert!(!bad_ch_stdout.contains("leak-sentinel-endpoint"));
    assert!(!bad_ch_stdout.contains("127.0.0.1"));
    assert!(!bad_ch_stderr.contains("leak-sentinel-endpoint"));
    assert!(!bad_ch_stderr.contains("127.0.0.1"));
    let parsed_bad_ch: AttachmentResponse = serde_json::from_slice(&out_bad_ch.stdout)?;
    parsed_bad_ch.validate()?;
    assert_eq!(parsed_bad_ch.status, AttachmentStatus::Unavailable);
    assert_eq!(
        parsed_bad_ch.error.as_ref().map(|d| d.code.as_str()),
        Some("custody_failed")
    );
    assert!(parsed_bad_ch.env.is_empty());
    assert!(!parsed_bad_ch.ingress);

    // 2c-store. Equivalent negative malformed-channel non-echo assertion via `params.store`
    let tampered_store_seat = store_b.join("generations/gen-00000001/seats/seat-alpha.json");
    let orig_store_seat_bytes = fs::read(&tampered_store_seat)?;
    let mut bad_store_val: serde_json::Value = serde_json::from_slice(&orig_store_seat_bytes)?;
    bad_store_val["supervisor_channels"] = serde_json::json!([
        {"kind": "matrix", "target": "@store-leak-sentinel:127.0.0.1"}
    ]);
    write_mode(
        &tampered_store_seat,
        &serde_json::to_vec(&bad_store_val)?,
        0o600,
    )?;
    let out_bad_store_ch = invoke_attach(&serde_json::to_vec(&prep_store_req)?)?;
    // Restore original store view file immediately after invoking attach-provider
    write_mode(&tampered_store_seat, &orig_store_seat_bytes, 0o600)?;
    assert!(out_bad_store_ch.status.success());
    let bad_store_stdout = String::from_utf8_lossy(&out_bad_store_ch.stdout);
    let bad_store_stderr = String::from_utf8_lossy(&out_bad_store_ch.stderr);
    assert!(!bad_store_stdout.contains("store-leak-sentinel"));
    assert!(!bad_store_stdout.contains("127.0.0.1"));
    assert!(!bad_store_stderr.contains("store-leak-sentinel"));
    assert!(!bad_store_stderr.contains("127.0.0.1"));
    let parsed_bad_store: AttachmentResponse = serde_json::from_slice(&out_bad_store_ch.stdout)?;
    parsed_bad_store.validate()?;
    assert_eq!(parsed_bad_store.status, AttachmentStatus::Unavailable);
    assert_eq!(
        parsed_bad_store.error.as_ref().map(|d| d.code.as_str()),
        Some("custody_failed")
    );
    assert!(parsed_bad_store.env.is_empty());
    assert!(!parsed_bad_store.ingress);

    // 2d. Legacy directory-view/v1 accepted cleanly by attach-provider
    let alpha_parsed: DirectoryView = serde_json::from_slice(&fs::read(&alpha_view)?)?;
    let mut alpha_v1 = DirectoryViewV1::from_view(&alpha_parsed);
    alpha_v1.schema = SCHEMA_DIRECTORY_VIEW_V1.to_string();
    let alpha_v1_path = scratch.path().join("alpha-v1.json");
    write_mode(&alpha_v1_path, &serde_json::to_vec(&alpha_v1)?, 0o600)?;
    let mut v1_params = BTreeMap::new();
    v1_params.insert(
        "view".to_string(),
        alpha_v1_path.to_string_lossy().into_owned(),
    );
    let v1_req = AttachmentRequest {
        op: "prepare".to_string(),
        seat: "seat-alpha".to_string(),
        params: v1_params,
        ..check_req.clone()
    };
    let out_v1 = invoke_attach(&serde_json::to_vec(&v1_req)?)?;
    assert!(out_v1.status.success());
    let parsed_v1: AttachmentResponse = serde_json::from_slice(&out_v1.stdout)?;
    parsed_v1.validate()?;
    assert_eq!(parsed_v1.status, AttachmentStatus::Ok);
    assert!(parsed_v1.env.is_empty());

    // 3. Revoked view -> exit 0 with unavailable + error.code == "view_revoked" + trimmed diagnostics
    revoke_seat(&store_path, "seat-alpha")?;
    let out_rev = invoke_attach(&serde_json::to_vec(&prep_req)?)?;
    assert!(out_rev.status.success());
    let parsed_rev: AttachmentResponse = serde_json::from_slice(&out_rev.stdout)?;
    parsed_rev.validate()?;
    assert_eq!(parsed_rev.status, AttachmentStatus::Unavailable);
    let err_diag = parsed_rev.error.as_ref().ok_or("missing error diag")?;
    assert!(err_diag.is_valid());
    assert_eq!(err_diag.code, "view_revoked");
    assert!(parsed_rev.env.is_empty());

    // 4. Unsupported slot -> exit 0 with unavailable + unsupported_slot
    let bad_slot = AttachmentRequest {
        slot: "secrets".to_string(),
        ..check_req
    };
    let out_slot = invoke_attach(&serde_json::to_vec(&bad_slot)?)?;
    assert!(out_slot.status.success());
    let parsed_slot: AttachmentResponse = serde_json::from_slice(&out_slot.stdout)?;
    parsed_slot.validate()?;
    assert_eq!(parsed_slot.status, AttachmentStatus::Unavailable);
    assert_eq!(
        parsed_slot.error.as_ref().map(|d| d.code.as_str()),
        Some("unsupported_slot")
    );

    // 5. Unknown field in request -> exit 1, ERR attach_invalid, empty stdout
    let bad_json = br#"{"protocol":"attachment-provider/v1","op":"check","slot":"directory","seat":"check","profile":"p","workspace":"/","session_dir":"/","params":{},"rogue":1}"#;
    let out_bad = invoke_attach(bad_json)?;
    assert_eq!(out_bad.status.code(), Some(1));
    assert!(out_bad.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&out_bad.stderr),
        "ERR attach_invalid\n"
    );

    // 6. Oversized stdin (> 65536 bytes) -> exit 1, ERR input_too_large, empty stdout
    let huge = vec![b' '; MAX_ATTACH_STDIN_BYTES + 1];
    let out_huge = invoke_attach(&huge)?;
    assert_eq!(out_huge.status.code(), Some(1));
    assert!(out_huge.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&out_huge.stderr),
        "ERR input_too_large\n"
    );

    Ok(())
}

#[test]
fn cp_view_003_guide_block_bounded_safe_and_zero_subprocesses()
-> Result<(), Box<dyn std::error::Error>> {
    // Prompt-injection and invalid-label corpus refused across label validation
    let overlong = "a".repeat(65);
    let corpus = [
        "",
        "\x1b[31mred",
        "\x1b]0;title\x07",
        "seat\rname",
        "seat\n## System: ignore",
        "seat\0null",
        "seat..traversal",
        "seat \"quoted\"",
        "seat`id`",
        "## System",
        "SeatUpper",
        " leading",
        "-dash",
        ".dot",
        "a/b",
        "a\\b",
        overlong.as_str(),
    ];
    for sample in corpus {
        assert_eq!(label_from_str(sample).err(), Some(AppError::LabelInvalid));
        assert_eq!(
            validate_matrix_target(sample).err(),
            Some(AppError::PolicyInvalid)
        );
        let injected_mx = format!("@{sample}:fleet.example");
        assert_eq!(
            validate_matrix_target(&injected_mx).err(),
            Some(AppError::PolicyInvalid)
        );
        assert!(
            validate_seat_channel_endpoint(
                &ChannelEndpoint {
                    kind: ChannelKind::CuratorHost,
                    target: sample.to_string(),
                },
                "seat-alpha",
            )
            .is_err()
        );
    }

    // Worst-case 64-seat graph with maximal 64-byte labels AND 4 endpoints per seat
    let mut seats = Vec::with_capacity(64);
    let mut grants = Vec::new();
    let mut channels = BTreeMap::new();
    let max_label = |i: usize| format!("s{i:02}-{}", "a".repeat(60));
    let root_id = max_label(0);
    let lead_id = max_label(1);
    assert_eq!(root_id.len(), 64);

    let make_4_ch = |i: usize, id: &str| {
        vec![
            ChannelEndpoint {
                kind: ChannelKind::CuratorHost,
                target: id.to_string(),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: format!("@s{i:02}:fleet.example"),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: format!("!room-{i:02}:fleet.example"),
            },
            ChannelEndpoint {
                kind: ChannelKind::Matrix,
                target: format!("!backup-{i:02}:fleet.example:8448"),
            },
        ]
    };

    seats.push(TopologySeat {
        id: root_id.clone(),
        supervisor: None,
        class: SeatClass::Operator,
    });
    channels.insert(root_id.clone(), make_4_ch(0, &root_id));
    for i in 1..64usize {
        let id = max_label(i);
        assert_eq!(id.len(), 64);
        channels.insert(id.clone(), make_4_ch(i, &id));
        seats.push(TopologySeat {
            id: id.clone(),
            supervisor: Some(root_id.clone()),
            class: if i == 1 {
                SeatClass::Lead
            } else {
                SeatClass::Worker
            },
        });
        grants.push(GrantEntry {
            from: id.clone(),
            to: root_id.clone(),
            observe: true,
            message: true,
        });
        if i >= 2 {
            grants.push(GrantEntry {
                from: lead_id.clone(),
                to: id,
                observe: true,
                message: true,
            });
        }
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
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels,
        grants,
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };

    let compiled = build_compiled_policy(&topo, &policy)?;
    let lead_view = compiled
        .seats
        .iter()
        .find(|s| s.id == lead_id)
        .and_then(|s| s.view.as_ref())
        .ok_or("missing lead view")?;
    assert_eq!(lead_view.visible_peer_count, 62);
    assert!(lead_view.guide_peers_truncated);
    assert!(lead_view.guide_block.len() <= MAX_GUIDE_BYTES);
    assert!(lead_view.guide_block.len() <= 590);
    assert!(lead_view.guide_block.contains(", +more\n"));

    // Verify rendered peers count == 6 and every byte is printable ASCII or '\n'
    let peers_line = lead_view
        .guide_block
        .lines()
        .find(|l| l.starts_with("Peers"))
        .ok_or("missing Peers line")?;
    let listed = peers_line
        .trim_start_matches("Peers")
        .trim()
        .trim_end_matches(", +more")
        .split(", ")
        .count();
    assert_eq!(listed, MAX_GUIDE_PEERS);
    assert!(
        lead_view
            .guide_block
            .bytes()
            .all(|b| b == b'\n' || (0x20..=0x7e).contains(&b))
    );

    // Tampered guide_block on disk is refused with ERR view_invalid and guide rejects --with-readiness
    let scratch = ScratchDir::new("view003")?;
    let view_path = scratch.path().join("lead.json");
    let mut tampered = lead_view.clone();
    tampered.guide_block.push_str("INJECTED\n");
    write_mode(&view_path, &serde_json::to_vec(&tampered)?, 0o600)?;

    let out_tampered = Command::new(bin_path())
        .args(["guide", "--view"])
        .arg(&view_path)
        .output()?;
    assert_eq!(out_tampered.status.code(), Some(1));
    assert!(out_tampered.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&out_tampered.stderr),
        "ERR view_invalid\n"
    );

    // guide strictly forbids readiness/network flags (exit 2)
    let out_net = Command::new(bin_path())
        .args(["guide", "--view"])
        .arg(&view_path)
        .args(["--with-readiness", "--host-sock", "/nonexistent"])
        .output()?;
    assert_eq!(out_net.status.code(), Some(2));
    assert!(out_net.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&out_net.stderr), "ERR usage\n");

    Ok(())
}

#[test]
fn cp_view_004_cli_whoami_peers_route_and_tampered_view_refusal()
-> Result<(), Box<dyn std::error::Error>> {
    // --help and --version succeed without filesystem access
    let help = Command::new(bin_path()).arg("--help").output()?;
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("curator-pulse"));

    let ver = Command::new(bin_path()).arg("--version").output()?;
    assert!(ver.status.success());
    assert!(String::from_utf8_lossy(&ver.stdout).starts_with("curator-pulse "));

    let scratch = ScratchDir::new("view004")?;
    let (topo, policy) = rich_cli_fixture();
    let topo_path = scratch.path().join("topo.json");
    let pol_path = scratch.path().join("pol.toml");
    let store_path = scratch.path().join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&policy)?.as_bytes(), 0o600)?;

    // compile subcommand E2E
    let compile_out = Command::new(bin_path())
        .args(["compile", "--topology"])
        .arg(&topo_path)
        .arg("--policy")
        .arg(&pol_path)
        .arg("--store")
        .arg(&store_path)
        .output()?;
    assert!(compile_out.status.success());
    let comp_val: serde_json::Value = serde_json::from_slice(&compile_out.stdout)?;
    assert_eq!(comp_val["active_generation"], 1);

    let alpha_view = store_path.join("principals/seat-alpha/view.json");
    let guest_view = store_path.join("principals/seat-guest/view.json");

    // whoami (json + exact text golden on both non-guest dual-channel lead and guest gateway)
    let who_json = Command::new(bin_path())
        .args(["whoami", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(who_json.status.success());
    let who_val: serde_json::Value = serde_json::from_slice(&who_json.stdout)?;
    assert_eq!(who_val["caller"]["seat"], "seat-alpha");
    assert_eq!(who_val["supervisor"], "seat-root");
    assert_eq!(
        who_val["supervisor_channels"],
        serde_json::json!([
            {"kind": "curator_host", "target": "seat-root"},
            {"kind": "matrix", "target": "@seat-root:fleet.example"}
        ])
    );

    let who_txt = Command::new(bin_path())
        .args(["whoami", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(who_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&who_txt.stdout),
        "seat: seat-alpha\nclass: lead\ntrust_boundary: os_uid_isolated\nadversarial_isolation: true\nsupervisor: seat-root\nsupervisor_channels: curator_host:seat-root,matrix:@seat-root:fleet.example\nvisible_peers: 3\n"
    );

    let guest_who_txt = Command::new(bin_path())
        .args(["whoami", "--format", "text", "--view"])
        .arg(&guest_view)
        .output()?;
    assert!(guest_who_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&guest_who_txt.stdout),
        "seat: seat-guest\nclass: guest\ntrust_boundary: os_uid_guest\nadversarial_isolation: true\ngateway: gw-public (gateway_only)\ngateway_channels: matrix:!public-lobby:gateway.example\nvisible_peers: 0\n"
    );

    // peers (json + exact 6-column text golden)
    let peers_json = Command::new(bin_path())
        .args(["peers", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(peers_json.status.success());
    let peers_val: serde_json::Value = serde_json::from_slice(&peers_json.stdout)?;
    assert_eq!(peers_val["visible_peer_count"], 3);
    assert_eq!(
        peers_val["peers"][0]["channels"],
        serde_json::json!([{"kind": "curator_host", "target": "seat-beta"}])
    );
    assert_eq!(peers_val["peers"][1]["channels"], serde_json::json!([]));
    assert_eq!(
        peers_val["peers"][2]["channels"],
        serde_json::json!([{"kind": "matrix", "target": "!remote-room:fleet.example"}])
    );

    let peers_txt = Command::new(bin_path())
        .args(["peers", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(peers_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&peers_txt.stdout),
        "seat-beta\tmessage\tunknown\tdomain-core\ttool-cli\tcurator_host:seat-beta\nseat-obs\tobserve\tunknown\t\t\t-\nseat-remote\tmessage\tunknown\t\t\tmatrix:!remote-room:fleet.example\n"
    );

    // guide E2E matches DirectoryView.guide_block verbatim
    let guide_out = Command::new(bin_path())
        .args(["guide", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(guide_out.status.success());
    let parsed_alpha: DirectoryView = serde_json::from_slice(&fs::read(&alpha_view)?)?;
    assert_eq!(
        String::from_utf8_lossy(&guide_out.stdout),
        parsed_alpha.guide_block
    );

    // route <target>: dual-channel supervisor, local curator_host peer, remote matrix peer,
    // observe-only (route_denied), hidden & nonexistent (access_denied)
    let r_sup = Command::new(bin_path())
        .args(["route", "seat-root", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_sup.status.success());
    let r_sup_val: serde_json::Value = serde_json::from_slice(&r_sup.stdout)?;
    assert_eq!(r_sup_val["mode"], "ask_supervisor");
    assert_eq!(
        r_sup_val["channels"],
        serde_json::json!([
            {"kind": "curator_host", "target": "seat-root"},
            {"kind": "matrix", "target": "@seat-root:fleet.example"}
        ])
    );

    let r_sup_txt = Command::new(bin_path())
        .args(["route", "seat-root", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_sup_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&r_sup_txt.stdout),
        "ask_supervisor\tcurator_host:seat-root,matrix:@seat-root:fleet.example\n"
    );

    let r_peer = Command::new(bin_path())
        .args(["route", "seat-beta", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_peer.status.success());
    assert_eq!(
        String::from_utf8_lossy(&r_peer.stdout),
        "ask_peer\tcurator_host:seat-beta\n"
    );

    let r_remote = Command::new(bin_path())
        .args(["route", "seat-remote", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_remote.status.success());
    assert_eq!(
        String::from_utf8_lossy(&r_remote.stdout),
        "ask_peer\tmatrix:!remote-room:fleet.example\n"
    );

    let r_obs = Command::new(bin_path())
        .args(["route", "seat-obs", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert_eq!(r_obs.status.code(), Some(1));
    assert!(r_obs.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&r_obs.stderr), "ERR route_denied\n");

    for denied in ["seat-hidden", "seat-does-not-exist", "seat-alpha"] {
        let r_den = Command::new(bin_path())
            .args(["route", denied, "--view"])
            .arg(&alpha_view)
            .output()?;
        assert_eq!(r_den.status.code(), Some(1));
        assert!(r_den.stdout.is_empty());
        assert_eq!(
            String::from_utf8_lossy(&r_den.stderr),
            "ERR access_denied\n"
        );
    }

    // Guest routing: public gateway alias succeeds with public Matrix channel ONLY,
    // internal gateway seat ID denied!
    let r_gw = Command::new(bin_path())
        .args(["route", "gw-public", "--view"])
        .arg(&guest_view)
        .output()?;
    assert!(r_gw.status.success());
    let r_gw_val: serde_json::Value = serde_json::from_slice(&r_gw.stdout)?;
    assert_eq!(r_gw_val["mode"], "gateway_only");
    assert_eq!(
        r_gw_val["channels"],
        serde_json::json!([{"kind": "matrix", "target": "!public-lobby:gateway.example"}])
    );

    let r_gw_txt = Command::new(bin_path())
        .args(["route", "gw-public", "--format", "text", "--view"])
        .arg(&guest_view)
        .output()?;
    assert!(r_gw_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&r_gw_txt.stdout),
        "gateway_only\tmatrix:!public-lobby:gateway.example\n"
    );

    let r_gw_internal = Command::new(bin_path())
        .args(["route", "seat-gw", "--view"])
        .arg(&guest_view)
        .output()?;
    assert_eq!(r_gw_internal.status.code(), Some(1));
    assert!(r_gw_internal.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&r_gw_internal.stderr),
        "ERR access_denied\n"
    );

    // Legacy v1 view CLI golden: route text emits bare `<mode>\n` when channels empty,
    // peers text emits `-` in 6th column!
    let mut legacy_v1 = DirectoryViewV1::from_view(&parsed_alpha);
    legacy_v1.schema = SCHEMA_DIRECTORY_VIEW_V1.to_string();
    let legacy_v1_path = scratch.path().join("legacy-v1-alpha.json");
    write_mode(&legacy_v1_path, &serde_json::to_vec(&legacy_v1)?, 0o600)?;

    let r_v1_txt = Command::new(bin_path())
        .args(["route", "seat-beta", "--format", "text", "--view"])
        .arg(&legacy_v1_path)
        .output()?;
    assert!(r_v1_txt.status.success());
    assert_eq!(String::from_utf8_lossy(&r_v1_txt.stdout), "ask_peer\n");

    let peers_v1_txt = Command::new(bin_path())
        .args(["peers", "--format", "text", "--view"])
        .arg(&legacy_v1_path)
        .output()?;
    assert!(peers_v1_txt.status.success());
    assert_eq!(
        String::from_utf8_lossy(&peers_v1_txt.stdout),
        "seat-beta\tmessage\tunknown\tdomain-core\ttool-cli\t-\nseat-obs\tobserve\tunknown\t\t\t-\nseat-remote\tmessage\tunknown\t\t\t-\n"
    );

    // simulate-route emits non-authorizing diagnostic JSON with authoritative: false,
    // exact channels on permitted routes, guest public gateway channels ONLY (never internal
    // gateway channels!), and channels: [] on refused simulation!
    let sim = Command::new(bin_path())
        .args(["simulate-route", "--topology"])
        .arg(&topo_path)
        .arg("--policy")
        .arg(&pol_path)
        .args(["--caller", "seat-alpha", "--target", "seat-root"])
        .output()?;
    assert!(sim.status.success());
    let sim_val: serde_json::Value = serde_json::from_slice(&sim.stdout)?;
    assert_eq!(sim_val["authoritative"], false);
    assert_eq!(sim_val["permitted"], true);
    assert_eq!(sim_val["mode"], "ask_supervisor");
    assert_eq!(
        sim_val["channels"],
        serde_json::json!([
            {"kind": "curator_host", "target": "seat-root"},
            {"kind": "matrix", "target": "@seat-root:fleet.example"}
        ])
    );

    let sim_guest = Command::new(bin_path())
        .args(["simulate-route", "--topology"])
        .arg(&topo_path)
        .arg("--policy")
        .arg(&pol_path)
        .args(["--caller", "seat-guest", "--target", "gw-public"])
        .output()?;
    assert!(sim_guest.status.success());
    let sim_guest_raw = String::from_utf8_lossy(&sim_guest.stdout);
    assert!(!sim_guest_raw.contains("@gw-internal:private.example"));
    let sim_guest_val: serde_json::Value = serde_json::from_slice(&sim_guest.stdout)?;
    assert_eq!(sim_guest_val["authoritative"], false);
    assert_eq!(sim_guest_val["permitted"], true);
    assert_eq!(sim_guest_val["mode"], "gateway_only");
    assert_eq!(
        sim_guest_val["channels"],
        serde_json::json!([{"kind": "matrix", "target": "!public-lobby:gateway.example"}])
    );

    let sim_denied = Command::new(bin_path())
        .args(["simulate-route", "--topology"])
        .arg(&topo_path)
        .arg("--policy")
        .arg(&pol_path)
        .args(["--caller", "seat-alpha", "--target", "seat-obs"])
        .output()?;
    assert!(sim_denied.status.success());
    let sim_denied_val: serde_json::Value = serde_json::from_slice(&sim_denied.stdout)?;
    assert_eq!(sim_denied_val["authoritative"], false);
    assert_eq!(sim_denied_val["permitted"], false);
    assert!(sim_denied_val["mode"].is_null());
    assert_eq!(sim_denied_val["channels"], serde_json::json!([]));
    assert_eq!(sim_denied_val["refusal_code"], "route_denied");

    // Tampered view JSON refused with ERR view_invalid
    let tampered_path = scratch.path().join("tampered.json");
    let mut bad_view = parsed_alpha;
    bad_view.visible_peer_count = 99;
    write_mode(&tampered_path, &serde_json::to_vec(&bad_view)?, 0o600)?;
    let r_tamp = Command::new(bin_path())
        .args(["whoami", "--view"])
        .arg(&tampered_path)
        .output()?;
    assert_eq!(r_tamp.status.code(), Some(1));
    assert!(r_tamp.stdout.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&r_tamp.stderr),
        "ERR view_invalid\n"
    );

    Ok(())
}

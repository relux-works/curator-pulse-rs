use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use pulse_cli::compiler::{build_compiled_policy, compile_store, load_and_verify_view, revoke_seat};
use pulse_cli::error::AppError;
use pulse_cli::schema::{
    AttachmentRequest, AttachmentResponse, AttachmentStatus, DirectoryView, ExecutionClass,
    GatewayBinding, GrantEntry, MAX_ATTACH_STDIN_BYTES, MAX_ATTACH_STDOUT_BYTES,
    PROTOCOL_ATTACHMENT_PROVIDER, PROVIDER_NAME, PrincipalBinding, PulsePolicy,
    ROUTE_MODE_GATEWAY_ONLY, SCHEMA_DIRECTORY_VIEW, SCHEMA_PULSE_POLICY, SCHEMA_TOPOLOGY_EXPORT,
    SLOT_DIRECTORY, SeatClass, TopologyExport, TopologySeat, label_from_str,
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

    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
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

    // Alpha view contains ZERO policy_generation key in raw JSON
    let alpha_path = store_path.join("principals/seat-alpha/view.json");
    let raw_alpha = fs::read_to_string(&alpha_path)?;
    assert!(!raw_alpha.contains("policy_generation"));
    let alpha_view = load_and_verify_view(&alpha_path)?;
    assert_eq!(alpha_view.schema, SCHEMA_DIRECTORY_VIEW);
    assert_eq!(alpha_view.supervisor.as_deref(), Some("seat-root"));
    assert!(alpha_view.gateway.is_none());
    assert_eq!(alpha_view.visible_peer_count, 2);

    // Injecting policy_generation or unknown field into directory-view/v1 refuses view_invalid
    let mut val: serde_json::Value = serde_json::from_str(&raw_alpha)?;
    if let Some(obj) = val.as_object_mut() {
        obj.insert("policy_generation".to_string(), serde_json::json!(1));
    }
    let bad_view_path = scratch.path().join("bad-view.json");
    write_mode(&bad_view_path, &serde_json::to_vec(&val)?, 0o600)?;
    assert_eq!(
        load_and_verify_view(&bad_view_path).err(),
        Some(AppError::ViewInvalid)
    );

    // Guest isolation: supervisor == None, peers == [], visible_peer_count == 0,
    // gateway == gw-public/gateway_only, zero internal gateway seat ID leaked!
    let guest_path = store_path.join("principals/seat-guest/view.json");
    let raw_guest = fs::read_to_string(&guest_path)?;
    assert!(!raw_guest.contains("seat-gw"));
    assert!(!raw_guest.contains("policy_generation"));
    let guest_view = load_and_verify_view(&guest_path)?;
    assert!(guest_view.supervisor.is_none());
    assert!(guest_view.peers.is_empty());
    assert_eq!(guest_view.visible_peer_count, 0);
    assert!(!guest_view.guide_peers_truncated);
    let gw = guest_view.gateway.as_ref().ok_or("missing guest gateway")?;
    assert_eq!(gw.alias, "gw-public");
    assert_eq!(gw.route_mode, ROUTE_MODE_GATEWAY_ONLY);
    assert!(guest_view.guide_block.contains("Gateway     gw-public\n"));
    assert!(!guest_view.guide_block.contains("Supervisor"));
    assert!(!guest_view.guide_block.contains("Peers"));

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

    // 2. op == "prepare" with valid precomputed view -> ok, env == {}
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
    }

    // Worst-case 64-seat graph with maximal 64-byte labels where seat 0 observes all 63 peers
    let mut seats = Vec::with_capacity(64);
    let mut grants = Vec::new();
    let max_label = |i: usize| format!("s{i:02}-{}", "a".repeat(60));
    let root_id = max_label(0);
    let lead_id = max_label(1);
    assert_eq!(root_id.len(), 64);

    seats.push(TopologySeat {
        id: root_id.clone(),
        supervisor: None,
        class: SeatClass::Operator,
    });
    for i in 1..64usize {
        let id = max_label(i);
        assert_eq!(id.len(), 64);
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
        grants,
        gateways: vec![],
        principals: vec![],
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

    // whoami (json + text)
    let who_json = Command::new(bin_path())
        .args(["whoami", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(who_json.status.success());
    let who_val: serde_json::Value = serde_json::from_slice(&who_json.stdout)?;
    assert_eq!(who_val["caller"]["seat"], "seat-alpha");
    assert_eq!(who_val["supervisor"], "seat-root");

    let who_txt = Command::new(bin_path())
        .args(["whoami", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(who_txt.status.success());
    assert!(String::from_utf8_lossy(&who_txt.stdout).contains("seat: seat-alpha"));

    // peers (json + text)
    let peers_json = Command::new(bin_path())
        .args(["peers", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(peers_json.status.success());
    let peers_val: serde_json::Value = serde_json::from_slice(&peers_json.stdout)?;
    assert_eq!(peers_val["visible_peer_count"], 2);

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

    // route <target>: supervisor, peer, observe-only (route_denied), hidden & nonexistent (access_denied)
    let r_sup = Command::new(bin_path())
        .args(["route", "seat-root", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_sup.status.success());
    let r_sup_val: serde_json::Value = serde_json::from_slice(&r_sup.stdout)?;
    assert_eq!(r_sup_val["mode"], "ask_supervisor");

    let r_peer = Command::new(bin_path())
        .args(["route", "seat-beta", "--format", "text", "--view"])
        .arg(&alpha_view)
        .output()?;
    assert!(r_peer.status.success());
    assert_eq!(String::from_utf8_lossy(&r_peer.stdout), "ask_peer\n");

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

    // Guest routing: public gateway alias succeeds (gateway_only), internal gateway seat ID denied!
    let r_gw = Command::new(bin_path())
        .args(["route", "gw-public", "--view"])
        .arg(&guest_view)
        .output()?;
    assert!(r_gw.status.success());
    let r_gw_val: serde_json::Value = serde_json::from_slice(&r_gw.stdout)?;
    assert_eq!(r_gw_val["mode"], "gateway_only");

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

    // simulate-route emits non-authorizing diagnostic JSON with authoritative: false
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

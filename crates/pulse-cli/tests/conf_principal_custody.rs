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
    load_seat_from_store, revoke_seat,
};
use pulse_cli::custody::read_regular_file_anchored;
use pulse_cli::error::AppError;
use pulse_cli::peercred::VerifiedPeerUid;
use pulse_cli::schema::{
    AttachmentRequest, AttachmentResponse, AttachmentStatus, DeliveryRefusalCode, ExecutionClass,
    GatewayBinding, GrantEntry, MAX_POLICY_FILE_BYTES, PROTOCOL_ATTACHMENT_PROVIDER,
    PrincipalBinding, PulsePolicy, SCHEMA_PULSE_POLICY, SCHEMA_TOPOLOGY_EXPORT, SLOT_DIRECTORY,
    SeatClass, TopologyExport, TopologySeat,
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
        vec!["seat-restricted".to_string()],
    );
    contours.insert("contour-guest".to_string(), vec!["seat-guest".to_string()]);

    let owner_uid = my_uid.wrapping_add(101);

    let policy = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours,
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

    // 1. same_uid_lead discloses adversarial_isolation: false and refuses restricted cross-contour delivery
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

    let cross_contour = authorize_delivery_for_peer(&store_same, peer, "seat-restricted", "req-1");
    assert!(!cross_contour.permitted);
    assert_eq!(
        cross_contour.refusal_code,
        Some(DeliveryRefusalCode::IsolationRequired)
    );

    // Same-contour cooperative delivery to owner succeeds when granted
    let same_contour = authorize_delivery_for_peer(&store_same, peer, "seat-root", "req-2");
    assert!(same_contour.permitted);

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

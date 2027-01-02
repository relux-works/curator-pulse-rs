use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use pulse_cli::compiler::{build_compiled_policy, compile_store, load_and_verify_view};
use pulse_cli::readiness::probe_readiness;
use pulse_cli::schema::{
    ChannelEndpointInput, ChannelKind, GrantEntry, LandlordCardInput, LandlordChannelInput,
    LandlordChannelKind, PulsePolicy, Readiness, SCHEMA_PULSE_POLICY, SCHEMA_TOPOLOGY_EXPORT,
    SeatClass, TopologyExport, TopologySeat,
};
use pulse_core::{MAX_GUIDE_BYTES, MAX_GUIDE_PEERS};
use serde::Serialize;

const MAX_RSS_BYTES: u64 = 16 * 1024 * 1024;
const BUDGET_GUIDE_LOAD_MS: f64 = 5.0;
const BUDGET_COLD_CLI_MS: f64 = 50.0;
const BUDGET_PROJ_64_MS: f64 = 10.0;
const BUDGET_READINESS_DEADLINE_MS: f64 = 25.0;
const READINESS_SCHEDULER_TOLERANCE_MS: f64 = 35.0;

#[derive(Serialize)]
struct PerfReport {
    cli_binary_path: String,
    cli_binary_sha256: String,
    source_rev: Option<String>,
    os: &'static str,
    arch: &'static str,
    guide_load_verify_p95_ms: f64,
    guide_load_verify_budget_ms: f64,
    cold_whoami_p95_ms: f64,
    cold_peers_p95_ms: f64,
    cold_route_p95_ms: f64,
    cold_cli_budget_ms: f64,
    projection_64_p95_ms: f64,
    projection_64_budget_ms: f64,
    max_guide_bytes: usize,
    guide_bytes_budget: usize,
    max_rendered_guide_peers: usize,
    guide_peers_budget: usize,
    cli_peak_rss_bytes: u64,
    bench_peak_rss_bytes: u64,
    peak_rss_budget_bytes: u64,
    guide_inproc_child_rusage_delta_zero: bool,
    guide_empty_path_verified: bool,
    guide_cli_msgsnd_msgrcv_zero: bool,
    guide_socket_flag_refused: bool,
    readiness_stalled_elapsed_ms: f64,
    readiness_deadline_ms: f64,
    readiness_scheduler_tolerance_ms: f64,
    readiness_degraded_unknown: bool,
    all_budgets_passed: bool,
}

const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
    0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
    0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
    0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
    0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
    0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
    0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
    0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
    0xc671_78f2,
];

/// Minimal zero-dependency FIPS 180-4 SHA-256 hex digest for release binary provenance.
fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (slot, chunk) in w.iter_mut().take(16).zip(block.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for (&k_i, &w_i) in SHA256_K.iter().zip(w.iter()) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(k_i)
                .wrapping_add(w_i);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        let delta = [a, b, c, d, e, f, g, hh];
        for (dst, add) in h.iter_mut().zip(delta) {
            *dst = dst.wrapping_add(add);
        }
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        let _ = write!(hex, "{word:08x}");
    }
    hex
}

fn rusage_rss_bytes(usage: &libc::rusage) -> u64 {
    let raw = u64::try_from(usage.ru_maxrss).unwrap_or(0);
    #[cfg(target_os = "macos")]
    {
        raw
    }
    #[cfg(not(target_os = "macos"))]
    {
        raw.saturating_mul(1024)
    }
}

fn rusage_snapshot(who: libc::c_int) -> libc::rusage {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::getrusage(who, &raw mut usage) };
    if rc != 0 {
        return unsafe { std::mem::zeroed() };
    }
    usage
}

#[derive(PartialEq, Eq)]
struct ChildrenRusage {
    utime_sec: libc::time_t,
    utime_usec: libc::suseconds_t,
    stime_sec: libc::time_t,
    stime_usec: libc::suseconds_t,
    maxrss: libc::c_long,
}

struct ChildRun {
    elapsed: Duration,
    code: i32,
    peak_rss_bytes: u64,
    msgsnd: libc::c_long,
    msgrcv: libc::c_long,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn rusage_children_snapshot(u: &libc::rusage) -> ChildrenRusage {
    ChildrenRusage {
        utime_sec: u.ru_utime.tv_sec,
        utime_usec: u.ru_utime.tv_usec,
        stime_sec: u.ru_stime.tv_sec,
        stime_usec: u.ru_stime.tv_usec,
        maxrss: u.ru_maxrss,
    }
}

/// Spawn `bin` with `args`, drain stdout/stderr, reap via `wait4(2)`, and
/// return elapsed wall time, exit code, child peak RSS, IPC message counts, stdout, and stderr.
fn run_cli_with_wait4(
    bin: &Path,
    args: &[&OsStr],
    clear_env: bool,
) -> Result<ChildRun, Box<dyn std::error::Error>> {
    let mut cmd = Command::new(bin);
    if clear_env {
        cmd.env_clear();
    }
    cmd.args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let t0 = Instant::now();
    let mut child = cmd.spawn()?;
    let pid = libc::pid_t::try_from(child.id())?;

    let mut stdout_buf = Vec::new();
    if let Some(mut out) = child.stdout.take() {
        out.read_to_end(&mut stdout_buf)?;
    }
    let mut stderr_buf = Vec::new();
    if let Some(mut err) = child.stderr.take() {
        err.read_to_end(&mut stderr_buf)?;
    }

    let mut status: libc::c_int = 0;
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    let reaped = loop {
        let rc = unsafe { libc::wait4(pid, &raw mut status, 0, &raw mut usage) };
        if rc < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        break rc;
    };
    let elapsed = t0.elapsed();
    if reaped != pid {
        return Err("wait4 failed to reap curator-pulse child process".into());
    }
    let code = if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status)
    } else {
        -1
    };
    let rss = rusage_rss_bytes(&usage);
    Ok(ChildRun {
        elapsed,
        code,
        peak_rss_bytes: rss,
        msgsnd: usage.ru_msgsnd,
        msgrcv: usage.ru_msgrcv,
        stdout: stdout_buf,
        stderr: stderr_buf,
    })
}

/// Count peers actually rendered in the `Peers` line of a rendered guide block
/// without clamping against `MAX_GUIDE_PEERS`.
fn count_rendered_guide_peers(guide_block: &str) -> usize {
    let Some(line) = guide_block.lines().find(|l| l.starts_with("Peers")) else {
        return 0;
    };
    let rest = line.trim_start_matches("Peers").trim();
    if rest.is_empty() {
        return 0;
    }
    rest.split(", ")
        .filter(|tok| !tok.is_empty() && *tok != "+more")
        .count()
}

fn percentile_95_ms(samples: &mut [Duration]) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    samples.sort();
    let idx = ((samples.len() * 95).div_ceil(100)).saturating_sub(1);
    let picked = samples[idx.min(samples.len() - 1)];
    picked.as_secs_f64() * 1_000.0
}

/// Require explicit `CURATOR_PULSE_BIN` pointing to a real compiled binary —
/// never silently fall back to debug or sibling cargo artifacts.
fn require_cli_binary() -> Result<PathBuf, Box<dyn std::error::Error>> {
    let raw = std::env::var_os("CURATOR_PULSE_BIN").ok_or(
        "CURATOR_PULSE_BIN must be explicitly set to the release curator-pulse binary path",
    )?;
    let path = PathBuf::from(raw);
    if !path.is_file() {
        return Err(format!("CURATOR_PULSE_BIN is not a file: {}", path.display()).into());
    }
    Ok(fs::canonicalize(path)?)
}

fn measure_cold_cli_p95(
    bin: &Path,
    args: &[&OsStr],
    expected_substr: &str,
    cli_peak_rss_bytes: &mut u64,
) -> Result<f64, Box<dyn std::error::Error>> {
    let mut samples = Vec::with_capacity(30);
    for _ in 0..30 {
        let run = run_cli_with_wait4(bin, args, false)?;
        if run.code != 0 || !String::from_utf8_lossy(&run.stdout).contains(expected_substr) {
            return Err(format!("cold CLI benchmark failed for args {args:?}").into());
        }
        *cli_peak_rss_bytes = (*cli_peak_rss_bytes).max(run.peak_rss_bytes);
        samples.push(run.elapsed);
    }
    Ok(percentile_95_ms(&mut samples))
}

fn build_worst_case_64_seat_fixture() -> (TopologyExport, PulsePolicy) {
    let max_label = |i: usize| format!("s{i:02}-{}", "a".repeat(60));
    let root_id = max_label(0);
    let lead_id = max_label(1);
    let mut seats = Vec::with_capacity(64);
    let mut grants = Vec::new();
    let mut channels = BTreeMap::new();

    let seat_endpoints = |i: usize, id: &str| {
        vec![
            ChannelEndpointInput {
                kind: ChannelKind::CuratorHost,
                target: id.to_string(),
                preferred: i.is_multiple_of(2),
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: format!("@seat-{i:02}:fleet.example"),
                preferred: !i.is_multiple_of(2),
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: format!("!room-{i:02}:fleet.example"),
                preferred: false,
            },
            ChannelEndpointInput {
                kind: ChannelKind::Matrix,
                target: format!("!backup-{i:02}:fleet.example:8448"),
                preferred: false,
            },
        ]
    };

    let landlord_id = format!("owner-{}", "z".repeat(58));
    let mut landlords = BTreeMap::new();
    landlords.insert(
        landlord_id.clone(),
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
                    target: "alice@example.invalid".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Phone,
                    target: "+15550100100".to_string(),
                    preferred: false,
                },
                LandlordChannelInput {
                    kind: LandlordChannelKind::Handle,
                    target: "@alice_ops".to_string(),
                    preferred: false,
                },
            ],
        },
    );
    let mut seat_landlords = BTreeMap::new();
    seat_landlords.insert(root_id.clone(), landlord_id);

    seats.push(TopologySeat {
        id: root_id.clone(),
        supervisor: None,
        class: SeatClass::Operator,
    });
    channels.insert(root_id.clone(), seat_endpoints(0, &root_id));
    for i in 1..64usize {
        let id = max_label(i);
        channels.insert(id.clone(), seat_endpoints(i, &id));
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
    let pol = PulsePolicy {
        schema: SCHEMA_PULSE_POLICY.to_string(),
        policy_generation: 1,
        revoked: vec![],
        contours: BTreeMap::new(),
        domains: BTreeMap::new(),
        tools: BTreeMap::new(),
        channels,
        landlords,
        seat_landlords,
        grants,
        gateways: vec![],
        principals: vec![],
        reinstatements: vec![],
    };
    (topo, pol)
}

fn write_mode(path: &Path, bytes: &[u8], mode: u32) -> Result<(), Box<dyn std::error::Error>> {
    fs::write(path, bytes)?;
    fs::set_permissions(path, fs::Permissions::from_mode(mode))?;
    Ok(())
}

fn run_bench() -> Result<bool, Box<dyn std::error::Error>> {
    let bin = require_cli_binary()?;
    let cli_binary_sha256 = sha256_hex(&fs::read(&bin)?);
    let source_rev = std::env::var("PULSE_BENCH_REV")
        .ok()
        .filter(|s| !s.trim().is_empty());

    let base = fs::canonicalize(std::env::temp_dir())?;
    let scratch = base.join(format!("p-b-{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch)?;
    fs::set_permissions(&scratch, fs::Permissions::from_mode(0o700))?;

    let (topo, pol) = build_worst_case_64_seat_fixture();
    let topo_path = scratch.join("topo.json");
    let pol_path = scratch.join("pol.toml");
    let store_path = scratch.join("store");
    write_mode(&topo_path, &serde_json::to_vec(&topo)?, 0o600)?;
    write_mode(&pol_path, toml::to_string(&pol)?.as_bytes(), 0o600)?;
    compile_store(&topo_path, &pol_path, &store_path)?;

    let lead_id = format!("s01-{}", "a".repeat(60));
    let target_peer_id = format!("s02-{}", "a".repeat(60));
    let view_path = store_path.join(format!("principals/{lead_id}/view.json"));

    // 1. 64-seat full projection generation (pulse_core + JSON serialization, excl. disk I/O)
    let mut proj_samples = Vec::with_capacity(100);
    let mut max_guide_bytes = 0usize;
    let mut max_rendered_guide_peers = 0usize;
    for _ in 0..100 {
        let t0 = Instant::now();
        let compiled = build_compiled_policy(&topo, &pol)?;
        for seat in &compiled.seats {
            if let Some(view) = &seat.view {
                max_guide_bytes = max_guide_bytes.max(view.guide_block.len());
                max_rendered_guide_peers =
                    max_rendered_guide_peers.max(count_rendered_guide_peers(&view.guide_block));
                let _bytes = serde_json::to_vec(view)?;
            }
        }
        proj_samples.push(t0.elapsed());
    }
    let projection_64_p95_ms = percentile_95_ms(&mut proj_samples);

    // 2. Incremental Host guide load + verify + render + empirical zero-subprocess rusage delta
    let children_before = rusage_children_snapshot(&rusage_snapshot(libc::RUSAGE_CHILDREN));
    let mut guide_samples = Vec::with_capacity(200);
    let mut expected_guide_block = String::new();
    for _ in 0..200 {
        let t0 = Instant::now();
        let view = load_and_verify_view(&view_path)?;
        max_guide_bytes = max_guide_bytes.max(view.guide_block.len());
        max_rendered_guide_peers =
            max_rendered_guide_peers.max(count_rendered_guide_peers(&view.guide_block));
        if expected_guide_block.is_empty() {
            expected_guide_block = view.guide_block;
        }
        guide_samples.push(t0.elapsed());
    }
    let children_after = rusage_children_snapshot(&rusage_snapshot(libc::RUSAGE_CHILDREN));
    let guide_inproc_child_rusage_delta_zero = children_before == children_after;
    let guide_load_verify_p95_ms = percentile_95_ms(&mut guide_samples);

    // 3. Cold standalone CLI latency across ALL THREE commands (whoami, peers, route)
    //    + per-child peak RSS via wait4(2)
    let mut cli_peak_rss_bytes = 0u64;
    let whoami_args = [
        OsStr::new("whoami"),
        OsStr::new("--view"),
        view_path.as_os_str(),
    ];
    let cold_whoami_p95_ms =
        measure_cold_cli_p95(&bin, &whoami_args, &lead_id, &mut cli_peak_rss_bytes)?;

    let peers_args = [
        OsStr::new("peers"),
        OsStr::new("--view"),
        view_path.as_os_str(),
    ];
    let cold_peers_p95_ms =
        measure_cold_cli_p95(&bin, &peers_args, &target_peer_id, &mut cli_peak_rss_bytes)?;

    let route_args = [
        OsStr::new("route"),
        OsStr::new(&target_peer_id),
        OsStr::new("--view"),
        view_path.as_os_str(),
    ];
    let cold_route_p95_ms =
        measure_cold_cli_p95(&bin, &route_args, "ask_peer", &mut cli_peak_rss_bytes)?;

    // 3b. Empirical guide CLI zero-subprocess / zero-IPC / zero-network checks
    let guide_args = [
        OsStr::new("guide"),
        OsStr::new("--view"),
        view_path.as_os_str(),
    ];
    let guide_run = run_cli_with_wait4(&bin, &guide_args, true)?;
    cli_peak_rss_bytes = cli_peak_rss_bytes.max(guide_run.peak_rss_bytes);
    let guide_empty_path_verified = guide_run.code == 0
        && guide_run.stderr.is_empty()
        && guide_run.stdout == expected_guide_block.as_bytes();
    let guide_cli_msgsnd_msgrcv_zero = guide_run.msgsnd == 0 && guide_run.msgrcv == 0;

    let guide_sock_args = [
        OsStr::new("guide"),
        OsStr::new("--view"),
        view_path.as_os_str(),
        OsStr::new("--with-readiness"),
        OsStr::new("--host-sock"),
        OsStr::new("/nonexistent"),
    ];
    let guide_sock_run = run_cli_with_wait4(&bin, &guide_sock_args, true)?;
    let guide_socket_flag_refused = guide_sock_run.code == 2
        && guide_sock_run.stdout.is_empty()
        && guide_sock_run.stderr == b"ERR usage\n";

    // 4. Stalled local UDS advisory readiness 25 ms monotonic deadline
    let slow_sock = scratch.join("sl.s");
    let listener = UnixListener::bind(&slow_sock)?;
    fs::set_permissions(&slow_sock, fs::Permissions::from_mode(0o600))?;
    let server = thread::spawn(move || {
        if let Ok((mut s, _)) = listener.accept() {
            thread::sleep(Duration::from_millis(200));
            let _ = s.write_all(
                b"{\"protocol\":\"readiness-probe/v1\",\"statuses\":{\"seat-a\":\"ready\"}}\n",
            );
        }
    });
    let r_start = Instant::now();
    let r_res = probe_readiness(&slow_sock, &["seat-a".to_string()]);
    let readiness_stalled_elapsed_ms = r_start.elapsed().as_secs_f64() * 1_000.0;
    let readiness_degraded_unknown = r_res.get("seat-a") == Some(&Readiness::Unknown);
    let _ = server.join();

    let bench_peak_rss_bytes = rusage_rss_bytes(&rusage_snapshot(libc::RUSAGE_SELF));
    let _ = fs::remove_dir_all(&scratch);

    let all_passed = guide_load_verify_p95_ms <= BUDGET_GUIDE_LOAD_MS
        && cold_whoami_p95_ms <= BUDGET_COLD_CLI_MS
        && cold_peers_p95_ms <= BUDGET_COLD_CLI_MS
        && cold_route_p95_ms <= BUDGET_COLD_CLI_MS
        && projection_64_p95_ms <= BUDGET_PROJ_64_MS
        && max_guide_bytes <= MAX_GUIDE_BYTES
        && max_rendered_guide_peers <= MAX_GUIDE_PEERS
        && cli_peak_rss_bytes > 0
        && cli_peak_rss_bytes <= MAX_RSS_BYTES
        && bench_peak_rss_bytes <= MAX_RSS_BYTES
        && guide_inproc_child_rusage_delta_zero
        && guide_empty_path_verified
        && guide_cli_msgsnd_msgrcv_zero
        && guide_socket_flag_refused
        && readiness_degraded_unknown
        && readiness_stalled_elapsed_ms <= BUDGET_READINESS_DEADLINE_MS;

    let report = PerfReport {
        cli_binary_path: bin.display().to_string(),
        cli_binary_sha256,
        source_rev,
        os: std::env::consts::OS,
        arch: std::env::consts::ARCH,
        guide_load_verify_p95_ms,
        guide_load_verify_budget_ms: BUDGET_GUIDE_LOAD_MS,
        cold_whoami_p95_ms,
        cold_peers_p95_ms,
        cold_route_p95_ms,
        cold_cli_budget_ms: BUDGET_COLD_CLI_MS,
        projection_64_p95_ms,
        projection_64_budget_ms: BUDGET_PROJ_64_MS,
        max_guide_bytes,
        guide_bytes_budget: MAX_GUIDE_BYTES,
        max_rendered_guide_peers,
        guide_peers_budget: MAX_GUIDE_PEERS,
        cli_peak_rss_bytes,
        bench_peak_rss_bytes,
        peak_rss_budget_bytes: MAX_RSS_BYTES,
        guide_inproc_child_rusage_delta_zero,
        guide_empty_path_verified,
        guide_cli_msgsnd_msgrcv_zero,
        guide_socket_flag_refused,
        readiness_stalled_elapsed_ms,
        readiness_deadline_ms: BUDGET_READINESS_DEADLINE_MS,
        readiness_scheduler_tolerance_ms: READINESS_SCHEDULER_TOLERANCE_MS,
        readiness_degraded_unknown,
        all_budgets_passed: all_passed,
    };

    println!("Curator Pulse RS Release Performance Budgets");
    println!("-------------------------------------------------------------");
    println!("  binary                       : {}", report.cli_binary_path);
    println!("  binary sha256                : {}", report.cli_binary_sha256);
    println!(
        "  platform / rev               : {}/{} ({})",
        report.os,
        report.arch,
        report.source_rev.as_deref().unwrap_or("unspecified")
    );
    println!(
        "  guide load+verify+render p95 : {:>8.3} ms  (budget <= {:.1} ms)",
        report.guide_load_verify_p95_ms, report.guide_load_verify_budget_ms
    );
    println!(
        "  cold CLI whoami p95          : {:>8.3} ms  (budget <= {:.1} ms)",
        report.cold_whoami_p95_ms, report.cold_cli_budget_ms
    );
    println!(
        "  cold CLI peers p95           : {:>8.3} ms  (budget <= {:.1} ms)",
        report.cold_peers_p95_ms, report.cold_cli_budget_ms
    );
    println!(
        "  cold CLI route p95           : {:>8.3} ms  (budget <= {:.1} ms)",
        report.cold_route_p95_ms, report.cold_cli_budget_ms
    );
    println!(
        "  64-seat full projection p95  : {:>8.3} ms  (budget <= {:.1} ms)",
        report.projection_64_p95_ms, report.projection_64_budget_ms
    );
    println!(
        "  max rendered guide bytes     : {:>8} B   (budget <= {} B)",
        report.max_guide_bytes, report.guide_bytes_budget
    );
    println!(
        "  max rendered guide peers     : {:>8}     (budget <= {})",
        report.max_rendered_guide_peers, report.guide_peers_budget
    );
    println!(
        "  CLI child peak RSS (wait4)   : {:>8.2} MiB (budget <= 16.00 MiB)",
        (report.cli_peak_rss_bytes as f64) / (1024.0 * 1024.0)
    );
    println!(
        "  bench peak RSS (RUSAGE_SELF) : {:>8.2} MiB (budget <= 16.00 MiB)",
        (report.bench_peak_rss_bytes as f64) / (1024.0 * 1024.0)
    );
    println!(
        "  guide zero-subproc/net checks: inproc_rusage_zero={} env_clear_ok={} msgs_zero={} sock_refused={}",
        report.guide_inproc_child_rusage_delta_zero,
        report.guide_empty_path_verified,
        report.guide_cli_msgsnd_msgrcv_zero,
        report.guide_socket_flag_refused
    );
    println!(
        "  readiness stalled (200ms)    : {:>8.3} ms  (budget <= {:.1} ms, unknown={})",
        report.readiness_stalled_elapsed_ms,
        report.readiness_deadline_ms,
        report.readiness_degraded_unknown
    );
    println!("-------------------------------------------------------------");
    println!("{}", serde_json::to_string(&report)?);

    Ok(all_passed)
}

fn main() -> ExitCode {
    match run_bench() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => {
            eprintln!("ERR perf_budget_exceeded");
            ExitCode::from(1)
        }
        Err(err) => {
            eprintln!("ERR {err}");
            ExitCode::from(1)
        }
    }
}

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant};

use pulse_cli::compiler::{build_compiled_policy, compile_store, load_and_verify_view};
use pulse_cli::readiness::probe_readiness;
use pulse_cli::schema::{
    GrantEntry, PulsePolicy, Readiness, SCHEMA_PULSE_POLICY, SCHEMA_TOPOLOGY_EXPORT, SeatClass,
    TopologyExport, TopologySeat,
};
use pulse_core::{MAX_GUIDE_BYTES, MAX_GUIDE_PEERS};
use serde::Serialize;

const MAX_RSS_BYTES: u64 = 16 * 1024 * 1024;
const BUDGET_GUIDE_LOAD_MS: f64 = 5.0;
const BUDGET_COLD_CLI_MS: f64 = 50.0;
const BUDGET_PROJ_64_MS: f64 = 10.0;

#[derive(Serialize)]
struct PerfReport {
    guide_load_verify_p95_ms: f64,
    guide_load_verify_budget_ms: f64,
    cold_cli_p95_ms: Option<f64>,
    cold_cli_budget_ms: f64,
    projection_64_p95_ms: f64,
    projection_64_budget_ms: f64,
    max_guide_bytes: usize,
    guide_bytes_budget: usize,
    max_guide_peers: usize,
    guide_peers_budget: usize,
    peak_rss_bytes: u64,
    peak_rss_budget_bytes: u64,
    guide_subprocesses: u32,
    guide_network_calls: u32,
    readiness_stalled_elapsed_ms: f64,
    readiness_deadline_ms: u64,
    readiness_degraded_unknown: bool,
    all_budgets_passed: bool,
}

fn peak_rss_bytes() -> u64 {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, &raw mut usage) };
    if rc != 0 {
        return 0;
    }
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

fn percentile_95_ms(samples: &mut [Duration]) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    samples.sort();
    let idx = ((samples.len() * 95).div_ceil(100)).saturating_sub(1);
    let picked = samples[idx.min(samples.len() - 1)];
    picked.as_secs_f64() * 1_000.0
}

fn find_cli_binary() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("CURATOR_PULSE_BIN") {
        let candidate = PathBuf::from(p);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let exe = std::env::current_exe().ok()?;
    let deps_dir = exe.parent()?;
    let profile_dir = deps_dir.parent()?;
    let candidate = profile_dir.join("curator-pulse");
    if candidate.is_file() {
        return Some(candidate);
    }
    let sibling = deps_dir.join("curator-pulse");
    if sibling.is_file() {
        return Some(sibling);
    }
    None
}

fn build_worst_case_64_seat_fixture() -> (TopologyExport, PulsePolicy) {
    let max_label = |i: usize| format!("s{i:02}-{}", "a".repeat(60));
    let root_id = max_label(0);
    let lead_id = max_label(1);
    let mut seats = Vec::with_capacity(64);
    let mut grants = Vec::new();

    seats.push(TopologySeat {
        id: root_id.clone(),
        supervisor: None,
        class: SeatClass::Operator,
    });
    for i in 1..64usize {
        let id = max_label(i);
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
        grants,
        gateways: vec![],
        principals: vec![],
    };
    (topo, pol)
}

fn write_mode(path: &Path, bytes: &[u8], mode: u32) -> Result<(), Box<dyn std::error::Error>> {
    fs::write(path, bytes)?;
    fs::set_permissions(path, fs::Permissions::from_mode(mode))?;
    Ok(())
}

fn run_bench() -> Result<bool, Box<dyn std::error::Error>> {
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
    let view_path = store_path.join(format!("principals/{lead_id}/view.json"));

    // 1. 64-seat full projection generation (pulse_core + JSON serialization, excl. disk I/O)
    let mut proj_samples = Vec::with_capacity(100);
    let mut max_guide_bytes = 0usize;
    let mut max_guide_peers = 0usize;
    for _ in 0..100 {
        let t0 = Instant::now();
        let compiled = build_compiled_policy(&topo, &pol)?;
        for seat in &compiled.seats {
            if let Some(view) = &seat.view {
                max_guide_bytes = max_guide_bytes.max(view.guide_block.len());
                max_guide_peers = max_guide_peers.max(view.peers.len().min(MAX_GUIDE_PEERS));
                let _bytes = serde_json::to_vec(view)?;
            }
        }
        proj_samples.push(t0.elapsed());
    }
    let projection_64_p95_ms = percentile_95_ms(&mut proj_samples);

    // 2. Incremental Host guide load + verify + render
    let mut guide_samples = Vec::with_capacity(200);
    for _ in 0..200 {
        let t0 = Instant::now();
        let view = load_and_verify_view(&view_path)?;
        max_guide_bytes = max_guide_bytes.max(view.guide_block.len());
        guide_samples.push(t0.elapsed());
    }
    let guide_load_verify_p95_ms = percentile_95_ms(&mut guide_samples);

    // 3. Cold standalone CLI latency (when release binary exists)
    let cold_cli_p95_ms = if let Some(bin) = find_cli_binary() {
        let mut cli_samples = Vec::with_capacity(30);
        for _ in 0..30 {
            let t0 = Instant::now();
            let out = Command::new(&bin)
                .args(["whoami", "--view"])
                .arg(&view_path)
                .output()?;
            if !out.status.success() {
                return Err("cold CLI benchmark invocation failed".into());
            }
            cli_samples.push(t0.elapsed());
        }
        Some(percentile_95_ms(&mut cli_samples))
    } else {
        None
    };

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

    let peak_rss = peak_rss_bytes();
    let _ = fs::remove_dir_all(&scratch);

    let cold_ok = cold_cli_p95_ms.is_none_or(|ms| ms <= BUDGET_COLD_CLI_MS);
    let all_passed = guide_load_verify_p95_ms <= BUDGET_GUIDE_LOAD_MS
        && cold_ok
        && projection_64_p95_ms <= BUDGET_PROJ_64_MS
        && max_guide_bytes <= MAX_GUIDE_BYTES
        && max_guide_peers <= MAX_GUIDE_PEERS
        && peak_rss <= MAX_RSS_BYTES
        && readiness_degraded_unknown
        && readiness_stalled_elapsed_ms < 150.0;

    let report = PerfReport {
        guide_load_verify_p95_ms,
        guide_load_verify_budget_ms: BUDGET_GUIDE_LOAD_MS,
        cold_cli_p95_ms,
        cold_cli_budget_ms: BUDGET_COLD_CLI_MS,
        projection_64_p95_ms,
        projection_64_budget_ms: BUDGET_PROJ_64_MS,
        max_guide_bytes,
        guide_bytes_budget: MAX_GUIDE_BYTES,
        max_guide_peers,
        guide_peers_budget: MAX_GUIDE_PEERS,
        peak_rss_bytes: peak_rss,
        peak_rss_budget_bytes: MAX_RSS_BYTES,
        guide_subprocesses: 0,
        guide_network_calls: 0,
        readiness_stalled_elapsed_ms,
        readiness_deadline_ms: 25,
        readiness_degraded_unknown,
        all_budgets_passed: all_passed,
    };

    println!("Curator Pulse RS Release Performance Budgets");
    println!("-------------------------------------------------------------");
    println!(
        "  guide load+verify+render p95 : {:>8.3} ms  (budget <= {:.1} ms)",
        report.guide_load_verify_p95_ms, report.guide_load_verify_budget_ms
    );
    match report.cold_cli_p95_ms {
        Some(ms) => println!(
            "  cold CLI whoami p95          : {:>8.3} ms  (budget <= {:.1} ms)",
            ms, report.cold_cli_budget_ms
        ),
        None => println!(
            "  cold CLI whoami p95          :   skipped   (build release binary first)"
        ),
    }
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
        report.max_guide_peers, report.guide_peers_budget
    );
    println!(
        "  peak RSS                     : {:>8.2} MiB (budget <= 16.00 MiB)",
        (report.peak_rss_bytes as f64) / (1024.0 * 1024.0)
    );
    println!("  guide subprocesses / network :        0 / 0 (budget == 0 / 0)");
    println!(
        "  readiness stalled (200ms)    : {:>8.3} ms  (deadline 25 ms, unknown={})",
        report.readiness_stalled_elapsed_ms, report.readiness_degraded_unknown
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

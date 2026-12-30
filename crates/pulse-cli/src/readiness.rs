use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::time::{Duration, Instant};

use crate::custody::verify_socket_path_custody;
use crate::schema::{
    DirectoryView, MAX_READINESS_FRAME_BYTES, MAX_READINESS_TARGETS, PROTOCOL_READINESS_PROBE,
    Readiness, ReadinessProbeRequest, ReadinessProbeResponse, label_from_str,
};

pub const READINESS_DEADLINE: Duration = Duration::from_millis(25);

fn unknown_map(targets: &[String]) -> BTreeMap<String, Readiness> {
    targets
        .iter()
        .map(|t| (t.clone(), Readiness::Unknown))
        .collect()
}

fn remaining(deadline: Instant) -> Option<Duration> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|d| !d.is_zero())
}

/// Probe advisory peer readiness over a local Unix domain socket under one
/// single monotonic `25 ms` wall-clock deadline captured BEFORE custody,
/// connect, write, or read. Fails closed to `Readiness::Unknown` on any
/// error, timeout, oversized frame, or malformed response without ever adding
/// unlisted seats.
pub fn probe_readiness(sock_path: &Path, targets: &[String]) -> BTreeMap<String, Readiness> {
    probe_readiness_with_budget(sock_path, targets, READINESS_DEADLINE)
}

pub fn probe_readiness_with_budget(
    sock_path: &Path,
    targets: &[String],
    budget: Duration,
) -> BTreeMap<String, Readiness> {
    let deadline = Instant::now() + budget;
    let mut result = unknown_map(targets);

    let bounded_targets: Vec<String> = targets
        .iter()
        .take(MAX_READINESS_TARGETS)
        .filter(|t| label_from_str(t).is_ok())
        .cloned()
        .collect();
    if bounded_targets.is_empty() {
        return result;
    }

    let req = ReadinessProbeRequest {
        protocol: PROTOCOL_READINESS_PROBE.to_string(),
        targets: bounded_targets.clone(),
    };
    let Ok(mut req_bytes) = serde_json::to_vec(&req) else {
        return result;
    };
    req_bytes.push(b'\n');
    if req_bytes.len() > MAX_READINESS_FRAME_BYTES {
        return result;
    }

    if remaining(deadline).is_none() || verify_socket_path_custody(sock_path).is_err() {
        return result;
    }

    if remaining(deadline).is_none() {
        return result;
    }
    let Ok(mut stream) = UnixStream::connect(sock_path) else {
        return result;
    };

    let Some(rem_write) = remaining(deadline) else {
        return result;
    };
    if stream.set_write_timeout(Some(rem_write)).is_err()
        || stream.write_all(&req_bytes).is_err()
        || stream.flush().is_err()
    {
        return result;
    }

    let mut resp_buf = Vec::with_capacity(256);
    let mut chunk = [0u8; 256];
    let mut found_newline = false;
    loop {
        let Some(rem_read) = remaining(deadline) else {
            return result;
        };
        if stream.set_read_timeout(Some(rem_read)).is_err() {
            return result;
        }
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if let Some(pos) = chunk[..n].iter().position(|&b| b == b'\n') {
                    resp_buf.extend_from_slice(&chunk[..pos]);
                    found_newline = true;
                    break;
                }
                resp_buf.extend_from_slice(&chunk[..n]);
                if resp_buf.len() > MAX_READINESS_FRAME_BYTES {
                    return result;
                }
            }
            Err(_) => return result,
        }
    }

    if !found_newline
        || resp_buf.is_empty()
        || resp_buf.len() > MAX_READINESS_FRAME_BYTES
        || Instant::now() > deadline
    {
        return result;
    }

    let Ok(parsed) = serde_json::from_slice::<ReadinessProbeResponse>(&resp_buf) else {
        return result;
    };
    if parsed.protocol != PROTOCOL_READINESS_PROBE {
        return result;
    }

    for seat in &bounded_targets {
        if let Some(&status) = parsed.statuses.get(seat)
            && let Some(slot) = result.get_mut(seat)
        {
            *slot = status;
        }
    }

    result
}

/// Apply advisory readiness statuses to an already-verified `DirectoryView`
/// strictly for existing authorized `peers` (never adding or removing peers).
pub fn apply_readiness_to_view(view: &mut DirectoryView, sock_path: &Path) {
    let targets: Vec<String> = view.peers.iter().map(|p| p.seat.clone()).collect();
    let statuses = probe_readiness(sock_path, &targets);
    for peer in &mut view.peers {
        peer.readiness = statuses
            .get(&peer.seat)
            .copied()
            .unwrap_or(Readiness::Unknown);
    }
}

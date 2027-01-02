use std::collections::BTreeMap;
use std::io::{ErrorKind, Read, Write};
use std::os::fd::AsRawFd;
use std::path::Path;
use std::time::{Duration, Instant};

use crate::custody::{connect_unix_nonblocking, poll_fd_ready, verify_socket_path_custody};
use crate::schema::{
    DirectoryView, MAX_READINESS_FRAME_BYTES, MAX_READINESS_TARGETS, PROTOCOL_READINESS_PROBE,
    Readiness, ReadinessProbeRequest, ReadinessProbeResponse, from_json_slice_strict,
    label_from_str,
};

pub const READINESS_DEADLINE: Duration = Duration::from_millis(25);
const IO_WAKE_MARGIN: Duration = Duration::from_millis(3);
const IO_MARGIN_THRESHOLD: Duration = Duration::from_millis(5);

fn unknown_map(targets: &[String]) -> BTreeMap<String, Readiness> {
    targets
        .iter()
        .map(|t| (t.clone(), Readiness::Unknown))
        .collect()
}

/// Probe advisory peer readiness over a local Unix domain socket under one
/// single monotonic `25 ms` wall-clock deadline captured BEFORE custody,
/// non-blocking connect, write, read, and JSON decoding. Fails closed to
/// `Readiness::Unknown` on any error, timeout, oversized frame, or malformed
/// response without ever adding unlisted seats.
pub fn probe_readiness(sock_path: &Path, targets: &[String]) -> BTreeMap<String, Readiness> {
    probe_readiness_with_budget(sock_path, targets, READINESS_DEADLINE)
}

pub fn probe_readiness_with_budget(
    sock_path: &Path,
    targets: &[String],
    budget: Duration,
) -> BTreeMap<String, Readiness> {
    let start = Instant::now();
    let hard_deadline = start + budget;
    let io_deadline = if budget > IO_MARGIN_THRESHOLD {
        start + budget.saturating_sub(IO_WAKE_MARGIN)
    } else {
        hard_deadline
    };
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

    if Instant::now() >= io_deadline || verify_socket_path_custody(sock_path).is_err() {
        return result;
    }

    let Ok(mut stream) = connect_unix_nonblocking(sock_path, io_deadline) else {
        return result;
    };
    let fd = stream.as_raw_fd();

    let mut written = 0usize;
    while written < req_bytes.len() {
        if Instant::now() >= io_deadline {
            return result;
        }
        match stream.write(&req_bytes[written..]) {
            Ok(0) => return result,
            Ok(n) => written += n,
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                if !poll_fd_ready(fd, true, io_deadline) {
                    return result;
                }
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return result,
        }
    }

    let mut resp_buf = Vec::with_capacity(256);
    let mut chunk = [0u8; 256];
    let mut found_newline = false;
    loop {
        if Instant::now() >= io_deadline {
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
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                if !poll_fd_ready(fd, false, io_deadline) {
                    return result;
                }
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return result,
        }
    }

    if !found_newline
        || resp_buf.is_empty()
        || resp_buf.len() > MAX_READINESS_FRAME_BYTES
        || Instant::now() > hard_deadline
    {
        return result;
    }

    let Ok(parsed) = from_json_slice_strict::<ReadinessProbeResponse>(&resp_buf) else {
        return result;
    };
    if parsed.protocol != PROTOCOL_READINESS_PROBE || Instant::now() > hard_deadline {
        return result;
    }

    for seat in &bounded_targets {
        if let Some(&status) = parsed.statuses.get(seat)
            && let Some(slot) = result.get_mut(seat)
        {
            *slot = status;
        }
    }

    if Instant::now() > hard_deadline {
        return unknown_map(targets);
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

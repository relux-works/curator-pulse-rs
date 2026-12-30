use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

use crate::compiler::{load_and_verify_view, load_seat_from_store};
use crate::error::AppError;
use crate::peercred::VerifiedPeerUid;
use crate::schema::{
    AttachmentDiagnostic, AttachmentRequest, AttachmentResponse, AttachmentStatus,
    MAX_ATTACH_STDIN_BYTES, MAX_ATTACH_STDOUT_BYTES, PROTOCOL_ATTACHMENT_PROVIDER, PROVIDER_NAME,
    SLOT_DIRECTORY, label_from_str,
};

fn ok_response() -> AttachmentResponse {
    AttachmentResponse {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        provider: PROVIDER_NAME.to_string(),
        status: AttachmentStatus::Ok,
        env: BTreeMap::new(),
        warnings: Vec::new(),
        error: None,
        ingress: false,
    }
}

fn unavailable_response(code: &str, message: &str, hint: Option<&str>) -> AttachmentResponse {
    AttachmentResponse {
        protocol: PROTOCOL_ATTACHMENT_PROVIDER.to_string(),
        provider: PROVIDER_NAME.to_string(),
        status: AttachmentStatus::Unavailable,
        env: BTreeMap::new(),
        warnings: Vec::new(),
        error: Some(AttachmentDiagnostic::new(
            code,
            message,
            hint.map(str::to_string),
        )),
        ingress: false,
    }
}

/// Evaluate a parsed `SPEC-025` `AttachmentRequest` for `slot = "directory"`.
/// Always emits strictly closed 7-field `AttachmentResponse` with `env: {}`
/// (zero `CURATOR_*` keys) and `ingress: false`. Never uses `req.seat` for authorization.
pub fn handle_attachment_request(req: &AttachmentRequest) -> AttachmentResponse {
    if req.protocol != PROTOCOL_ATTACHMENT_PROVIDER {
        return unavailable_response(
            "invalid_request",
            "unsupported attachment protocol version",
            Some("use attachment-provider/v1"),
        );
    }
    if req.slot != SLOT_DIRECTORY {
        return unavailable_response(
            "unsupported_slot",
            "curator-pulse only implements the directory slot",
            Some("set slot to directory"),
        );
    }

    match req.op.as_str() {
        "check" => {
            if req.seat == "check" {
                return ok_response();
            }
            if label_from_str(&req.seat).is_err() {
                return unavailable_response(
                    "invalid_request",
                    "attachment check seat label is invalid",
                    None,
                );
            }
            if let Some(view_path) = req.params.get("view") {
                return check_view_path(Path::new(view_path));
            }
            ok_response()
        }
        "prepare" => {
            if let Some(view_path) = req.params.get("view") {
                return check_view_path(Path::new(view_path));
            }
            if let Some(store_path) = req.params.get("store") {
                let peer = match VerifiedPeerUid::from_current_process() {
                    Ok(uid) => uid,
                    Err(_) => {
                        return unavailable_response(
                            "custody_failed",
                            "failed to verify kernel process principal",
                            None,
                        );
                    }
                };
                return match load_seat_from_store(Path::new(store_path), peer) {
                    Ok(_view) => ok_response(),
                    Err(AppError::Revoked) => unavailable_response(
                        "view_revoked",
                        "directory projection is revoked for this principal",
                        None,
                    ),
                    Err(AppError::InputCustody | AppError::InputTooLarge) => unavailable_response(
                        "custody_failed",
                        "directory store failed custody verification",
                        None,
                    ),
                    Err(_) => unavailable_response(
                        "view_missing",
                        "directory projection is unavailable for this principal",
                        None,
                    ),
                };
            }
            unavailable_response(
                "view_missing",
                "no precomputed directory view or store configured",
                Some("pass params.view or params.store"),
            )
        }
        _ => unavailable_response(
            "invalid_request",
            "unsupported attachment operation",
            Some("use op check or prepare"),
        ),
    }
}

fn check_view_path(path: &Path) -> AttachmentResponse {
    match load_and_verify_view(path) {
        Ok(_view) => ok_response(),
        Err(AppError::Revoked) => unavailable_response(
            "view_revoked",
            "directory projection has been revoked",
            None,
        ),
        Err(AppError::InputCustody | AppError::InputTooLarge) => unavailable_response(
            "custody_failed",
            "directory view failed custody verification",
            None,
        ),
        Err(_) => unavailable_response(
            "view_missing",
            "directory view is missing or invalid",
            None,
        ),
    }
}

/// Process raw stdin bytes for `curator-pulse attach-provider`, enforcing
/// `<= 65536` B input and output framing caps and strict `SPEC-025` response validity.
pub fn handle_attachment_bytes(stdin_bytes: &[u8]) -> Result<Vec<u8>, AppError> {
    if stdin_bytes.len() > MAX_ATTACH_STDIN_BYTES {
        return Err(AppError::InputTooLarge);
    }
    let req: AttachmentRequest =
        serde_json::from_slice(stdin_bytes).map_err(|_| AppError::AttachInvalid)?;
    let resp = handle_attachment_request(&req);
    resp.validate()?;
    let mut out = serde_json::to_vec(&resp).map_err(|_| AppError::AttachInvalid)?;
    out.push(b'\n');
    if out.len() > MAX_ATTACH_STDOUT_BYTES {
        return Err(AppError::AttachInvalid);
    }
    Ok(out)
}

pub fn run_attach_provider_reader<R: Read>(reader: R) -> Result<Vec<u8>, AppError> {
    let limit = u64::try_from(MAX_ATTACH_STDIN_BYTES)
        .unwrap_or(u64::MAX - 1)
        .saturating_add(1);
    let mut buf = Vec::new();
    reader
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|_| AppError::IoFailed)?;
    if buf.len() > MAX_ATTACH_STDIN_BYTES {
        return Err(AppError::InputTooLarge);
    }
    handle_attachment_bytes(&buf)
}

use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

use crate::compiler::{load_and_verify_view, load_seat_from_store};
use crate::error::AppError;
use crate::peercred::VerifiedPeerUid;
use crate::schema::{
    AttachmentDiagnostic, AttachmentRequest, AttachmentResponse, AttachmentStatus,
    MAX_ATTACH_STDIN_BYTES, MAX_ATTACH_STDOUT_BYTES, PROTOCOL_ATTACHMENT_PROVIDER, PROVIDER_NAME,
    SLOT_DIRECTORY, from_json_slice_strict, label_from_str,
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

    if req.params.contains_key("view") && req.params.contains_key("store") {
        return unavailable_response(
            "invalid_request",
            "params.view and params.store are mutually exclusive",
            Some("pass only one of params.view or params.store"),
        );
    }

    match req.op.as_str() {
        "check" => {
            let expected_seat = if req.seat == "check" {
                None
            } else {
                if label_from_str(&req.seat).is_err() {
                    return unavailable_response(
                        "invalid_request",
                        "attachment check seat label is invalid",
                        None,
                    );
                }
                Some(req.seat.as_str())
            };
            if let Some(view_path) = req.params.get("view") {
                return check_view_path(Path::new(view_path), expected_seat);
            }
            if let Some(store_path) = req.params.get("store") {
                return check_store_path(Path::new(store_path), expected_seat);
            }
            ok_response()
        }
        "prepare" => {
            if label_from_str(&req.seat).is_err() {
                return unavailable_response(
                    "invalid_request",
                    "attachment prepare seat label is invalid",
                    None,
                );
            }
            let expected_seat = Some(req.seat.as_str());
            if let Some(view_path) = req.params.get("view") {
                return check_view_path(Path::new(view_path), expected_seat);
            }
            if let Some(store_path) = req.params.get("store") {
                return check_store_path(Path::new(store_path), expected_seat);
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

fn check_store_path(path: &Path, expected_seat: Option<&str>) -> AttachmentResponse {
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
    match load_seat_from_store(path, peer) {
        Ok(view) => {
            if let Some(seat) = expected_seat
                && view.caller.seat != seat
            {
                return unavailable_response(
                    "principal_mismatch",
                    "directory projection seat does not match requested seat",
                    None,
                );
            }
            ok_response()
        }
        Err(AppError::Revoked) => unavailable_response(
            "view_revoked",
            "directory projection is revoked for this principal",
            None,
        ),
        Err(AppError::PrincipalMismatch) => unavailable_response(
            "principal_mismatch",
            "directory projection seat does not match bound principal",
            None,
        ),
        Err(
            AppError::InputCustody
            | AppError::InputTooLarge
            | AppError::ViewInvalid
            | AppError::LabelInvalid
            | AppError::LandlordInvalid
            | AppError::LandlordMissing
            | AppError::LandlordUnknown,
        ) => unavailable_response(
            "custody_failed",
            "directory store failed custody or integrity verification",
            None,
        ),
        Err(_) => unavailable_response(
            "view_missing",
            "directory projection is unavailable for this principal",
            None,
        ),
    }
}

fn check_view_path(path: &Path, expected_seat: Option<&str>) -> AttachmentResponse {
    match load_and_verify_view(path) {
        Ok(view) => {
            if let Some(seat) = expected_seat
                && view.caller.seat != seat
            {
                return unavailable_response(
                    "principal_mismatch",
                    "directory projection seat does not match requested seat",
                    None,
                );
            }
            ok_response()
        }
        Err(AppError::Revoked) => unavailable_response(
            "view_revoked",
            "directory projection has been revoked",
            None,
        ),
        Err(
            AppError::InputCustody
            | AppError::InputTooLarge
            | AppError::ViewInvalid
            | AppError::LabelInvalid
            | AppError::LandlordInvalid
            | AppError::LandlordMissing
            | AppError::LandlordUnknown,
        ) => unavailable_response(
            "custody_failed",
            "directory view failed custody or integrity verification",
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
        from_json_slice_strict(stdin_bytes).map_err(|_| AppError::AttachInvalid)?;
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

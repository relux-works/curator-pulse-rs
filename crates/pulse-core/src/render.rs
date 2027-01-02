//! Strict safe identifier/contact validation and fixed-template bounded guide
//! rendering (`FSPEC-003`: `CP-RTE-004`, `CP-RTE-005`, `CP-RTE-007`, `CP-RTE-008`).

use crate::types::{
    ContactBuf, CoreError, LabelBuf, MAX_CONTACT_BYTES, MAX_GUIDE_BYTES, MAX_GUIDE_PEERS_U8,
    MAX_LABEL_BYTES, NO_SEAT, ProjectedView, RenderedGuide,
};

const HEADER_BYTES: [u8; 22] = *b"## Fleet Surroundings\n";

const PREFIX_ME: [u8; 12] = *b"Me          ";

const PREFIX_LANDLORD: [u8; 12] = *b"Landlord    ";

const PREFIX_SUPERVISOR: [u8; 12] = *b"Supervisor  ";

const PREFIX_GATEWAY: [u8; 12] = *b"Gateway     ";

const PREFIX_PEERS: [u8; 12] = *b"Peers       ";

const SUFFIX_MORE: [u8; 7] = *b", +more";

#[allow(clippy::manual_is_ascii_check, clippy::manual_range_contains)]
pub(crate) fn is_label_first_byte(b: u8) -> bool {
    (b >= b'a' && b <= b'z') || (b >= b'0' && b <= b'9')
}

#[allow(clippy::manual_is_ascii_check, clippy::manual_range_contains)]
pub(crate) fn is_label_byte(b: u8) -> bool {
    (b >= b'a' && b <= b'z')
        || (b >= b'0' && b <= b'9')
        || b == b'.'
        || b == b'_'
        || b == b'-'
}

/// Validates a label against `[a-z0-9][a-z0-9._-]{0,63}` with no `..` sequence.
pub fn validate_label(label: &LabelBuf) -> Result<(), CoreError> {
    let len = label.len as usize;
    if len == 0 || len > MAX_LABEL_BYTES {
        return Err(CoreError::LabelInvalid);
    }
    if !is_label_first_byte(label.bytes[0]) {
        return Err(CoreError::LabelInvalid);
    }
    let mut ok = true;
    let mut prev_dot = false;
    let mut i: usize = 0;
    while i < len {
        let b = label.bytes[i];
        if !is_label_byte(b) {
            ok = false;
        }
        if prev_dot && b == b'.' {
            ok = false;
        }
        prev_dot = b == b'.';
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(CoreError::LabelInvalid)
    }
}

#[allow(clippy::redundant_pattern_matching)]
pub(crate) fn validate_peer_labels(
    peer_labels: &[LabelBuf; 6],
    count: u8,
) -> Result<(), CoreError> {
    if count > MAX_GUIDE_PEERS_U8 {
        return Err(CoreError::RenderBudgetExceeded);
    }
    let limit = count as usize;
    let mut ok = true;
    let mut i: usize = 0;
    while i < limit {
        if let Err(_) = validate_label(&peer_labels[i]) {
            ok = false;
        }
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(CoreError::LabelInvalid)
    }
}

pub(crate) fn push_byte(dst: &mut RenderedGuide, b: u8) {
    let idx = dst.len as usize;
    if idx < MAX_GUIDE_BYTES {
        dst.buf[idx] = b;
        dst.len += 1;
    }
}

pub(crate) fn push_header(dst: &mut RenderedGuide) {
    let start = dst.len as usize;
    if start <= MAX_GUIDE_BYTES && MAX_GUIDE_BYTES - start >= 22 {
        let mut i: usize = 0;
        while i < 22 {
            dst.buf[start + i] = HEADER_BYTES[i];
            i += 1;
        }
        dst.len = (start + 22) as u16;
    }
}

pub(crate) fn push_prefix12(dst: &mut RenderedGuide, src: &[u8; 12]) {
    let start = dst.len as usize;
    if start <= MAX_GUIDE_BYTES && MAX_GUIDE_BYTES - start >= 12 {
        let mut i: usize = 0;
        while i < 12 {
            dst.buf[start + i] = src[i];
            i += 1;
        }
        dst.len = (start + 12) as u16;
    }
}

pub(crate) fn push_more_suffix(dst: &mut RenderedGuide) {
    let start = dst.len as usize;
    if start <= MAX_GUIDE_BYTES && MAX_GUIDE_BYTES - start >= 7 {
        let mut i: usize = 0;
        while i < 7 {
            dst.buf[start + i] = SUFFIX_MORE[i];
            i += 1;
        }
        dst.len = (start + 7) as u16;
    }
}

pub(crate) fn push_label(dst: &mut RenderedGuide, label: &LabelBuf) {
    let len = label.len as usize;
    let start = dst.len as usize;
    if len <= MAX_LABEL_BYTES && start <= MAX_GUIDE_BYTES && MAX_GUIDE_BYTES - start >= len {
        let mut i: usize = 0;
        while i < len {
            dst.buf[start + i] = label.bytes[i];
            i += 1;
        }
        dst.len = (start + len) as u16;
    }
}

pub(crate) fn push_peer_list(dst: &mut RenderedGuide, peer_labels: &[LabelBuf; 6], count: u8) {
    let limit = if count > MAX_GUIDE_PEERS_U8 {
        MAX_GUIDE_PEERS_U8 as usize
    } else {
        count as usize
    };
    let mut i: usize = 0;
    while i < limit {
        if i > 0 {
            push_byte(dst, b',');
            push_byte(dst, b' ');
        }
        push_label(dst, &peer_labels[i]);
        i += 1;
    }
}

pub(crate) fn validate_render_inputs(
    view: &ProjectedView,
    caller_label: &LabelBuf,
    escalation_label: &LabelBuf,
    peer_labels: &[LabelBuf; 6],
) -> Result<bool, CoreError> {
    if view.guide_peer_count > MAX_GUIDE_PEERS_U8 {
        return Err(CoreError::RenderBudgetExceeded);
    }
    if view.caller_is_guest && (view.guide_peer_count != 0 || view.peers_truncated) {
        return Err(CoreError::RenderBudgetExceeded);
    }
    validate_label(caller_label)?;
    let has_escalation = if view.caller_is_guest {
        view.gateway != NO_SEAT
    } else {
        view.supervisor != NO_SEAT
    };
    if has_escalation {
        validate_label(escalation_label)?;
    }
    if !view.caller_is_guest {
        validate_peer_labels(peer_labels, view.guide_peer_count)?;
    }
    Ok(has_escalation)
}

/// Renders the fixed canonical bounded guide block (`<= 1024` bytes, `<= 6` peers).
pub fn render_guide_block(
    view: &ProjectedView,
    caller_label: &LabelBuf,
    escalation_label: &LabelBuf,
    peer_labels: &[LabelBuf; 6],
) -> Result<RenderedGuide, CoreError> {
    let has_escalation =
        validate_render_inputs(view, caller_label, escalation_label, peer_labels)?;

    let mut out = RenderedGuide {
        buf: [0u8; MAX_GUIDE_BYTES],
        len: 0,
        peer_count: view.guide_peer_count,
    };

    push_header(&mut out);
    push_prefix12(&mut out, &PREFIX_ME);
    push_label(&mut out, caller_label);
    push_byte(&mut out, b'\n');

    if has_escalation {
        if view.caller_is_guest {
            push_prefix12(&mut out, &PREFIX_GATEWAY);
        } else {
            push_prefix12(&mut out, &PREFIX_SUPERVISOR);
        }
        push_label(&mut out, escalation_label);
        push_byte(&mut out, b'\n');
    }

    if !view.caller_is_guest && view.guide_peer_count > 0 {
        push_prefix12(&mut out, &PREFIX_PEERS);
        push_peer_list(&mut out, peer_labels, view.guide_peer_count);
        if view.peers_truncated {
            push_more_suffix(&mut out);
        }
        push_byte(&mut out, b'\n');
    }

    Ok(out)
}

#[allow(clippy::manual_is_ascii_check, clippy::manual_range_contains)]
pub(crate) fn is_safe_contact_byte(b: u8) -> bool {
    b >= 0x20
        && b <= 0x7E
        && b != b'('
        && b != b')'
        && b != b'\''
        && b != b'"'
        && b != b'`'
        && b != b','
        && b != b'\\'
}

/// Validates a bounded trimmed printable-ASCII contact string (`1..=128` bytes,
/// rejecting all control, ANSI/ESC, CR/LF, TAB, NUL, DEL, non-ASCII, and
/// delimiter bytes).
pub fn validate_contact_ascii(contact: &ContactBuf) -> Result<(), CoreError> {
    let len = contact.len as usize;
    if len == 0 || len > MAX_CONTACT_BYTES {
        return Err(CoreError::ContactInvalid);
    }
    if contact.bytes[0] == b' ' || contact.bytes[len - 1] == b' ' {
        return Err(CoreError::ContactInvalid);
    }
    let mut ok = true;
    let mut i: usize = 0;
    while i < len {
        if !is_safe_contact_byte(contact.bytes[i]) {
            ok = false;
        }
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(CoreError::ContactInvalid)
    }
}

pub(crate) fn push_contact(dst: &mut RenderedGuide, contact: &ContactBuf) {
    let len = contact.len as usize;
    let start = dst.len as usize;
    if len <= MAX_CONTACT_BYTES && start <= MAX_GUIDE_BYTES && MAX_GUIDE_BYTES - start >= len {
        let mut i: usize = 0;
        while i < len {
            dst.buf[start + i] = contact.bytes[i];
            i += 1;
        }
        dst.len = (start + len) as u16;
    }
}

/// Renders the fixed canonical bounded guide block including the accountable
/// human `Landlord` line (`<= 798 <= 1024` bytes, guest `<= 384` bytes, `<= 6` peers).
pub fn render_guide_block_with_landlord(
    view: &ProjectedView,
    caller_label: &LabelBuf,
    escalation_label: &LabelBuf,
    peer_labels: &[LabelBuf; 6],
    landlord_id: &LabelBuf,
    primary_contact: &ContactBuf,
) -> Result<RenderedGuide, CoreError> {
    let has_escalation =
        validate_render_inputs(view, caller_label, escalation_label, peer_labels)?;
    validate_label(landlord_id)?;
    validate_contact_ascii(primary_contact)?;

    let mut out = RenderedGuide {
        buf: [0u8; MAX_GUIDE_BYTES],
        len: 0,
        peer_count: view.guide_peer_count,
    };

    push_header(&mut out);
    push_prefix12(&mut out, &PREFIX_ME);
    push_label(&mut out, caller_label);
    push_byte(&mut out, b'\n');

    push_prefix12(&mut out, &PREFIX_LANDLORD);
    push_label(&mut out, landlord_id);
    push_byte(&mut out, b' ');
    push_byte(&mut out, b'(');
    push_contact(&mut out, primary_contact);
    push_byte(&mut out, b')');
    push_byte(&mut out, b'\n');

    if has_escalation {
        if view.caller_is_guest {
            push_prefix12(&mut out, &PREFIX_GATEWAY);
        } else {
            push_prefix12(&mut out, &PREFIX_SUPERVISOR);
        }
        push_label(&mut out, escalation_label);
        push_byte(&mut out, b'\n');
    }

    if !view.caller_is_guest && view.guide_peer_count > 0 {
        push_prefix12(&mut out, &PREFIX_PEERS);
        push_peer_list(&mut out, peer_labels, view.guide_peer_count);
        if view.peers_truncated {
            push_more_suffix(&mut out);
        }
        push_byte(&mut out, b'\n');
    }

    Ok(out)
}

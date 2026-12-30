use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::net::UnixStream;

use crate::error::AppError;

/// Sealed kernel-authenticated peer UID.
/// Constructible ONLY via kernel `LOCAL_PEERCRED`/`SO_PEERCRED` on a local Unix
/// domain socket or verified current-process credentials (`getuid() == geteuid()`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct VerifiedPeerUid(u32);

impl VerifiedPeerUid {
    pub const fn as_raw(self) -> u32 {
        self.0
    }

    #[allow(unsafe_code)]
    pub fn from_current_process() -> Result<Self, AppError> {
        let uid = unsafe { libc::getuid() };
        let euid = unsafe { libc::geteuid() };
        if uid != euid {
            return Err(AppError::OsPrincipal);
        }
        Ok(Self(uid))
    }

    pub fn from_unix_stream(stream: &UnixStream) -> Result<Self, AppError> {
        peer_uid_from_fd(stream.as_raw_fd()).map(Self)
    }

    #[cfg(test)]
    pub const fn from_test_uid(uid: u32) -> Self {
        Self(uid)
    }
}

#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
fn peer_uid_from_fd(fd: RawFd) -> Result<u32, AppError> {
    let mut cred: libc::xucred = unsafe { std::mem::zeroed() };
    let expected_len = libc::socklen_t::try_from(std::mem::size_of::<libc::xucred>())
        .map_err(|_| AppError::OsPrincipal)?;
    let mut len = expected_len;
    let rc = unsafe {
        libc::getsockopt(
            fd,
            libc::SOL_LOCAL,
            libc::LOCAL_PEERCRED,
            (&raw mut cred).cast::<libc::c_void>(),
            &raw mut len,
        )
    };
    if rc != 0 || len != expected_len || cred.cr_version != libc::XUCRED_VERSION {
        return Err(AppError::OsPrincipal);
    }
    Ok(cred.cr_uid)
}

#[cfg(target_os = "linux")]
#[allow(unsafe_code)]
fn peer_uid_from_fd(fd: RawFd) -> Result<u32, AppError> {
    let mut cred: libc::ucred = unsafe { std::mem::zeroed() };
    let expected_len = libc::socklen_t::try_from(std::mem::size_of::<libc::ucred>())
        .map_err(|_| AppError::OsPrincipal)?;
    let mut len = expected_len;
    let rc = unsafe {
        libc::getsockopt(
            fd,
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            (&raw mut cred).cast::<libc::c_void>(),
            &raw mut len,
        )
    };
    if rc != 0 || len != expected_len {
        return Err(AppError::OsPrincipal);
    }
    Ok(cred.uid)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn peer_uid_from_fd(_fd: RawFd) -> Result<u32, AppError> {
    Err(AppError::OsPrincipal)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unix_stream_pair_matches_current_euid() -> Result<(), Box<dyn std::error::Error>> {
        let cur = VerifiedPeerUid::from_current_process()?;
        let (a, b) = UnixStream::pair()?;
        let peer_a = VerifiedPeerUid::from_unix_stream(&a)?;
        let peer_b = VerifiedPeerUid::from_unix_stream(&b)?;
        assert_eq!(peer_a, cur);
        assert_eq!(peer_b, cur);
        let synthetic = VerifiedPeerUid::from_test_uid(9999);
        assert_eq!(synthetic.as_raw(), 9999);
        Ok(())
    }
}

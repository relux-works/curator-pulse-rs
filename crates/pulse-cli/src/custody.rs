use std::ffi::{CStr, CString};
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::net::UnixStream;
use std::path::{Component, Path};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use crate::error::AppError;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[doc(hidden)]
pub fn next_tmp_seq_for_test() -> u64 {
    TMP_SEQ.load(Ordering::Relaxed)
}

#[cfg(target_os = "macos")]
#[inline]
fn mode_to_openat_arg(mode: libc::mode_t) -> libc::c_uint {
    libc::c_uint::from(mode)
}

#[cfg(not(target_os = "macos"))]
#[inline]
fn mode_to_openat_arg(mode: libc::mode_t) -> libc::c_uint {
    mode
}

#[allow(unsafe_code)]
fn current_euid() -> u32 {
    unsafe { libc::geteuid() }
}

#[allow(unsafe_code)]
fn clear_errno() {
    #[cfg(target_os = "macos")]
    unsafe {
        *libc::__error() = 0;
    }
    #[cfg(target_os = "linux")]
    unsafe {
        *libc::__errno_location() = 0;
    }
}

#[allow(unsafe_code)]
fn fstat_fd(fd: RawFd) -> Result<libc::stat, AppError> {
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::fstat(fd, &raw mut st) };
    if rc != 0 {
        return Err(AppError::InputCustody);
    }
    Ok(st)
}

#[allow(unsafe_code)]
fn fstatat_nofollow_opt(dirfd: RawFd, name: &CStr) -> Result<Option<libc::stat>, AppError> {
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let rc = unsafe {
        libc::fstatat(
            dirfd,
            name.as_ptr(),
            &raw mut st,
            libc::AT_SYMLINK_NOFOLLOW,
        )
    };
    if rc == 0 {
        return Ok(Some(st));
    }
    if std::io::Error::last_os_error().raw_os_error() == Some(libc::ENOENT) {
        return Ok(None);
    }
    Err(AppError::InputCustody)
}

fn fstatat_nofollow(dirfd: RawFd, name: &CStr) -> Result<libc::stat, AppError> {
    fstatat_nofollow_opt(dirfd, name)?.ok_or(AppError::InputCustody)
}

#[allow(unsafe_code)]
fn verify_ancestors_to_root(start_fd: RawFd) -> Result<(), AppError> {
    let mut cur_st = fstat_fd(start_fd)?;
    let mut owned_cur: Option<OwnedFd> = None;
    for _ in 0..256 {
        let fd = owned_cur.as_ref().map_or(start_fd, AsRawFd::as_raw_fd);
        let parent = openat_dir_nofollow(fd, c"..")?;
        let parent_st = fstat_fd(parent.as_raw_fd())?;
        check_dir_stat(&parent_st, true, false, false)?;
        if parent_st.st_dev == cur_st.st_dev && parent_st.st_ino == cur_st.st_ino {
            return Ok(());
        }
        cur_st = parent_st;
        owned_cur = Some(parent);
    }
    Err(AppError::InputCustody)
}

#[allow(unsafe_code)]
fn open_root_anchor(is_absolute: bool, is_strict_ancestor: bool) -> Result<OwnedFd, AppError> {
    let anchor = if is_absolute { c"/" } else { c"." };
    let fd = unsafe {
        libc::open(
            anchor.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if fd < 0 {
        return Err(AppError::InputCustody);
    }
    let owned = unsafe { OwnedFd::from_raw_fd(fd) };
    let st = fstat_fd(owned.as_raw_fd())?;
    check_dir_stat(&st, is_strict_ancestor, false, false)?;
    if !is_absolute {
        verify_ancestors_to_root(owned.as_raw_fd())?;
    }
    Ok(owned)
}

#[allow(unsafe_code)]
fn openat_dir_nofollow(parent_fd: RawFd, comp: &CStr) -> Result<OwnedFd, AppError> {
    let fd = unsafe {
        libc::openat(
            parent_fd,
            comp.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if fd < 0 {
        return Err(AppError::InputCustody);
    }
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

#[allow(unsafe_code)]
fn openat_reg_nofollow(parent_fd: RawFd, name: &CStr) -> Result<OwnedFd, AppError> {
    let fd = unsafe {
        libc::openat(
            parent_fd,
            name.as_ptr(),
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK,
        )
    };
    if fd < 0 {
        return Err(AppError::InputCustody);
    }
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

#[allow(unsafe_code)]
fn openat_create_exclusive(
    parent_fd: RawFd,
    name: &CStr,
    mode: libc::mode_t,
) -> Result<OwnedFd, AppError> {
    let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC;
    let fd = unsafe {
        libc::openat(
            parent_fd,
            name.as_ptr(),
            flags,
            mode_to_openat_arg(mode),
        )
    };
    if fd < 0 {
        return Err(AppError::AtomicPublishFailed);
    }
    let owned = unsafe { OwnedFd::from_raw_fd(fd) };
    if unsafe { libc::fchmod(owned.as_raw_fd(), mode) } != 0 {
        return Err(AppError::AtomicPublishFailed);
    }
    Ok(owned)
}

#[allow(unsafe_code)]
fn mkdirat_checked(parent_fd: RawFd, name: &CStr, mode: libc::mode_t, allow_exist: bool) -> Result<(), AppError> {
    let rc = unsafe { libc::mkdirat(parent_fd, name.as_ptr(), mode) };
    if rc == 0 {
        return Ok(());
    }
    let err = std::io::Error::last_os_error();
    if allow_exist && err.raw_os_error() == Some(libc::EEXIST) {
        return Ok(());
    }
    Err(AppError::AtomicPublishFailed)
}

#[allow(unsafe_code)]
fn renameat_checked(parent_fd: RawFd, from: &CStr, to: &CStr) -> Result<(), AppError> {
    let rc = unsafe { libc::renameat(parent_fd, from.as_ptr(), parent_fd, to.as_ptr()) };
    if rc != 0 {
        return Err(AppError::AtomicPublishFailed);
    }
    Ok(())
}

#[allow(unsafe_code)]
fn unlinkat_raw(
    parent_fd: RawFd,
    name: &CStr,
    flags: libc::c_int,
    ignore_enoent: bool,
) -> Result<(), AppError> {
    let rc = unsafe { libc::unlinkat(parent_fd, name.as_ptr(), flags) };
    if rc == 0 {
        return Ok(());
    }
    if ignore_enoent && std::io::Error::last_os_error().raw_os_error() == Some(libc::ENOENT) {
        return Ok(());
    }
    Err(AppError::AtomicPublishFailed)
}

#[allow(unsafe_code)]
fn fsync_fd(fd: RawFd) -> Result<(), AppError> {
    let rc = unsafe { libc::fsync(fd) };
    if rc != 0 {
        return Err(AppError::AtomicPublishFailed);
    }
    Ok(())
}

#[allow(unsafe_code)]
fn flock_retry(fd: RawFd, op: libc::c_int, fail_err: AppError) -> Result<(), AppError> {
    loop {
        if unsafe { libc::flock(fd, op) } == 0 {
            return Ok(());
        }
        if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        return Err(fail_err);
    }
}

struct DirFlockGuard(OwnedFd);

impl Drop for DirFlockGuard {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        let _ = unsafe { libc::flock(self.0.as_raw_fd(), libc::LOCK_UN) };
    }
}

/// Dual-layer store lock retaining BOTH the anchored directory flock (`LOCK_SH`
/// for managed readers/writers requiring lock-path stability, or `LOCK_EX` for
/// lock-file installation/recovery/bootstrap) AND the `.store.lock` file flock
/// for the ENTIRE lifetime of a managed transaction.
///
/// Field declaration order guarantees `_file_lock` drops before `_dir_lock`
/// (exact reverse of acquisition order `dir_fd -> .store.lock`).
pub struct StoreLockGuard {
    _file_lock: OwnedFd,
    _dir_lock: DirFlockGuard,
}

fn check_dir_stat(
    st: &libc::stat,
    is_strict_ancestor: bool,
    require_owner_only: bool,
    forbid_world_access: bool,
) -> Result<(), AppError> {
    let mode = st.st_mode;
    if (mode & libc::S_IFMT) != libc::S_IFDIR {
        return Err(AppError::InputCustody);
    }
    let group_or_world_writable = (mode & 0o022) != 0;
    let root_sticky = st.st_uid == 0 && (mode & 0o1000) != 0;
    if group_or_world_writable && !(is_strict_ancestor && root_sticky) {
        return Err(AppError::InputCustody);
    }
    if forbid_world_access && (mode & 0o007) != 0 {
        return Err(AppError::InputCustody);
    }
    if require_owner_only && (st.st_uid != current_euid() || (mode & 0o077) != 0) {
        return Err(AppError::InputCustody);
    }
    Ok(())
}

fn check_reg_stat(
    st: &libc::stat,
    require_owner_only: bool,
    forbid_world_access: bool,
) -> Result<(), AppError> {
    let mode = st.st_mode;
    if (mode & libc::S_IFMT) != libc::S_IFREG {
        return Err(AppError::InputCustody);
    }
    if st.st_nlink != 1 {
        return Err(AppError::InputCustody);
    }
    if (mode & 0o022) != 0 {
        return Err(AppError::InputCustody);
    }
    if forbid_world_access && (mode & 0o007) != 0 {
        return Err(AppError::InputCustody);
    }
    if require_owner_only && (st.st_uid != current_euid() || (mode & 0o077) != 0) {
        return Err(AppError::InputCustody);
    }
    Ok(())
}

pub fn validate_single_component(name: &str) -> Result<CString, AppError> {
    if name.is_empty() || name == "." || name == ".." {
        return Err(AppError::InputCustody);
    }
    if name
        .as_bytes()
        .iter()
        .any(|&b| b == 0 || b == b'/' || b == b'\\')
    {
        return Err(AppError::InputCustody);
    }
    CString::new(name).map_err(|_| AppError::InputCustody)
}

fn parse_path_components(path: &Path) -> Result<(bool, Vec<CString>), AppError> {
    let raw = path.as_os_str().as_bytes();
    if raw.is_empty() || raw.contains(&0) {
        return Err(AppError::InputCustody);
    }
    let mut is_absolute = false;
    let mut parts = Vec::new();
    for comp in path.components() {
        match comp {
            Component::RootDir => {
                is_absolute = true;
            }
            Component::CurDir => {}
            Component::Normal(seg) => {
                let bytes = seg.as_bytes();
                if bytes.is_empty() || bytes.contains(&0) || bytes.contains(&b'\\') {
                    return Err(AppError::InputCustody);
                }
                let cstr = CString::new(bytes).map_err(|_| AppError::InputCustody)?;
                parts.push(cstr);
            }
            Component::ParentDir | Component::Prefix(_) => {
                return Err(AppError::InputCustody);
            }
        }
    }
    Ok((is_absolute, parts))
}

/// Descriptor-anchored directory handle enforcing `O_NOFOLLOW`, `fstat`
/// ownership/mode hygiene, and atomic `*at` filesystem mutations.
pub struct DirHandle {
    fd: OwnedFd,
}

impl DirHandle {
    pub fn open_existing(path: &Path, require_owner_only: bool) -> Result<Self, AppError> {
        let (is_absolute, parts) = parse_path_components(path)?;
        let mut cur = open_root_anchor(is_absolute, !parts.is_empty())?;
        if parts.is_empty() {
            let st = fstat_fd(cur.as_raw_fd())?;
            check_dir_stat(&st, false, require_owner_only, false)?;
            return Ok(Self { fd: cur });
        }
        let last_idx = parts.len() - 1;
        for (idx, comp) in parts.iter().enumerate() {
            let next = openat_dir_nofollow(cur.as_raw_fd(), comp)?;
            let st = fstat_fd(next.as_raw_fd())?;
            let is_strict_ancestor = idx < last_idx;
            let owner_only = !is_strict_ancestor && require_owner_only;
            check_dir_stat(&st, is_strict_ancestor, owner_only, false)?;
            cur = next;
        }
        Ok(Self { fd: cur })
    }

    pub fn open_or_create_owner_dir(path: &Path) -> Result<Self, AppError> {
        let (is_absolute, parts) = parse_path_components(path)?;
        if parts.is_empty() {
            return Err(AppError::InputCustody);
        }
        let mut cur = open_root_anchor(is_absolute, true)?;
        let last_idx = parts.len() - 1;
        for (idx, comp) in parts.iter().enumerate() {
            if idx == last_idx {
                mkdirat_checked(cur.as_raw_fd(), comp, 0o700, true)
                    .map_err(|_| AppError::InputCustody)?;
                let next = openat_dir_nofollow(cur.as_raw_fd(), comp)?;
                let st = fstat_fd(next.as_raw_fd())?;
                check_dir_stat(&st, false, true, true)?;
                return Ok(Self { fd: next });
            }
            let next = openat_dir_nofollow(cur.as_raw_fd(), comp)?;
            let st = fstat_fd(next.as_raw_fd())?;
            check_dir_stat(&st, true, false, false)?;
            cur = next;
        }
        Err(AppError::InputCustody)
    }

    pub fn open_subdir(&self, name: &str, require_owner_only: bool) -> Result<Self, AppError> {
        let comp = validate_single_component(name)?;
        let next = openat_dir_nofollow(self.fd.as_raw_fd(), &comp)?;
        let st = fstat_fd(next.as_raw_fd())?;
        check_dir_stat(&st, false, require_owner_only, !require_owner_only)?;
        Ok(Self { fd: next })
    }

    pub fn ensure_subdir(
        &self,
        name: &str,
        mode: libc::mode_t,
        require_owner_only: bool,
    ) -> Result<Self, AppError> {
        let comp = validate_single_component(name)?;
        mkdirat_checked(self.fd.as_raw_fd(), &comp, mode, true)?;
        let next = openat_dir_nofollow(self.fd.as_raw_fd(), &comp)?;
        let st = fstat_fd(next.as_raw_fd())?;
        check_dir_stat(&st, false, require_owner_only, true)?;
        Ok(Self { fd: next })
    }

    pub fn create_exclusive_subdir(&self, name: &str, mode: libc::mode_t) -> Result<Self, AppError> {
        let comp = validate_single_component(name)?;
        mkdirat_checked(self.fd.as_raw_fd(), &comp, mode, false)?;
        let next = openat_dir_nofollow(self.fd.as_raw_fd(), &comp)?;
        let st = fstat_fd(next.as_raw_fd())?;
        check_dir_stat(&st, false, true, true)?;
        Ok(Self { fd: next })
    }

    fn verify_locked_inode(&self, comp: &CStr, fd: RawFd) -> Result<bool, AppError> {
        let fd_st = fstat_fd(fd)?;
        check_reg_stat(&fd_st, true, true)?;
        if fd_st.st_nlink != 1 {
            return Ok(false);
        }
        let Some(path_st) = fstatat_nofollow_opt(self.fd.as_raw_fd(), comp)? else {
            return Ok(false);
        };
        check_reg_stat(&path_st, true, true)?;
        Ok(fd_st.st_dev == path_st.st_dev
            && fd_st.st_ino == path_st.st_ino
            && path_st.st_nlink == 1)
    }

    #[allow(unsafe_code)]
    fn open_and_lock_dir(
        &self,
        op: libc::c_int,
        fail_err: AppError,
    ) -> Result<DirFlockGuard, AppError> {
        let fd = unsafe {
            libc::openat(
                self.fd.as_raw_fd(),
                c".".as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(AppError::InputCustody);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        let self_st = fstat_fd(self.fd.as_raw_fd())?;
        let dir_st = fstat_fd(owned.as_raw_fd())?;
        check_dir_stat(&dir_st, false, true, true)?;
        if dir_st.st_dev != self_st.st_dev || dir_st.st_ino != self_st.st_ino {
            return Err(AppError::InputCustody);
        }
        flock_retry(owned.as_raw_fd(), op, fail_err)?;
        let guard = DirFlockGuard(owned);
        let post_st = fstat_fd(guard.0.as_raw_fd())?;
        check_dir_stat(&post_st, false, true, true)?;
        if post_st.st_nlink == 0
            || post_st.st_dev != self_st.st_dev
            || post_st.st_ino != self_st.st_ino
        {
            return Err(AppError::InputCustody);
        }
        Ok(guard)
    }

    #[allow(unsafe_code)]
    fn create_lock_file_exclusive_locked(&self, comp: &CStr) -> Result<OwnedFd, AppError> {
        let pid = std::process::id();
        let mut owned_tmp: Option<(OwnedFd, CString)> = None;
        for _ in 0..64 {
            let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let tmp_name = format!(".store.lock.init.{pid}.{seq}");
            let tmp_comp = validate_single_component(&tmp_name)?;
            let flags =
                libc::O_RDWR | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC;
            let fd = unsafe {
                libc::openat(
                    self.fd.as_raw_fd(),
                    tmp_comp.as_ptr(),
                    flags,
                    mode_to_openat_arg(0o600),
                )
            };
            if fd >= 0 {
                owned_tmp = Some((unsafe { OwnedFd::from_raw_fd(fd) }, tmp_comp));
                break;
            }
            if std::io::Error::last_os_error().raw_os_error() == Some(libc::EEXIST) {
                continue;
            }
            return Err(AppError::InputCustody);
        }
        let Some((owned, tmp_comp)) = owned_tmp else {
            return Err(AppError::InputCustody);
        };
        let publish_res = (|| -> Result<(), AppError> {
            if unsafe { libc::fchmod(owned.as_raw_fd(), 0o600) } != 0 {
                return Err(AppError::AtomicPublishFailed);
            }
            let st = fstat_fd(owned.as_raw_fd())?;
            check_reg_stat(&st, true, true)?;
            // Acquire LOCK_EX BEFORE exposing the lockfile at `comp` so no concurrent
            // caller can ever observe or race to lock an unlocked bootstrap/recovery lockfile.
            flock_retry(
                owned.as_raw_fd(),
                libc::LOCK_EX,
                AppError::AtomicPublishFailed,
            )?;
            if fstatat_nofollow_opt(self.fd.as_raw_fd(), comp)?.is_some() {
                return Err(AppError::InputCustody);
            }
            renameat_checked(self.fd.as_raw_fd(), &tmp_comp, comp)?;
            self.sync_dir()
        })();
        if let Err(err) = publish_res {
            let _ = unlinkat_raw(self.fd.as_raw_fd(), &tmp_comp, 0, true);
            return Err(err);
        }
        Ok(owned)
    }

    /// Acquire an exclusive store lock on `lock_name` for explicit owner recovery
    /// (`reconcile_store`), holding BOTH `LOCK_EX` on the store directory fd and
    /// `LOCK_EX` on `lock_name` in strict `dir_fd -> lock_name` order for the
    /// entire transaction lifetime.
    #[allow(unsafe_code)]
    pub fn lock_exclusive(&self, lock_name: &str) -> Result<StoreLockGuard, AppError> {
        let comp = validate_single_component(lock_name)?;
        let dir_lock = self.open_and_lock_dir(libc::LOCK_EX, AppError::AtomicPublishFailed)?;
        for _ in 0..16 {
            let open_flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_CLOEXEC;
            let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), open_flags) };
            let owned = if fd >= 0 {
                let owned = unsafe { OwnedFd::from_raw_fd(fd) };
                let st = fstat_fd(owned.as_raw_fd())?;
                check_reg_stat(&st, true, true)?;
                flock_retry(
                    owned.as_raw_fd(),
                    libc::LOCK_EX,
                    AppError::AtomicPublishFailed,
                )?;
                owned
            } else if std::io::Error::last_os_error().raw_os_error() == Some(libc::ENOENT) {
                self.create_lock_file_exclusive_locked(&comp)?
            } else {
                return Err(AppError::InputCustody);
            };
            if self.verify_locked_inode(&comp, owned.as_raw_fd())? {
                return Ok(StoreLockGuard {
                    _file_lock: owned,
                    _dir_lock: dir_lock,
                });
            }
        }
        Err(AppError::InputCustody)
    }

    /// Acquire an exclusive lock on an existing `lock_name` without creating it,
    /// retaining `LOCK_SH` on the store directory fd (blocking concurrent recovery
    /// and bootstrap for the entire transaction lifetime) and `LOCK_EX` on
    /// `lock_name`, revalidating device/inode/nlink identity AFTER blocking on `flock`.
    pub fn lock_exclusive_required(&self, lock_name: &str) -> Result<StoreLockGuard, AppError> {
        self.lock_exclusive_required_with_hook(lock_name, || {})
    }

    #[doc(hidden)]
    #[allow(unsafe_code)]
    pub fn lock_exclusive_required_with_hook<H>(
        &self,
        lock_name: &str,
        before_file_flock: H,
    ) -> Result<StoreLockGuard, AppError>
    where
        H: FnOnce(),
    {
        let comp = validate_single_component(lock_name)?;
        let dir_lock = self.open_and_lock_dir(libc::LOCK_SH, AppError::AtomicPublishFailed)?;
        let flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_CLOEXEC;
        let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), flags) };
        if fd < 0 {
            return Err(AppError::InputCustody);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        let st = fstat_fd(owned.as_raw_fd())?;
        check_reg_stat(&st, true, true)?;
        before_file_flock();
        flock_retry(
            owned.as_raw_fd(),
            libc::LOCK_EX,
            AppError::AtomicPublishFailed,
        )?;
        if !self.verify_locked_inode(&comp, owned.as_raw_fd())? {
            return Err(AppError::InputCustody);
        }
        Ok(StoreLockGuard {
            _file_lock: owned,
            _dir_lock: dir_lock,
        })
    }

    /// Acquire a transaction-lifetime lock on `lock_name` for `compile_store`:
    /// fast-path retains `LOCK_SH` on `dir_fd` + `LOCK_EX` on an existing live
    /// lockfile; if absent, releases `LOCK_SH` and acquires `LOCK_EX` on `dir_fd`
    /// (retained for the entire bootstrap transaction) to serialize bootstrap
    /// classification and atomic stage-lock-rename creation against all other
    /// writers, readers, and owner recovery.
    pub fn lock_exclusive_bootstrap_or_existing<F>(
        &self,
        lock_name: &str,
        can_bootstrap: F,
    ) -> Result<StoreLockGuard, AppError>
    where
        F: Fn() -> Result<bool, AppError>,
    {
        self.lock_exclusive_bootstrap_or_existing_with_hook(lock_name, can_bootstrap, || {})
    }

    #[doc(hidden)]
    #[allow(unsafe_code)]
    pub fn lock_exclusive_bootstrap_or_existing_with_hook<F, H>(
        &self,
        lock_name: &str,
        can_bootstrap: F,
        before_file_flock: H,
    ) -> Result<StoreLockGuard, AppError>
    where
        F: Fn() -> Result<bool, AppError>,
        H: FnOnce(),
    {
        let comp = validate_single_component(lock_name)?;
        let mut hook = Some(before_file_flock);

        // Fast path: retain shared directory guard (`LOCK_SH`) while locking existing `.store.lock`.
        {
            let dir_sh = self.open_and_lock_dir(libc::LOCK_SH, AppError::AtomicPublishFailed)?;
            let flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_CLOEXEC;
            let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), flags) };
            if fd >= 0 {
                let owned = unsafe { OwnedFd::from_raw_fd(fd) };
                let st = fstat_fd(owned.as_raw_fd())?;
                check_reg_stat(&st, true, true)?;
                if let Some(cb) = hook.take() {
                    cb();
                }
                flock_retry(
                    owned.as_raw_fd(),
                    libc::LOCK_EX,
                    AppError::AtomicPublishFailed,
                )?;
                if !self.verify_locked_inode(&comp, owned.as_raw_fd())? {
                    return Err(AppError::InputCustody);
                }
                return Ok(StoreLockGuard {
                    _file_lock: owned,
                    _dir_lock: dir_sh,
                });
            }
            if std::io::Error::last_os_error().raw_os_error() != Some(libc::ENOENT) {
                return Err(AppError::InputCustody);
            }
            // Drop `dir_sh` BEFORE acquiring `LOCK_EX` on `dir_fd` (zero in-place upgrade).
        }

        // Slow path: acquire exclusive directory guard (`LOCK_EX`) and retain it for the
        // entire bootstrap/transition transaction.
        let dir_ex = self.open_and_lock_dir(libc::LOCK_EX, AppError::AtomicPublishFailed)?;
        let flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_CLOEXEC;
        let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), flags) };
        if fd >= 0 {
            let owned = unsafe { OwnedFd::from_raw_fd(fd) };
            let st = fstat_fd(owned.as_raw_fd())?;
            check_reg_stat(&st, true, true)?;
            if let Some(cb) = hook.take() {
                cb();
            }
            flock_retry(
                owned.as_raw_fd(),
                libc::LOCK_EX,
                AppError::AtomicPublishFailed,
            )?;
            if !self.verify_locked_inode(&comp, owned.as_raw_fd())? {
                return Err(AppError::InputCustody);
            }
            return Ok(StoreLockGuard {
                _file_lock: owned,
                _dir_lock: dir_ex,
            });
        }
        if std::io::Error::last_os_error().raw_os_error() != Some(libc::ENOENT) {
            return Err(AppError::InputCustody);
        }
        if !can_bootstrap()? {
            return Err(AppError::InputCustody);
        }
        let owned = self.create_lock_file_exclusive_locked(&comp)?;
        if !self.verify_locked_inode(&comp, owned.as_raw_fd())? {
            return Err(AppError::InputCustody);
        }
        Ok(StoreLockGuard {
            _file_lock: owned,
            _dir_lock: dir_ex,
        })
    }

    #[allow(unsafe_code)]
    pub fn lock_shared_required(&self, lock_name: &str) -> Result<StoreLockGuard, AppError> {
        let comp = validate_single_component(lock_name)?;
        let dir_lock = self.open_and_lock_dir(libc::LOCK_SH, AppError::InputCustody)?;
        let flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;
        let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), flags) };
        if fd < 0 {
            return Err(AppError::InputCustody);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        let st = fstat_fd(owned.as_raw_fd())?;
        check_reg_stat(&st, true, true)?;
        flock_retry(owned.as_raw_fd(), libc::LOCK_SH, AppError::InputCustody)?;
        if !self.verify_locked_inode(&comp, owned.as_raw_fd())? {
            return Err(AppError::InputCustody);
        }
        Ok(StoreLockGuard {
            _file_lock: owned,
            _dir_lock: dir_lock,
        })
    }

    #[doc(hidden)]
    #[allow(unsafe_code)]
    pub fn try_lock_dir_exclusive_nb(&self) -> Result<bool, AppError> {
        let fd = unsafe {
            libc::openat(
                self.fd.as_raw_fd(),
                c".".as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(AppError::InputCustody);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        if unsafe { libc::flock(owned.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
            let _ = unsafe { libc::flock(owned.as_raw_fd(), libc::LOCK_UN) };
            return Ok(true);
        }
        if std::io::Error::last_os_error().raw_os_error() == Some(libc::EWOULDBLOCK) {
            return Ok(false);
        }
        Err(AppError::InputCustody)
    }

    #[doc(hidden)]
    #[allow(unsafe_code)]
    pub fn lock_file_only_for_test(&self, lock_name: &str) -> Result<OwnedFd, AppError> {
        let comp = validate_single_component(lock_name)?;
        let flags = libc::O_RDWR | libc::O_NOFOLLOW | libc::O_CLOEXEC;
        let fd = unsafe { libc::openat(self.fd.as_raw_fd(), comp.as_ptr(), flags) };
        if fd < 0 {
            return Err(AppError::InputCustody);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        flock_retry(
            owned.as_raw_fd(),
            libc::LOCK_EX,
            AppError::AtomicPublishFailed,
        )?;
        Ok(owned)
    }

    pub fn exists_entry(&self, name: &str) -> Result<bool, AppError> {
        let comp = validate_single_component(name)?;
        Ok(fstatat_nofollow_opt(self.fd.as_raw_fd(), &comp)?.is_some())
    }

    pub fn read_file_bounded(
        &self,
        name: &str,
        max_bytes: usize,
        require_owner_only: bool,
    ) -> Result<Vec<u8>, AppError> {
        let comp = validate_single_component(name)?;
        let owned = openat_reg_nofollow(self.fd.as_raw_fd(), &comp)?;
        let st = fstat_fd(owned.as_raw_fd())?;
        check_reg_stat(&st, require_owner_only, true)?;
        if let Ok(sz) = usize::try_from(st.st_size)
            && sz > max_bytes
        {
            return Err(AppError::InputTooLarge);
        }
        let file = File::from(owned);
        let limit = u64::try_from(max_bytes)
            .unwrap_or(u64::MAX - 1)
            .saturating_add(1);
        let mut buf = Vec::new();
        file.take(limit)
            .read_to_end(&mut buf)
            .map_err(|_| AppError::InputCustody)?;
        if buf.len() > max_bytes {
            return Err(AppError::InputTooLarge);
        }
        Ok(buf)
    }

    pub fn stage_file_synced(
        &self,
        tmp_name: &str,
        bytes: &[u8],
        mode: libc::mode_t,
    ) -> Result<(), AppError> {
        let tmp = validate_single_component(tmp_name)?;
        let owned = openat_create_exclusive(self.fd.as_raw_fd(), &tmp, mode)?;
        let mut file = File::from(owned);
        if file.write_all(bytes).is_err() || file.sync_all().is_err() {
            drop(file);
            let _ = unlinkat_raw(self.fd.as_raw_fd(), &tmp, 0, true);
            return Err(AppError::AtomicPublishFailed);
        }
        Ok(())
    }

    pub fn write_file_atomic(
        &self,
        name: &str,
        bytes: &[u8],
        mode: libc::mode_t,
    ) -> Result<(), AppError> {
        let dst = validate_single_component(name)?;
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_str = format!(".{name}.tmp.{}.{seq}", std::process::id());
        let tmp = validate_single_component(&tmp_str)?;

        let owned = openat_create_exclusive(self.fd.as_raw_fd(), &tmp, mode)?;
        let mut file = File::from(owned);
        if file.write_all(bytes).is_err() || file.sync_all().is_err() {
            drop(file);
            let _ = unlinkat_raw(self.fd.as_raw_fd(), &tmp, 0, true);
            return Err(AppError::AtomicPublishFailed);
        }
        drop(file);

        if renameat_checked(self.fd.as_raw_fd(), &tmp, &dst).is_err() {
            let _ = unlinkat_raw(self.fd.as_raw_fd(), &tmp, 0, true);
            return Err(AppError::AtomicPublishFailed);
        }
        fsync_fd(self.fd.as_raw_fd())
    }

    #[allow(unsafe_code)]
    pub fn list_entry_names(&self) -> Result<Vec<String>, AppError> {
        let dup_fd = unsafe { libc::fcntl(self.fd.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 0) };
        if dup_fd < 0 {
            return Err(AppError::InputCustody);
        }
        let dirp = unsafe { libc::fdopendir(dup_fd) };
        if dirp.is_null() {
            let _ = unsafe { libc::close(dup_fd) };
            return Err(AppError::InputCustody);
        }
        unsafe { libc::rewinddir(dirp) };

        let mut names = Vec::new();
        let mut read_err = false;
        loop {
            clear_errno();
            let ent = unsafe { libc::readdir(dirp) };
            if ent.is_null() {
                if std::io::Error::last_os_error().raw_os_error().unwrap_or(0) != 0 {
                    read_err = true;
                }
                break;
            }
            let name_cstr = unsafe { CStr::from_ptr((*ent).d_name.as_ptr()) };
            if name_cstr == c"." || name_cstr == c".." {
                continue;
            }
            let Ok(s) = name_cstr.to_str() else {
                read_err = true;
                break;
            };
            names.push(s.to_string());
        }
        let _ = unsafe { libc::closedir(dirp) };
        if read_err {
            return Err(AppError::InputCustody);
        }
        names.sort();
        Ok(names)
    }

    pub fn is_subdir_entry(&self, name: &str) -> Result<bool, AppError> {
        let comp = validate_single_component(name)?;
        let Some(st) = fstatat_nofollow_opt(self.fd.as_raw_fd(), &comp)? else {
            return Ok(false);
        };
        Ok((st.st_mode & libc::S_IFMT) == libc::S_IFDIR)
    }

    pub fn rename_entry_no_sync(&self, from: &str, to: &str) -> Result<(), AppError> {
        let c_from = validate_single_component(from)?;
        let c_to = validate_single_component(to)?;
        renameat_checked(self.fd.as_raw_fd(), &c_from, &c_to)
    }

    pub fn rename_entry(&self, from: &str, to: &str) -> Result<(), AppError> {
        self.rename_entry_no_sync(from, to)?;
        fsync_fd(self.fd.as_raw_fd())
    }

    pub fn unlink_file_if_exists(&self, name: &str) -> Result<(), AppError> {
        let comp = validate_single_component(name)?;
        unlinkat_raw(self.fd.as_raw_fd(), &comp, 0, true)
    }

    pub fn rmdir_if_empty(&self, name: &str) -> Result<(), AppError> {
        let comp = validate_single_component(name)?;
        let _ = unlinkat_raw(self.fd.as_raw_fd(), &comp, libc::AT_REMOVEDIR, true);
        Ok(())
    }

    pub fn rmdir_required(&self, name: &str) -> Result<(), AppError> {
        let comp = validate_single_component(name)?;
        unlinkat_raw(self.fd.as_raw_fd(), &comp, libc::AT_REMOVEDIR, true)
    }

    pub fn sync_dir(&self) -> Result<(), AppError> {
        fsync_fd(self.fd.as_raw_fd())
    }

    #[allow(unsafe_code)]
    pub fn remove_dir_recursive(&self, name: &str) -> Result<(), AppError> {
        let comp = validate_single_component(name)?;
        let child = openat_dir_nofollow(self.fd.as_raw_fd(), &comp)?;
        clear_dir_contents(child.as_raw_fd())?;
        drop(child);
        unlinkat_raw(self.fd.as_raw_fd(), &comp, libc::AT_REMOVEDIR, true)
    }
}

#[allow(unsafe_code)]
fn clear_dir_contents(dirfd: RawFd) -> Result<(), AppError> {
    let dup_fd = unsafe { libc::fcntl(dirfd, libc::F_DUPFD_CLOEXEC, 0) };
    if dup_fd < 0 {
        return Err(AppError::AtomicPublishFailed);
    }
    let dirp = unsafe { libc::fdopendir(dup_fd) };
    if dirp.is_null() {
        let _ = unsafe { libc::close(dup_fd) };
        return Err(AppError::AtomicPublishFailed);
    }
    unsafe { libc::rewinddir(dirp) };

    let mut entries = Vec::new();
    let mut read_err = false;
    loop {
        clear_errno();
        let ent = unsafe { libc::readdir(dirp) };
        if ent.is_null() {
            if std::io::Error::last_os_error().raw_os_error().unwrap_or(0) != 0 {
                read_err = true;
            }
            break;
        }
        let name_cstr = unsafe { CStr::from_ptr((*ent).d_name.as_ptr()) };
        if name_cstr == c"." || name_cstr == c".." {
            continue;
        }
        entries.push(name_cstr.to_owned());
    }
    let _ = unsafe { libc::closedir(dirp) };
    if read_err {
        return Err(AppError::AtomicPublishFailed);
    }

    for entry in entries {
        let st = fstatat_nofollow(dirfd, &entry)?;
        if (st.st_mode & libc::S_IFMT) == libc::S_IFDIR {
            let sub = openat_dir_nofollow(dirfd, &entry)?;
            clear_dir_contents(sub.as_raw_fd())?;
            drop(sub);
            unlinkat_raw(dirfd, &entry, libc::AT_REMOVEDIR, false)?;
        } else {
            unlinkat_raw(dirfd, &entry, 0, false)?;
        }
    }
    Ok(())
}

/// Read a regular file using continuous descriptor-anchored `openat(..., O_NOFOLLOW | O_NONBLOCK)`,
/// `fstat` mode/owner/link-count verification, and bounded `.take(max_bytes + 1)` reads.
pub fn read_regular_file_anchored(
    path: &Path,
    max_bytes: usize,
    require_owner_only: bool,
) -> Result<Vec<u8>, AppError> {
    read_regular_file_anchored_inner(path, max_bytes, require_owner_only, false, false)
}

/// Read a per-principal `directory-view/v2` (or `v1`) file using continuous
/// descriptor-anchored traversal, rejecting symlinks, hardlinks, FIFOs,
/// world-accessible files (`0644`), world-accessible immediate parent
/// directories (`0755`), and any in-flight or interrupted managed export
/// marked by `.view.pending` (checked before and after reading alongside
/// inode stability).
pub fn read_view_file_anchored(path: &Path, max_bytes: usize) -> Result<Vec<u8>, AppError> {
    read_regular_file_anchored_inner(path, max_bytes, false, true, true)
}

fn read_regular_file_anchored_inner(
    path: &Path,
    max_bytes: usize,
    require_owner_only: bool,
    forbid_world_access: bool,
    fail_closed_if_pending: bool,
) -> Result<Vec<u8>, AppError> {
    let (is_absolute, mut parts) = parse_path_components(path)?;
    let Some(file_name) = parts.pop() else {
        return Err(AppError::InputCustody);
    };
    let mut cur = open_root_anchor(is_absolute, !parts.is_empty())?;
    if parts.is_empty() {
        let st = fstat_fd(cur.as_raw_fd())?;
        check_dir_stat(&st, false, false, forbid_world_access)?;
    } else {
        let last_idx = parts.len() - 1;
        for (idx, comp) in parts.iter().enumerate() {
            let next = openat_dir_nofollow(cur.as_raw_fd(), comp)?;
            let st = fstat_fd(next.as_raw_fd())?;
            let is_strict_ancestor = idx < last_idx;
            check_dir_stat(
                &st,
                is_strict_ancestor,
                false,
                !is_strict_ancestor && forbid_world_access,
            )?;
            cur = next;
        }
    }
    if fail_closed_if_pending
        && fstatat_nofollow_opt(cur.as_raw_fd(), c".view.pending")?.is_some()
    {
        return Err(AppError::InputCustody);
    }
    let owned = openat_reg_nofollow(cur.as_raw_fd(), &file_name)?;
    let st = fstat_fd(owned.as_raw_fd())?;
    check_reg_stat(&st, require_owner_only, forbid_world_access)?;
    if let Ok(sz) = usize::try_from(st.st_size)
        && sz > max_bytes
    {
        return Err(AppError::InputTooLarge);
    }
    let file = File::from(owned);
    let limit = u64::try_from(max_bytes)
        .unwrap_or(u64::MAX - 1)
        .saturating_add(1);
    let mut buf = Vec::new();
    file.take(limit)
        .read_to_end(&mut buf)
        .map_err(|_| AppError::InputCustody)?;
    if buf.len() > max_bytes {
        return Err(AppError::InputTooLarge);
    }
    if fail_closed_if_pending {
        if fstatat_nofollow_opt(cur.as_raw_fd(), c".view.pending")?.is_some() {
            return Err(AppError::InputCustody);
        }
        let after_st = fstatat_nofollow(cur.as_raw_fd(), &file_name)?;
        if after_st.st_dev != st.st_dev || after_st.st_ino != st.st_ino {
            return Err(AppError::InputCustody);
        }
    }
    Ok(buf)
}

/// Verify continuous descriptor-anchored custody for a local Unix domain socket path.
/// Refuses symlinks at any component, group/world-writable parent directories,
/// and non-socket or world-writable endpoints.
pub fn verify_socket_path_custody(path: &Path) -> Result<(), AppError> {
    let (is_absolute, mut parts) = parse_path_components(path)?;
    let Some(sock_name) = parts.pop() else {
        return Err(AppError::InputCustody);
    };
    let mut cur = open_root_anchor(is_absolute, !parts.is_empty())?;
    if parts.is_empty() {
        let st = fstat_fd(cur.as_raw_fd())?;
        check_dir_stat(&st, false, false, false)?;
    } else {
        let last_idx = parts.len() - 1;
        for (idx, comp) in parts.iter().enumerate() {
            let next = openat_dir_nofollow(cur.as_raw_fd(), comp)?;
            let st = fstat_fd(next.as_raw_fd())?;
            check_dir_stat(&st, idx < last_idx, false, false)?;
            cur = next;
        }
    }
    let st = fstatat_nofollow(cur.as_raw_fd(), &sock_name)?;
    if (st.st_mode & libc::S_IFMT) != libc::S_IFSOCK {
        return Err(AppError::InputCustody);
    }
    if (st.st_mode & 0o002) != 0 {
        return Err(AppError::InputCustody);
    }
    Ok(())
}

/// Wait via `poll(2)` until `fd` is ready for reading (`want_write = false`) or
/// writing (`want_write = true`), strictly bounded by `io_deadline`.
#[allow(unsafe_code)]
pub fn poll_fd_ready(fd: RawFd, want_write: bool, io_deadline: Instant) -> bool {
    let events = if want_write {
        libc::POLLOUT
    } else {
        libc::POLLIN
    };
    loop {
        let Some(rem) = io_deadline.checked_duration_since(Instant::now()) else {
            return false;
        };
        let timeout_ms = libc::c_int::try_from(rem.as_millis()).unwrap_or(libc::c_int::MAX);
        let mut pfd = libc::pollfd {
            fd,
            events,
            revents: 0,
        };
        let rc = unsafe { libc::poll(&raw mut pfd, 1, timeout_ms) };
        if rc > 0 {
            if (pfd.revents & libc::POLLNVAL) != 0 {
                return false;
            }
            if want_write {
                return (pfd.revents & (libc::POLLOUT | libc::POLLERR | libc::POLLHUP)) != 0;
            }
            return (pfd.revents & (libc::POLLIN | libc::POLLHUP | libc::POLLERR)) != 0;
        }
        if rc == 0 {
            return false;
        }
        if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        return false;
    }
}

/// Connect a non-blocking, close-on-exec local Unix stream socket strictly
/// bounded by `io_deadline`. Verifies `SO_ERROR == 0` when connect completes
/// asynchronously via `poll(POLLOUT)`.
#[allow(unsafe_code)]
pub fn connect_unix_nonblocking(path: &Path, io_deadline: Instant) -> Result<UnixStream, AppError> {
    if Instant::now() >= io_deadline {
        return Err(AppError::IoFailed);
    }
    let path_bytes = path.as_os_str().as_bytes();
    let mut addr: libc::sockaddr_un = unsafe { std::mem::zeroed() };
    if path_bytes.is_empty()
        || path_bytes.contains(&0)
        || path_bytes.len() >= addr.sun_path.len()
    {
        return Err(AppError::InputCustody);
    }

    let family = libc::sa_family_t::try_from(libc::AF_UNIX).map_err(|_| AppError::IoFailed)?;
    addr.sun_family = family;
    unsafe {
        std::ptr::copy_nonoverlapping(
            path_bytes.as_ptr(),
            addr.sun_path.as_mut_ptr().cast::<u8>(),
            path_bytes.len(),
        );
    }
    let addr_len = std::mem::offset_of!(libc::sockaddr_un, sun_path) + path_bytes.len() + 1;
    #[cfg(target_os = "macos")]
    {
        addr.sun_len = u8::try_from(addr_len).map_err(|_| AppError::InputCustody)?;
    }
    let socklen = libc::socklen_t::try_from(addr_len).map_err(|_| AppError::InputCustody)?;

    let fd = unsafe { libc::socket(libc::AF_UNIX, libc::SOCK_STREAM, 0) };
    if fd < 0 {
        return Err(AppError::IoFailed);
    }
    let owned = unsafe { OwnedFd::from_raw_fd(fd) };

    if unsafe { libc::fcntl(owned.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) } < 0 {
        return Err(AppError::IoFailed);
    }
    let fl = unsafe { libc::fcntl(owned.as_raw_fd(), libc::F_GETFL, 0) };
    if fl < 0
        || unsafe { libc::fcntl(owned.as_raw_fd(), libc::F_SETFL, fl | libc::O_NONBLOCK) } < 0
    {
        return Err(AppError::IoFailed);
    }

    let rc = unsafe {
        libc::connect(
            owned.as_raw_fd(),
            (&raw const addr).cast::<libc::sockaddr>(),
            socklen,
        )
    };
    if rc != 0 {
        let errno = std::io::Error::last_os_error().raw_os_error();
        let in_progress = errno == Some(libc::EINPROGRESS)
            || errno == Some(libc::EWOULDBLOCK)
            || errno == Some(libc::EAGAIN);
        if !in_progress {
            return Err(AppError::IoFailed);
        }
        if !poll_fd_ready(owned.as_raw_fd(), true, io_deadline) {
            return Err(AppError::IoFailed);
        }
        let mut so_err: libc::c_int = 0;
        let expected_len = libc::socklen_t::try_from(std::mem::size_of::<libc::c_int>())
            .map_err(|_| AppError::IoFailed)?;
        let mut len = expected_len;
        let gso = unsafe {
            libc::getsockopt(
                owned.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_ERROR,
                (&raw mut so_err).cast::<libc::c_void>(),
                &raw mut len,
            )
        };
        if gso != 0 || len != expected_len || so_err != 0 {
            return Err(AppError::IoFailed);
        }
    }

    Ok(UnixStream::from(owned))
}

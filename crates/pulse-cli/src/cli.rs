use std::fmt::Write as _;
use std::io::Read;
use std::path::PathBuf;

use serde::Serialize;

use crate::attach::run_attach_provider_reader;
use crate::compiler::{
    compile_store, landlord_from_view, load_and_verify_view, load_seat_from_store, revoke_seat,
    route_from_view, simulate_route,
};
use crate::error::AppError;
use crate::peercred::VerifiedPeerUid;
use crate::readiness::apply_readiness_to_view;
use crate::schema::{
    CallerSummary, ChannelEndpoint, DirectoryView, GatewayView, LandlordChannel, LandlordView,
    PeerEntry,
};

const VERSION_LINE: &str = concat!("curator-pulse ", env!("CARGO_PKG_VERSION"), "\n");

const HELP_TEXT: &str = "\
curator-pulse — verified read-only fleet directory & routing policy CLI

USAGE:
  curator-pulse whoami   (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]
  curator-pulse peers    (--view PATH | --store DIR) [--format json|text] [--with-readiness --host-sock PATH]
  curator-pulse route    <TARGET> (--view PATH | --store DIR) [--format json|text]
  curator-pulse landlord <TARGET> (--view PATH | --store DIR) [--format json|text]
  curator-pulse guide    (--view PATH | --store DIR)
  curator-pulse compile --topology PATH --policy PATH --store DIR
  curator-pulse revoke  --store DIR --seat SEAT
  curator-pulse attach-provider
  curator-pulse simulate-route --topology PATH --policy PATH --caller SEAT --target SEAT
  curator-pulse --help | -h
  curator-pulse --version | -V
";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Json,
    Text,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ViewSource {
    ViewFile(PathBuf),
    OwnerStore(PathBuf),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    Help,
    Version,
    Whoami {
        source: ViewSource,
        format: OutputFormat,
        readiness_sock: Option<PathBuf>,
    },
    Peers {
        source: ViewSource,
        format: OutputFormat,
        readiness_sock: Option<PathBuf>,
    },
    Route {
        target: String,
        source: ViewSource,
        format: OutputFormat,
    },
    Landlord {
        target: String,
        source: ViewSource,
        format: OutputFormat,
    },
    Guide {
        source: ViewSource,
    },
    Compile {
        topology: PathBuf,
        policy: PathBuf,
        store: PathBuf,
    },
    Revoke {
        store: PathBuf,
        seat: String,
    },
    AttachProvider,
    SimulateRoute {
        topology: PathBuf,
        policy: PathBuf,
        caller: String,
        target: String,
    },
}

fn next_flag_value(args: &[String], idx: &mut usize) -> Result<String, AppError> {
    *idx += 1;
    let Some(val) = args.get(*idx) else {
        return Err(AppError::Usage);
    };
    if val.is_empty() {
        return Err(AppError::Usage);
    }
    Ok(val.clone())
}

fn set_once<T>(slot: &mut Option<T>, value: T) -> Result<(), AppError> {
    if slot.is_some() {
        return Err(AppError::Usage);
    }
    *slot = Some(value);
    Ok(())
}

fn resolve_view_source(
    view: Option<PathBuf>,
    store: Option<PathBuf>,
) -> Result<ViewSource, AppError> {
    match (view, store) {
        (Some(v), None) => Ok(ViewSource::ViewFile(v)),
        (None, Some(s)) => Ok(ViewSource::OwnerStore(s)),
        _ => Err(AppError::Usage),
    }
}

fn parse_format(raw: &str) -> Result<OutputFormat, AppError> {
    match raw {
        "json" => Ok(OutputFormat::Json),
        "text" => Ok(OutputFormat::Text),
        _ => Err(AppError::Usage),
    }
}

/// Deterministic hand-rolled argument parser with zero ambient env/CWD authority.
pub fn parse_args(args: &[String]) -> Result<Command, AppError> {
    let Some(cmd) = args.first().map(String::as_str) else {
        return Err(AppError::Usage);
    };
    let rest = &args[1..];
    match cmd {
        "--help" | "-h" => {
            if rest.is_empty() {
                Ok(Command::Help)
            } else {
                Err(AppError::Usage)
            }
        }
        "--version" | "-V" => {
            if rest.is_empty() {
                Ok(Command::Version)
            } else {
                Err(AppError::Usage)
            }
        }
        "whoami" | "peers" => {
            let mut view = None;
            let mut store = None;
            let mut format = None;
            let mut with_readiness = false;
            let mut host_sock = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--view" => set_once(&mut view, PathBuf::from(next_flag_value(rest, &mut i)?))?,
                    "--store" => {
                        set_once(&mut store, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--format" => set_once(&mut format, parse_format(&next_flag_value(rest, &mut i)?)?)?,
                    "--with-readiness" => {
                        if with_readiness {
                            return Err(AppError::Usage);
                        }
                        with_readiness = true;
                    }
                    "--host-sock" => {
                        set_once(&mut host_sock, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    _ => return Err(AppError::Usage),
                }
                i += 1;
            }
            let readiness_sock = match (with_readiness, host_sock) {
                (false, None) => None,
                (true, Some(sock)) => Some(sock),
                _ => return Err(AppError::Usage),
            };
            let source = resolve_view_source(view, store)?;
            let format = format.unwrap_or(OutputFormat::Json);
            if cmd == "whoami" {
                Ok(Command::Whoami {
                    source,
                    format,
                    readiness_sock,
                })
            } else {
                Ok(Command::Peers {
                    source,
                    format,
                    readiness_sock,
                })
            }
        }
        "route" | "landlord" => {
            let mut target = None;
            let mut view = None;
            let mut store = None;
            let mut format = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--view" => set_once(&mut view, PathBuf::from(next_flag_value(rest, &mut i)?))?,
                    "--store" => {
                        set_once(&mut store, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--format" => set_once(&mut format, parse_format(&next_flag_value(rest, &mut i)?)?)?,
                    s if s.starts_with('-') => return Err(AppError::Usage),
                    positional => {
                        if positional.is_empty() {
                            return Err(AppError::Usage);
                        }
                        set_once(&mut target, positional.to_string())?;
                    }
                }
                i += 1;
            }
            let Some(target) = target else {
                return Err(AppError::Usage);
            };
            let source = resolve_view_source(view, store)?;
            let format = format.unwrap_or(OutputFormat::Json);
            if cmd == "route" {
                Ok(Command::Route {
                    target,
                    source,
                    format,
                })
            } else {
                Ok(Command::Landlord {
                    target,
                    source,
                    format,
                })
            }
        }
        "guide" => {
            let mut view = None;
            let mut store = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--view" => set_once(&mut view, PathBuf::from(next_flag_value(rest, &mut i)?))?,
                    "--store" => {
                        set_once(&mut store, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    _ => return Err(AppError::Usage),
                }
                i += 1;
            }
            let source = resolve_view_source(view, store)?;
            Ok(Command::Guide { source })
        }
        "compile" => {
            let mut topology = None;
            let mut policy = None;
            let mut store = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--topology" => {
                        set_once(&mut topology, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--policy" => {
                        set_once(&mut policy, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--store" => {
                        set_once(&mut store, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    _ => return Err(AppError::Usage),
                }
                i += 1;
            }
            let (Some(topology), Some(policy), Some(store)) = (topology, policy, store) else {
                return Err(AppError::Usage);
            };
            Ok(Command::Compile {
                topology,
                policy,
                store,
            })
        }
        "revoke" => {
            let mut store = None;
            let mut seat = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--store" => {
                        set_once(&mut store, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--seat" => set_once(&mut seat, next_flag_value(rest, &mut i)?)?,
                    _ => return Err(AppError::Usage),
                }
                i += 1;
            }
            let (Some(store), Some(seat)) = (store, seat) else {
                return Err(AppError::Usage);
            };
            Ok(Command::Revoke { store, seat })
        }
        "attach-provider" => {
            if rest.is_empty() {
                Ok(Command::AttachProvider)
            } else {
                Err(AppError::Usage)
            }
        }
        "simulate-route" => {
            let mut topology = None;
            let mut policy = None;
            let mut caller = None;
            let mut target = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--topology" => {
                        set_once(&mut topology, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--policy" => {
                        set_once(&mut policy, PathBuf::from(next_flag_value(rest, &mut i)?))?
                    }
                    "--caller" => set_once(&mut caller, next_flag_value(rest, &mut i)?)?,
                    "--target" => set_once(&mut target, next_flag_value(rest, &mut i)?)?,
                    _ => return Err(AppError::Usage),
                }
                i += 1;
            }
            let (Some(topology), Some(policy), Some(caller), Some(target)) =
                (topology, policy, caller, target)
            else {
                return Err(AppError::Usage);
            };
            Ok(Command::SimulateRoute {
                topology,
                policy,
                caller,
                target,
            })
        }
        _ => Err(AppError::Usage),
    }
}

fn load_view_from_source(source: &ViewSource) -> Result<DirectoryView, AppError> {
    match source {
        ViewSource::ViewFile(path) => load_and_verify_view(path),
        ViewSource::OwnerStore(store) => {
            let peer = VerifiedPeerUid::from_current_process()?;
            load_seat_from_store(store, peer)
        }
    }
}

#[derive(Serialize)]
struct WhoamiOutput<'a> {
    caller: &'a CallerSummary,
    landlord: &'a Option<LandlordView>,
    supervisor: &'a Option<String>,
    supervisor_preferred_channel: &'a Option<ChannelEndpoint>,
    supervisor_channels: &'a [ChannelEndpoint],
    supervisor_landlord: &'a Option<LandlordView>,
    gateway: &'a Option<GatewayView>,
    visible_peer_count: usize,
    guide_peers_truncated: bool,
}

#[derive(Serialize)]
struct PeersOutput<'a> {
    caller: &'a str,
    peers: &'a [PeerEntry],
    visible_peer_count: usize,
    guide_peers_truncated: bool,
}

#[derive(Serialize)]
struct RevokeOutput<'a> {
    status: &'static str,
    seat: &'a str,
    revocation_epoch: u64,
}

fn format_channel_bare(ch: &ChannelEndpoint) -> String {
    format!("{}:{}", ch.kind.as_str(), ch.target)
}

fn format_channels_csv(channels: &[ChannelEndpoint]) -> String {
    let mut out = String::new();
    for (idx, ch) in channels.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        if ch.preferred {
            out.push('*');
        }
        let _ = write!(out, "{}:{}", ch.kind.as_str(), ch.target);
    }
    out
}

fn format_landlord_channels_csv(channels: &[LandlordChannel]) -> String {
    let mut out = String::new();
    for (idx, ch) in channels.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        if ch.preferred {
            out.push('*');
        }
        let _ = write!(out, "{}:{}", ch.kind.as_str(), ch.target);
    }
    out
}

fn format_landlord_summary(lv: &LandlordView) -> String {
    format!(
        "{}:{}:{}",
        lv.id,
        lv.preferred_channel.kind.as_str(),
        lv.preferred_channel.target
    )
}

fn to_json_line<T: Serialize>(value: &T) -> Result<Vec<u8>, AppError> {
    let mut bytes = serde_json::to_vec(value).map_err(|_| AppError::IoFailed)?;
    bytes.push(b'\n');
    Ok(bytes)
}

/// Execute parsed CLI command, returning complete stdout bytes on success.
/// On any error, returns `Err(AppError)` with zero stdout emitted.
pub fn execute_cli<R: Read>(args: &[String], stdin: R) -> Result<Vec<u8>, AppError> {
    match parse_args(args)? {
        Command::Help => Ok(HELP_TEXT.as_bytes().to_vec()),
        Command::Version => Ok(VERSION_LINE.as_bytes().to_vec()),
        Command::Whoami {
            source,
            format,
            readiness_sock,
        } => {
            let mut view = load_view_from_source(&source)?;
            if let Some(sock) = &readiness_sock {
                apply_readiness_to_view(&mut view, sock);
            }
            match format {
                OutputFormat::Json => to_json_line(&WhoamiOutput {
                    caller: &view.caller,
                    landlord: &view.landlord,
                    supervisor: &view.supervisor,
                    supervisor_preferred_channel: &view.supervisor_preferred_channel,
                    supervisor_channels: &view.supervisor_channels,
                    supervisor_landlord: &view.supervisor_landlord,
                    gateway: &view.gateway,
                    visible_peer_count: view.visible_peer_count,
                    guide_peers_truncated: view.guide_peers_truncated,
                }),
                OutputFormat::Text => {
                    let mut out = format!(
                        "seat: {}\nclass: {}\ntrust_boundary: {}\nadversarial_isolation: {}\n",
                        view.caller.seat,
                        view.caller.class.as_str(),
                        view.caller.trust_boundary,
                        view.caller.adversarial_isolation
                    );
                    if let Some(lv) = &view.landlord {
                        let _ = writeln!(out, "landlord: {}", format_landlord_summary(lv));
                    }
                    if let Some(sup) = &view.supervisor {
                        let _ = writeln!(out, "supervisor: {sup}");
                    }
                    if let Some(pref) = &view.supervisor_preferred_channel {
                        let _ = writeln!(
                            out,
                            "supervisor_preferred_channel: {}",
                            format_channel_bare(pref)
                        );
                    }
                    if !view.supervisor_channels.is_empty() {
                        let _ = writeln!(
                            out,
                            "supervisor_channels: {}",
                            format_channels_csv(&view.supervisor_channels)
                        );
                    }
                    if let Some(sup_lv) = &view.supervisor_landlord {
                        let _ = writeln!(
                            out,
                            "supervisor_landlord: {}",
                            format_landlord_summary(sup_lv)
                        );
                    }
                    if let Some(gw) = &view.gateway {
                        let _ = writeln!(out, "gateway: {} ({})", gw.alias, gw.route_mode);
                        if let Some(pref) = &gw.preferred_channel {
                            let _ = writeln!(
                                out,
                                "gateway_preferred_channel: {}",
                                format_channel_bare(pref)
                            );
                        }
                        if !gw.channels.is_empty() {
                            let _ = writeln!(
                                out,
                                "gateway_channels: {}",
                                format_channels_csv(&gw.channels)
                            );
                        }
                    }
                    let _ = writeln!(out, "visible_peers: {}", view.visible_peer_count);
                    Ok(out.into_bytes())
                }
            }
        }
        Command::Peers {
            source,
            format,
            readiness_sock,
        } => {
            let mut view = load_view_from_source(&source)?;
            if let Some(sock) = &readiness_sock {
                apply_readiness_to_view(&mut view, sock);
            }
            match format {
                OutputFormat::Json => to_json_line(&PeersOutput {
                    caller: &view.caller.seat,
                    peers: &view.peers,
                    visible_peer_count: view.visible_peer_count,
                    guide_peers_truncated: view.guide_peers_truncated,
                }),
                OutputFormat::Text => {
                    let mut out = String::new();
                    for peer in &view.peers {
                        let perm = if peer.can_message {
                            "message"
                        } else {
                            "observe"
                        };
                        let channels_col = if peer.channels.is_empty() {
                            "-".to_string()
                        } else {
                            format_channels_csv(&peer.channels)
                        };
                        let landlord_col = peer
                            .landlord
                            .as_ref()
                            .map_or_else(|| "-".to_string(), format_landlord_summary);
                        let _ = writeln!(
                            out,
                            "{}\t{}\t{}\t{}\t{}\t{}\t{}",
                            peer.seat,
                            perm,
                            peer.readiness.as_str(),
                            peer.domains.join(","),
                            peer.tools.join(","),
                            channels_col,
                            landlord_col
                        );
                    }
                    Ok(out.into_bytes())
                }
            }
        }
        Command::Route {
            target,
            source,
            format,
        } => {
            let view = load_view_from_source(&source)?;
            let decision = route_from_view(&view, &target)?;
            match format {
                OutputFormat::Json => to_json_line(&decision),
                OutputFormat::Text => {
                    let preferred_col = decision
                        .preferred_channel
                        .as_ref()
                        .map_or_else(|| "-".to_string(), format_channel_bare);
                    let channels_col = if decision.channels.is_empty() {
                        "-".to_string()
                    } else {
                        format_channels_csv(&decision.channels)
                    };
                    let landlord_col = decision
                        .landlord
                        .as_ref()
                        .map_or_else(|| "-".to_string(), format_landlord_summary);
                    Ok(format!(
                        "{}\t{}\t{}\t{}\n",
                        decision.mode.as_str(),
                        preferred_col,
                        channels_col,
                        landlord_col
                    )
                    .into_bytes())
                }
            }
        }
        Command::Landlord {
            target,
            source,
            format,
        } => {
            let view = load_view_from_source(&source)?;
            let result = landlord_from_view(&view, &target)?;
            match format {
                OutputFormat::Json => to_json_line(&result),
                OutputFormat::Text => {
                    let lv = &result.landlord;
                    let mut out = format!(
                        "seat: {}\nlandlord_id: {}\ndisplay_name: {}\n",
                        result.target, lv.id, lv.display_name
                    );
                    if let Some(role) = &lv.role {
                        let _ = writeln!(out, "role: {role}");
                    }
                    let _ = writeln!(
                        out,
                        "preferred_channel: {}:{}",
                        lv.preferred_channel.kind.as_str(),
                        lv.preferred_channel.target
                    );
                    let _ = writeln!(
                        out,
                        "channels: {}",
                        format_landlord_channels_csv(&lv.channels)
                    );
                    let _ = writeln!(out, "inherited: {}", lv.inherited);
                    if let Some(src) = &lv.source_seat {
                        let _ = writeln!(out, "source_seat: {src}");
                    }
                    Ok(out.into_bytes())
                }
            }
        }
        Command::Guide { source } => {
            let view = load_view_from_source(&source)?;
            Ok(view.guide_block.into_bytes())
        }
        Command::Compile {
            topology,
            policy,
            store,
        } => {
            let summary = compile_store(&topology, &policy, &store)?;
            to_json_line(&summary)
        }
        Command::Revoke { store, seat } => {
            let ledger = revoke_seat(&store, &seat)?;
            to_json_line(&RevokeOutput {
                status: "ok",
                seat: &seat,
                revocation_epoch: ledger.revocation_epoch,
            })
        }
        Command::AttachProvider => run_attach_provider_reader(stdin),
        Command::SimulateRoute {
            topology,
            policy,
            caller,
            target,
        } => {
            let sim = simulate_route(&topology, &policy, &caller, &target)?;
            to_json_line(&sim)
        }
    }
}

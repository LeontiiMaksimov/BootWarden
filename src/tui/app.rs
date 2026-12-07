//! State machine of the interactive interface.
//!
//! [`App`] owns all state and has no terminal or thread dependencies: keys
//! go in through [`App::on_key`], worker results through [`App::on_msg`],
//! and both may return a [`Job`] for the caller to run in the background.
//! That keeps every transition testable without a terminal.

use crate::device::BlockDevice;
use crate::error::{Error, ErrorKind, Result};
use crate::model::{StoreData, Target, TargetKind};
use crate::ops::{AcceptCandidate, Candidate, Prepared};
use crate::store::{self, KdfParams, Session};
use crate::system::System;
use crate::verify::{Headline, Level, Report, TargetReport, VerifyEvent};
use ratatui::crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::Sender;
use zeroize::Zeroizing;

/// Longest password or confirmation word accepted from the keyboard.
const MAX_INPUT: usize = 256;

/// Work to run off the UI thread.
pub enum Job {
    Unlock(Zeroizing<String>),
    Create(Zeroizing<String>),
    Verify {
        targets: Vec<Target>,
        enrolled: usize,
    },
    ListCandidates,
    PrepareEnroll(Vec<EnrollRow>),
    PrepareAccept(Box<Target>),
}

/// Results coming back from background work.
pub enum WorkerMsg {
    Unlocked(Result<Session>),
    TargetStarted(usize),
    Progress(usize, u64, u64),
    TargetFinished(usize, TargetReport),
    VerifyDone(Report),
    Candidates(Result<(Vec<BlockDevice>, Vec<Candidate>)>),
    EnrollPrepared(Vec<(EnrollRow, Result<Prepared>)>),
    AcceptPrepared(Result<AcceptCandidate>),
}

/// One row of the enrollment screen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnrollRow {
    /// Device path, `None` for UEFI variables.
    pub path: Option<String>,
    pub kind: TargetKind,
    pub recommended: bool,
    pub reason: String,
    pub suggested_name: String,
    /// Device description for display.
    pub device_desc: String,
    pub already_enrolled: bool,
}

/// What is being confirmed.
pub enum ConfirmKind {
    Remove { name: String },
    Accept { candidate: Box<AcceptCandidate> },
}

impl ConfirmKind {
    /// The word that must be typed.
    pub fn word(&self) -> &'static str {
        match self {
            Self::Remove { .. } => "REMOVE",
            Self::Accept { .. } => "ACCEPT",
        }
    }
}

/// Stage of password entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PwStage {
    Enter,
    Repeat,
}

/// The current screen.
pub enum Mode {
    Unlock {
        /// True when no store exists and one will be created.
        creating: bool,
        backup_exists: bool,
        stage: PwStage,
        input: Zeroizing<String>,
        first: Option<Zeroizing<String>>,
        error: Option<String>,
    },
    Dashboard,
    Detail {
        target_id: u32,
        scroll: usize,
    },
    Enroll {
        rows: Vec<EnrollRow>,
        checked: Vec<bool>,
        selected: usize,
    },
    Confirm {
        kind: ConfirmKind,
        input: String,
    },
    /// A scrollable message that must be acknowledged.
    Message {
        title: String,
        lines: Vec<String>,
        scroll: usize,
    },
    Help,
}

/// A background job in progress.
pub struct Running {
    pub label: String,
    /// Index of the target being measured, with bytes done and total.
    pub current: Option<(usize, u64, u64)>,
    /// Target ids in the order they are being verified.
    pub order: Vec<u32>,
}

/// All state of the interactive interface.
pub struct App {
    pub store_path: PathBuf,
    pub mode: Mode,
    pub session: Option<Session>,
    /// Notices shown on the unlock screen (legacy files, volatile storage).
    pub notices: Vec<String>,
    pub status: String,
    pub status_level: Level,
    /// Selected row on the dashboard.
    pub selected: usize,
    /// Results from this session, by target id.
    pub reports: HashMap<u32, TargetReport>,
    /// Headline of the last verification run in this session.
    pub headline: Option<Headline>,
    pub running: Option<Running>,
    pub quit: bool,
    /// Largest useful scroll offset of the view drawn last. Written by the
    /// renderer, which is the only place that knows the wrapped line count.
    pub scroll_limit: std::cell::Cell<usize>,
    quit_when_idle: bool,
    /// True if the last verification could not be recorded in the store.
    record_failed: bool,
    cancel: Arc<AtomicBool>,
    now: Arc<dyn Fn() -> u64 + Send + Sync>,
    is_fake: bool,
}

fn is_ctrl_c(key: &KeyEvent) -> bool {
    key.modifiers.contains(KeyModifiers::CONTROL) && matches!(key.code, KeyCode::Char('c' | 'C'))
}

impl App {
    /// Create the application state for a store path.
    pub fn new(
        store_path: PathBuf,
        state: store::StoreState,
        notices: Vec<String>,
        cancel: Arc<AtomicBool>,
        sys: &Arc<dyn System>,
    ) -> Self {
        let (creating, backup_exists) = match state {
            store::StoreState::Present => (false, false),
            store::StoreState::Missing { backup_exists } => (true, backup_exists),
        };
        let clock = Arc::clone(sys);
        Self {
            store_path,
            mode: Mode::Unlock {
                creating,
                backup_exists,
                stage: PwStage::Enter,
                input: Zeroizing::new(String::new()),
                first: None,
                error: None,
            },
            session: None,
            notices,
            status: String::new(),
            status_level: Level::Good,
            selected: 0,
            reports: HashMap::new(),
            scroll_limit: std::cell::Cell::new(usize::MAX),
            headline: None,
            running: None,
            quit: false,
            quit_when_idle: false,
            record_failed: false,
            cancel,
            now: Arc::new(move || clock.now()),
            is_fake: sys.is_fake(),
        }
    }

    /// True if devices are simulated (test builds only).
    pub fn is_fake(&self) -> bool {
        self.is_fake
    }

    /// Enrolled targets, empty before unlocking.
    pub fn targets(&self) -> &[Target] {
        self.session
            .as_ref()
            .map_or(&[], |s| s.data.targets.as_slice())
    }

    fn set_status(&mut self, level: Level, text: impl Into<String>) {
        self.status = text.into();
        self.status_level = level;
    }

    fn clamp_selection(&mut self) {
        let n = self.targets().len();
        if n == 0 {
            self.selected = 0;
        } else if self.selected >= n {
            self.selected = n - 1;
        }
    }

    fn selected_target(&self) -> Option<&Target> {
        self.targets().get(self.selected)
    }

    /// Save the store. If that fails, put back `before` (the data as it was
    /// before the change being saved), so that a change the user was told
    /// failed is neither shown nor written by a later save.
    fn save_or_revert(&mut self, before: StoreData) -> bool {
        let Some(session) = self.session.as_mut() else {
            return false;
        };
        match session.save() {
            Ok(()) => true,
            Err(e) => {
                session.data = before;
                self.set_status(Level::Bad, format!("COULD NOT SAVE THE STORE: {e}"));
                false
            }
        }
    }

    /// Process exit code for the session: 0 only if the last verification
    /// was a trustworthy match and was recorded, 1 for a mismatch, 3
    /// otherwise.
    pub fn exit_code(&self) -> i32 {
        use crate::verify::{EXIT_ERROR, EXIT_MATCH, EXIT_MISMATCH};
        match &self.headline {
            Some(h) if h.level == Level::Good && !self.record_failed => EXIT_MATCH,
            Some(h) if h.level == Level::Bad && h.title == "MISMATCH" => EXIT_MISMATCH,
            _ => EXIT_ERROR,
        }
    }

    /// Ask the app to stop. A running measurement is cancelled first.
    pub fn request_quit(&mut self) {
        if self.running.is_some() {
            self.cancel.store(true, Ordering::Relaxed);
            self.quit_when_idle = true;
            self.set_status(Level::Warn, "Stopping...");
        } else {
            self.quit = true;
        }
    }

    fn start(&mut self, label: &str, order: Vec<u32>) {
        self.running = Some(Running {
            label: label.to_owned(),
            current: None,
            order,
        });
    }

    fn start_verify(&mut self) -> Option<Job> {
        let targets: Vec<Target> = self.targets().to_vec();
        if targets.is_empty() {
            self.set_status(Level::Warn, "No targets enrolled. Press e to enroll.");
            return None;
        }
        for t in &targets {
            self.reports.remove(&t.id);
        }
        self.headline = None;
        self.start("Verifying", targets.iter().map(|t| t.id).collect());
        self.set_status(Level::Warn, "Verifying...");
        let enrolled = targets.len();
        Some(Job::Verify { targets, enrolled })
    }

    /// Handle a key press.
    pub fn on_key(&mut self, key: KeyEvent) -> Option<Job> {
        if is_ctrl_c(&key) {
            self.request_quit();
            return None;
        }
        if self.running.is_some() {
            match key.code {
                KeyCode::Esc => {
                    self.cancel.store(true, Ordering::Relaxed);
                    self.set_status(Level::Warn, "Cancelling...");
                }
                KeyCode::Char('q') if !matches!(self.mode, Mode::Unlock { .. }) => {
                    self.request_quit()
                }
                _ => {}
            }
            return None;
        }
        match &self.mode {
            Mode::Unlock { .. } => self.key_unlock(key),
            Mode::Dashboard => self.key_dashboard(key),
            Mode::Detail { .. } => self.key_detail(key),
            Mode::Enroll { .. } => self.key_enroll(key),
            Mode::Confirm { .. } => self.key_confirm(key),
            Mode::Message { .. } => {
                self.key_message(key);
                None
            }
            Mode::Help => {
                self.mode = Mode::Dashboard;
                None
            }
        }
    }

    fn key_unlock(&mut self, key: KeyEvent) -> Option<Job> {
        let Mode::Unlock {
            creating,
            stage,
            input,
            first,
            error,
            ..
        } = &mut self.mode
        else {
            return None;
        };
        match key.code {
            KeyCode::Esc => {
                self.quit = true;
                None
            }
            KeyCode::Backspace => {
                input.pop();
                None
            }
            KeyCode::Char(c) => {
                if input.chars().count() < MAX_INPUT && !c.is_control() {
                    // Reserve once so that pushing never reallocates and
                    // leaves password bytes behind in freed memory.
                    if input.capacity() == 0 {
                        input.reserve(MAX_INPUT * 4);
                    }
                    input.push(c);
                }
                None
            }
            KeyCode::Enter => {
                *error = None;
                if !*creating {
                    let pw = std::mem::replace(input, Zeroizing::new(String::new()));
                    self.start("Unlocking (deriving key)", Vec::new());
                    return Some(Job::Unlock(pw));
                }
                match stage {
                    PwStage::Enter => {
                        if let Err(e) = store::check_password_strength(input) {
                            *error = Some(e.to_string());
                            input.clear();
                            return None;
                        }
                        *first = Some(std::mem::replace(input, Zeroizing::new(String::new())));
                        *stage = PwStage::Repeat;
                        None
                    }
                    PwStage::Repeat => {
                        let pw = std::mem::replace(input, Zeroizing::new(String::new()));
                        let same = first.as_ref().is_some_and(|f| **f == *pw);
                        *first = None;
                        *stage = PwStage::Enter;
                        if !same {
                            *error = Some("The two entries differ. Start again.".to_owned());
                            return None;
                        }
                        self.start("Creating store (deriving key)", Vec::new());
                        Some(Job::Create(pw))
                    }
                }
            }
            _ => None,
        }
    }

    fn key_dashboard(&mut self, key: KeyEvent) -> Option<Job> {
        let n = self.targets().len();
        match key.code {
            KeyCode::Char('q') | KeyCode::Esc => {
                self.request_quit();
                None
            }
            KeyCode::Down | KeyCode::Char('j') => {
                if n > 0 {
                    self.selected = (self.selected + 1) % n;
                }
                None
            }
            KeyCode::Up | KeyCode::Char('k') => {
                if n > 0 {
                    self.selected = (self.selected + n - 1) % n;
                }
                None
            }
            KeyCode::Char('v') => self.start_verify(),
            KeyCode::Enter | KeyCode::Right => {
                if let Some(t) = self.selected_target() {
                    self.mode = Mode::Detail {
                        target_id: t.id,
                        scroll: 0,
                    };
                }
                None
            }
            KeyCode::Char('e') => {
                self.start("Listing devices", Vec::new());
                Some(Job::ListCandidates)
            }
            KeyCode::Char('d') => {
                if let Some(t) = self.selected_target() {
                    self.mode = Mode::Confirm {
                        kind: ConfirmKind::Remove {
                            name: t.name.clone(),
                        },
                        input: String::new(),
                    };
                }
                None
            }
            KeyCode::Char('a') => self.start_accept(),
            KeyCode::Char('?') | KeyCode::Char('h') | KeyCode::F(1) => {
                self.mode = Mode::Help;
                None
            }
            _ => None,
        }
    }

    fn start_accept(&mut self) -> Option<Job> {
        let target = match &self.mode {
            Mode::Detail { target_id, .. } => {
                let id = *target_id;
                self.targets().iter().find(|t| t.id == id).cloned()
            }
            _ => self.selected_target().cloned(),
        }?;
        self.start(
            &format!("Measuring {} for a new baseline", target.name),
            Vec::new(),
        );
        Some(Job::PrepareAccept(Box::new(target)))
    }

    fn key_detail(&mut self, key: KeyEvent) -> Option<Job> {
        let limit = self.scroll_limit.get();
        let Mode::Detail { scroll, .. } = &mut self.mode else {
            return None;
        };
        // The renderer clamps what it shows; clamp the stored offset too so
        // that scrolling back up responds at once.
        let at = (*scroll).min(limit);
        match key.code {
            KeyCode::Esc | KeyCode::Char('q') | KeyCode::Left | KeyCode::Backspace => {
                self.mode = Mode::Dashboard;
                None
            }
            KeyCode::Down | KeyCode::Char('j') => {
                *scroll = at.saturating_add(1).min(limit);
                None
            }
            KeyCode::Up | KeyCode::Char('k') => {
                *scroll = at.saturating_sub(1);
                None
            }
            KeyCode::PageDown | KeyCode::Char(' ') => {
                *scroll = at.saturating_add(15).min(limit);
                None
            }
            KeyCode::PageUp => {
                *scroll = at.saturating_sub(15);
                None
            }
            KeyCode::Home => {
                *scroll = 0;
                None
            }
            KeyCode::End => {
                *scroll = limit;
                None
            }
            KeyCode::Char('a') => self.start_accept(),
            _ => None,
        }
    }

    fn key_enroll(&mut self, key: KeyEvent) -> Option<Job> {
        let Mode::Enroll {
            rows,
            checked,
            selected,
        } = &mut self.mode
        else {
            return None;
        };
        let n = rows.len();
        match key.code {
            KeyCode::Esc | KeyCode::Char('q') => {
                self.mode = Mode::Dashboard;
                None
            }
            KeyCode::Down | KeyCode::Char('j') => {
                if n > 0 {
                    *selected = (*selected + 1) % n;
                }
                None
            }
            KeyCode::Up | KeyCode::Char('k') => {
                if n > 0 {
                    *selected = (*selected + n - 1) % n;
                }
                None
            }
            KeyCode::Char(' ') => {
                if let (Some(c), Some(r)) = (checked.get_mut(*selected), rows.get(*selected))
                    && !r.already_enrolled
                {
                    *c = !*c;
                }
                None
            }
            KeyCode::Char('r') => {
                for (c, r) in checked.iter_mut().zip(rows.iter()) {
                    *c = r.recommended && !r.already_enrolled;
                }
                None
            }
            KeyCode::Enter => {
                let picked: Vec<EnrollRow> = rows
                    .iter()
                    .zip(checked.iter())
                    .filter(|(_, c)| **c)
                    .map(|(r, _)| r.clone())
                    .collect();
                if picked.is_empty() {
                    self.set_status(
                        Level::Warn,
                        "Nothing selected. Space selects, r selects the recommended set.",
                    );
                    return None;
                }
                self.mode = Mode::Dashboard;
                self.start("Measuring new targets", Vec::new());
                Some(Job::PrepareEnroll(picked))
            }
            _ => None,
        }
    }

    fn key_confirm(&mut self, key: KeyEvent) -> Option<Job> {
        let Mode::Confirm { kind, input } = &mut self.mode else {
            return None;
        };
        match key.code {
            KeyCode::Esc => {
                self.mode = Mode::Dashboard;
                self.set_status(Level::Warn, "Cancelled. Nothing was changed.");
            }
            KeyCode::Backspace => {
                input.pop();
            }
            KeyCode::Char(c) => {
                if input.len() < 16 && c.is_ascii_alphabetic() {
                    input.push(c.to_ascii_uppercase());
                }
            }
            KeyCode::Enter => {
                if input.as_str() != kind.word() {
                    input.clear();
                    return None;
                }
                let Mode::Confirm { kind, .. } = std::mem::replace(&mut self.mode, Mode::Dashboard)
                else {
                    return None;
                };
                self.apply_confirmed(kind);
            }
            _ => {}
        }
        None
    }

    fn apply_confirmed(&mut self, kind: ConfirmKind) {
        let now = (self.now)();
        let Some(session) = self.session.as_mut() else {
            return;
        };
        match kind {
            ConfirmKind::Remove { name } => {
                let before = session.data.clone();
                let id = session.data.find(&name).map(|t| t.id);
                match session.data.remove(&name, now) {
                    Ok(()) => {
                        if let Some(id) = id {
                            self.reports.remove(&id);
                        }
                        self.headline = None;
                        if self.save_or_revert(before) {
                            self.set_status(
                                Level::Warn,
                                format!("Removed '{name}'. It is no longer checked."),
                            );
                        }
                    }
                    Err(e) => self.set_status(Level::Bad, e.to_string()),
                }
                self.clamp_selection();
            }
            ConfirmKind::Accept { candidate } => {
                let name = candidate.target.clone();
                let before = session.data.clone();
                let id = session.data.find(&name).map(|t| t.id);
                match session
                    .data
                    .accept_baseline(&name, candidate.measurement, now)
                {
                    Ok(()) => {
                        if let Some(id) = id {
                            self.reports.remove(&id);
                        }
                        self.headline = None;
                        if self.save_or_revert(before) {
                            self.set_status(
                                Level::Warn,
                                format!(
                                    "New baseline stored for '{name}'. Press v to verify again."
                                ),
                            );
                        }
                    }
                    Err(e) => self.set_status(Level::Bad, e.to_string()),
                }
            }
        }
    }

    fn key_message(&mut self, key: KeyEvent) {
        let limit = self.scroll_limit.get();
        let Mode::Message { scroll, .. } = &mut self.mode else {
            return;
        };
        let at = (*scroll).min(limit);
        match key.code {
            KeyCode::Down | KeyCode::Char('j') => *scroll = at.saturating_add(1).min(limit),
            KeyCode::Up | KeyCode::Char('k') => *scroll = at.saturating_sub(1),
            KeyCode::PageDown => *scroll = at.saturating_add(15).min(limit),
            KeyCode::PageUp => *scroll = at.saturating_sub(15),
            KeyCode::Enter | KeyCode::Esc | KeyCode::Char('q') => self.mode = Mode::Dashboard,
            _ => {}
        }
    }

    fn job_finished(&mut self) {
        self.running = None;
        if self.quit_when_idle {
            self.quit = true;
        } else {
            // A cancelled job must not cancel the next one.
            self.cancel.store(false, Ordering::Relaxed);
        }
    }

    /// Handle a message from background work.
    pub fn on_msg(&mut self, msg: WorkerMsg) -> Option<Job> {
        match msg {
            WorkerMsg::Unlocked(result) => {
                self.job_finished();
                match result {
                    Ok(session) => {
                        let was_creating = matches!(self.mode, Mode::Unlock { creating: true, .. });
                        self.session = Some(session);
                        self.mode = Mode::Dashboard;
                        if was_creating {
                            self.set_status(
                                Level::Warn,
                                "NEW store created. Press e to enroll targets.",
                            );
                            return None;
                        }
                        if self.targets().is_empty() {
                            self.set_status(Level::Warn, "No targets enrolled. Press e to enroll.");
                            return None;
                        }
                        return self.start_verify();
                    }
                    Err(e) => {
                        if let Mode::Unlock {
                            error,
                            input,
                            first,
                            stage,
                            ..
                        } = &mut self.mode
                        {
                            *error = Some(e.to_string());
                            input.clear();
                            *first = None;
                            *stage = PwStage::Enter;
                        }
                    }
                }
                None
            }
            WorkerMsg::TargetStarted(idx) => {
                if let Some(r) = self.running.as_mut() {
                    r.current = Some((idx, 0, 0));
                }
                None
            }
            WorkerMsg::Progress(idx, done, total) => {
                if let Some(r) = self.running.as_mut() {
                    r.current = Some((idx, done, total));
                }
                None
            }
            WorkerMsg::TargetFinished(_, report) => {
                self.reports.insert(report.target_id, report);
                None
            }
            WorkerMsg::VerifyDone(report) => {
                self.job_finished();
                let headline = report.headline();
                let mut status = (
                    headline.level,
                    format!("Verification finished: {}", headline.title),
                );
                if report.interrupted {
                    status = (
                        Level::Bad,
                        "Verification interrupted. NOT VERIFIED.".to_owned(),
                    );
                } else if let Some(session) = self.session.as_mut() {
                    let now = (self.now)();
                    let before = session.data.clone();
                    session
                        .data
                        .record_verification(&report.records(), report.overall, now);
                    self.record_failed = false;
                    if let Err(e) = session.save() {
                        session.data = before;
                        self.record_failed = true;
                        status = (
                            Level::Bad,
                            format!(
                                "{} - BUT THE RUN COULD NOT BE RECORDED IN THE STORE: {e}",
                                headline.title
                            ),
                        );
                    }
                }
                for t in report.targets {
                    self.reports.insert(t.target_id, t);
                }
                self.headline = Some(headline);
                self.set_status(status.0, status.1);
                None
            }
            WorkerMsg::Candidates(result) => {
                self.job_finished();
                match result {
                    Ok((devices, cands)) => {
                        let rows: Vec<EnrollRow> = cands
                            .into_iter()
                            .map(|c| {
                                let dev = c
                                    .kname
                                    .as_ref()
                                    .and_then(|k| devices.iter().find(|d| &d.kname == k));
                                let path = dev.map(|d| d.path.display().to_string());
                                let already = self.targets().iter().any(|t| {
                                    t.kind == c.kind
                                        && match dev {
                                            Some(d) => t
                                                .locator
                                                .resolve(&devices)
                                                .is_ok_and(|x| x.kname == d.kname),
                                            None => true,
                                        }
                                });
                                EnrollRow {
                                    path,
                                    kind: c.kind,
                                    recommended: c.recommended,
                                    reason: c.reason,
                                    suggested_name: c.suggested_name,
                                    device_desc: dev.map_or_else(
                                        || "this machine".to_owned(),
                                        BlockDevice::describe,
                                    ),
                                    already_enrolled: already,
                                }
                            })
                            .collect();
                        let checked = vec![false; rows.len()];
                        self.mode = Mode::Enroll {
                            rows,
                            checked,
                            selected: 0,
                        };
                        self.set_status(
                            Level::Good,
                            "Space selects, r selects everything recommended, Enter enrolls, Esc goes back.",
                        );
                    }
                    Err(e) => self.set_status(Level::Bad, format!("Cannot list devices: {e}")),
                }
                None
            }
            WorkerMsg::EnrollPrepared(results) => {
                self.job_finished();
                self.finish_enroll(results);
                None
            }
            WorkerMsg::AcceptPrepared(result) => {
                self.job_finished();
                match result {
                    Ok(candidate) => {
                        if candidate.diff.is_none() {
                            self.set_status(
                                Level::Good,
                                format!(
                                    "'{}' equals its baseline. Nothing to accept.",
                                    candidate.target
                                ),
                            );
                        } else {
                            self.mode = Mode::Confirm {
                                kind: ConfirmKind::Accept {
                                    candidate: Box::new(candidate),
                                },
                                input: String::new(),
                            };
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::Interrupted => {
                        self.set_status(Level::Warn, "Cancelled. Nothing was changed.");
                    }
                    Err(e) => self.set_status(
                        Level::Bad,
                        format!("Cannot measure for a new baseline: {e}"),
                    ),
                }
                None
            }
        }
    }

    fn finish_enroll(&mut self, results: Vec<(EnrollRow, Result<Prepared>)>) {
        let now = (self.now)();
        let Some(session) = self.session.as_mut() else {
            return;
        };
        let before = session.data.clone();
        let mut lines = Vec::new();
        let (mut ok, mut failed) = (0usize, 0usize);
        for (row, result) in results {
            let what = format!(
                "{} as {}",
                row.path.as_deref().unwrap_or("UEFI variables"),
                row.kind.name()
            );
            let outcome: Result<(String, Prepared)> = result.and_then(|p| {
                let name = session.data.free_name(&p.suggested_name);
                session
                    .data
                    .enroll(
                        &name,
                        p.kind,
                        p.locator.clone(),
                        &p.description,
                        p.measurement.clone(),
                        now,
                    )
                    .map(|_| (name, p))
            });
            match outcome {
                Ok((name, p)) => {
                    ok += 1;
                    lines.push(format!("ENROLLED '{name}': {what}"));
                    lines.push(format!("    {}", p.measurement.summary()));
                    lines.push(format!(
                        "    digest {}",
                        crate::util::hex(&p.measurement.digest())
                    ));
                    for u in &p.untrusted {
                        lines.push(format!("    NOT TRUSTWORTHY: {u}"));
                    }
                    for w in &p.warnings {
                        lines.push(format!("    note: {w}"));
                    }
                }
                Err(e) => {
                    failed += 1;
                    lines.push(format!("FAILED: {what}"));
                    lines.push(format!("    {e}"));
                }
            }
            lines.push(String::new());
        }
        let saved = ok == 0 || self.save_or_revert(before);
        if !saved {
            lines.insert(
                0,
                format!(
                    "THE STORE COULD NOT BE SAVED, SO NOTHING WAS ENROLLED: {}",
                    self.status
                ),
            );
            lines.insert(1, String::new());
        } else {
            self.set_status(
                if failed > 0 { Level::Bad } else { Level::Good },
                format!("{ok} enrolled, {failed} failed. Press v to verify."),
            );
        }
        self.headline = None;
        self.mode = Mode::Message {
            title: format!("Enrollment: {ok} enrolled, {failed} failed"),
            lines,
            scroll: 0,
        };
    }
}

/// Run one job. Called on a worker thread; `tx` carries the results back.
pub fn run_job(
    sys: &dyn System,
    store_path: &std::path::Path,
    job: Job,
    tx: &Sender<WorkerMsg>,
    cancel: &AtomicBool,
) {
    // A closed channel means the UI is gone; there is nobody to report to.
    let send = |m: WorkerMsg| {
        let _ = tx.send(m);
    };
    match job {
        Job::Unlock(pw) => send(WorkerMsg::Unlocked(Session::open(store_path, &pw))),
        Job::Create(pw) => send(WorkerMsg::Unlocked(Session::create(
            store_path,
            &pw,
            KdfParams::DEFAULT,
            sys.now(),
        ))),
        Job::Verify { targets, enrolled } => {
            let refs: Vec<&Target> = targets.iter().collect();
            // Progress messages are throttled so the channel is not flooded.
            let last = std::sync::Mutex::new(std::time::Instant::now());
            let tx2 = std::sync::Mutex::new(tx.clone());
            let on_event = |e: VerifyEvent<'_>| {
                let Ok(tx) = tx2.lock() else { return };
                match e {
                    VerifyEvent::Started(i) => {
                        let _ = tx.send(WorkerMsg::TargetStarted(i));
                    }
                    VerifyEvent::Progress(i, done, total) => {
                        if let Ok(mut l) = last.lock()
                            && (done >= total || l.elapsed().as_millis() >= 100)
                        {
                            *l = std::time::Instant::now();
                            let _ = tx.send(WorkerMsg::Progress(i, done, total));
                        }
                    }
                    VerifyEvent::Finished(i, report) => {
                        let _ = tx.send(WorkerMsg::TargetFinished(i, report.clone()));
                    }
                }
            };
            let report = crate::verify::verify_targets(sys, &refs, enrolled, &on_event, cancel);
            send(WorkerMsg::VerifyDone(report));
        }
        Job::ListCandidates => {
            let result = sys.list_devices().map(|devices| {
                let cands = crate::ops::candidates(&devices, sys.efivars_dir().is_some());
                (devices, cands)
            });
            send(WorkerMsg::Candidates(result));
        }
        Job::PrepareEnroll(rows) => {
            let mut out = Vec::with_capacity(rows.len());
            for row in rows {
                let result = if cancel.load(Ordering::Relaxed) {
                    Err(Error::new(ErrorKind::Interrupted, "cancelled"))
                } else {
                    crate::ops::prepare_enroll(
                        sys,
                        row.path.as_deref(),
                        row.kind,
                        &|_, _| {},
                        cancel,
                    )
                };
                out.push((row, result));
            }
            send(WorkerMsg::EnrollPrepared(out));
        }
        Job::PrepareAccept(target) => {
            send(WorkerMsg::AcceptPrepared(crate::ops::prepare_accept(
                sys,
                &target,
                &|_, _| {},
                cancel,
            )));
        }
    }
}

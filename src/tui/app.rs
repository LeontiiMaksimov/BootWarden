//! State machine of the interactive interface.
//!
//! [`App`] owns all state and has no terminal or thread dependencies: keys
//! go in through [`App::on_key`], worker results through [`App::on_msg`],
//! and both may return a [`Job`] for the caller to run in the background.
//! That keeps every transition testable without a terminal.

use crate::device::BlockDevice;
use crate::error::{Error, ErrorKind, Result};
use crate::model::{StoreData, Target};
use crate::ops::{AcceptCandidate, Candidate, Prepared, prepare_enroll};
use crate::store::{self, KdfParams, Session};
use crate::system::{Listing, System};
use crate::util::sanitize;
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
    Create(Zeroizing<String>, KdfParams),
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
    TargetFinished(TargetReport),
    VerifyDone(Report),
    Candidates(Result<CandidateList>),
    EnrollPrepared(Vec<(EnrollRow, Result<Prepared>)>),
    AcceptPrepared(Result<AcceptCandidate>),
}

/// What the enrollment screen offers.
pub struct CandidateList {
    pub devices: Vec<BlockDevice>,
    pub candidates: Vec<Candidate>,
    /// Why disks with something to enroll have no recommendation.
    pub excluded: Vec<String>,
    /// What the recommended targets leave out (see
    /// [`crate::ops::uncovered_notes`]).
    pub uncovered: Vec<String>,
}

/// One row of the enrollment screen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnrollRow {
    pub candidate: Candidate,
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
    /// A change that must be confirmed by typing a word. Full screen, the
    /// body scrolls and the prompt stays visible.
    Confirm {
        kind: ConfirmKind,
        input: String,
        scroll: usize,
    },
    /// A scrollable message that must be acknowledged.
    Message {
        title: String,
        lines: Vec<String>,
        scroll: usize,
    },
    Help {
        scroll: usize,
    },
}

/// A background job in progress.
pub struct Running {
    pub label: String,
    /// Index of the item being measured, with bytes done and total.
    pub current: Option<(usize, u64, u64)>,
    /// Target ids in the order they are being verified (verification only).
    pub order: Vec<u32>,
    /// What each index stands for, for the progress line.
    pub items: Vec<String>,
}

/// All state of the interactive interface.
pub struct App {
    pub store_path: PathBuf,
    /// Key derivation parameters for a store created here.
    pub kdf: KdfParams,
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
    /// The same, worded for the command line: printed when the interface
    /// closes, so that the verdict stays on the terminal.
    pub exit_headline: Option<Headline>,
    pub running: Option<Running>,
    pub quit: bool,
    /// Largest useful scroll offset of the view drawn last. Written by the
    /// renderer, which is the only place that knows the wrapped line count.
    pub scroll_limit: std::cell::Cell<usize>,
    quit_when_idle: bool,
    /// True if the last verification could not be recorded in the store.
    pub record_failed: bool,
    /// Draw without colours (the `NO_COLOR` convention).
    pub no_color: bool,
    cancel: Arc<AtomicBool>,
    now: Arc<dyn Fn() -> u64 + Send + Sync>,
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
            kdf: KdfParams::DEFAULT,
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
            exit_headline: None,
            running: None,
            quit: false,
            quit_when_idle: false,
            record_failed: false,
            no_color: false,
            cancel,
            now: Arc::new(move || clock.now()),
        }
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
        match self.headline.as_ref().map(|h| h.exit_code) {
            Some(EXIT_MATCH) if !self.record_failed => EXIT_MATCH,
            Some(EXIT_MISMATCH) => EXIT_MISMATCH,
            _ => EXIT_ERROR,
        }
    }

    /// What to leave on the terminal when the interface closes, in the
    /// words of the command line, with `true` for lines meant for standard
    /// error. Nothing before a store was opened.
    pub fn closing_lines(&self) -> Vec<(String, bool)> {
        let mut out = Vec::new();
        match (&self.exit_headline, &self.headline) {
            (Some(h), Some(_)) => {
                out.extend(
                    crate::cli::headline_lines(h)
                        .into_iter()
                        .map(|l| (l, false)),
                );
                if self.record_failed {
                    out.push((
                        "The result could not be recorded in the store, so this run does not \
                         count as a MATCH."
                            .to_owned(),
                        true,
                    ));
                }
            }
            // Nothing verified, or a baseline changed after the last
            // verification: say so rather than leave a stale verdict.
            _ if self.session.is_some() => {
                out.push(("RESULT: NOT VERIFIED".to_owned(), false));
                out.push((
                    "No verification result of this session still holds (nothing was verified, \
                     or a baseline changed afterwards). Run `bootwarden verify` before you boot \
                     the internal disk."
                        .to_owned(),
                    false,
                ));
            }
            _ => {}
        }
        out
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
        self.start_items(label, order, Vec::new());
    }

    fn start_items(&mut self, label: &str, order: Vec<u32>, items: Vec<String>) {
        self.running = Some(Running {
            label: label.to_owned(),
            current: None,
            order,
            items,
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
        self.start_items(
            "Verifying",
            targets.iter().map(|t| t.id).collect(),
            targets.iter().map(|t| t.name.clone()).collect(),
        );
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
            Mode::Help { .. } => {
                self.key_help(key);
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
            KeyCode::Char('u') if key.modifiers.contains(KeyModifiers::CONTROL) => {
                input.clear();
                None
            }
            // Other control and Alt combinations are not part of a password.
            KeyCode::Char(_)
                if key
                    .modifiers
                    .intersects(KeyModifiers::CONTROL | KeyModifiers::ALT) =>
            {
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
                        Some(Job::Create(pw, self.kdf))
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
                        scroll: 0,
                    };
                }
                None
            }
            KeyCode::Char('a') => self.start_accept(),
            KeyCode::Char('?') | KeyCode::Char('h') | KeyCode::F(1) => {
                self.mode = Mode::Help { scroll: 0 };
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
        self.start_items(
            "Measuring for a new baseline",
            Vec::new(),
            vec![target.name.clone()],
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
                self.set_status(Level::Good, "Nothing was enrolled.");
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
                    *c = r.candidate.recommended && !r.already_enrolled;
                }
                None
            }
            // The same set as `enroll --recommended --strict`.
            KeyCode::Char('s') => {
                for (c, r) in checked.iter_mut().zip(rows.iter()) {
                    *c = (r.candidate.recommended || r.candidate.strict) && !r.already_enrolled;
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
                        "Nothing selected. Space selects, r selects the recommended set, s the \
                         recommended set with --strict.",
                    );
                    return None;
                }
                self.mode = Mode::Dashboard;
                let items = picked
                    .iter()
                    .map(|r| format!("{} {}", r.candidate.kind.name(), r.device_desc))
                    .collect();
                self.start_items("Measuring new targets", Vec::new(), items);
                self.set_status(Level::Warn, "Measuring the selected targets...");
                Some(Job::PrepareEnroll(picked))
            }
            _ => None,
        }
    }

    fn key_confirm(&mut self, key: KeyEvent) -> Option<Job> {
        let limit = self.scroll_limit.get();
        let Mode::Confirm {
            kind,
            input,
            scroll,
        } = &mut self.mode
        else {
            return None;
        };
        let at = (*scroll).min(limit);
        match key.code {
            KeyCode::Esc => {
                self.mode = Mode::Dashboard;
                self.set_status(Level::Warn, "Cancelled. Nothing was changed.");
            }
            KeyCode::Backspace => {
                input.pop();
            }
            KeyCode::Down => *scroll = at.saturating_add(1).min(limit),
            KeyCode::Up => *scroll = at.saturating_sub(1),
            KeyCode::PageDown => *scroll = at.saturating_add(15).min(limit),
            KeyCode::PageUp => *scroll = at.saturating_sub(15),
            KeyCode::Char(c) => {
                if input.len() < 16
                    && c.is_ascii_alphabetic()
                    && !key
                        .modifiers
                        .intersects(KeyModifiers::CONTROL | KeyModifiers::ALT)
                {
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
        match kind {
            ConfirmKind::Remove { name } => {
                let done = format!("Removed '{name}'. It is no longer checked.");
                self.change_target(&name, done, |data, now| data.remove(&name, now));
                self.clamp_selection();
            }
            ConfirmKind::Accept { candidate } => {
                let AcceptCandidate {
                    target,
                    measurement,
                    ..
                } = *candidate;
                let done = format!("New baseline stored for '{target}'. Press v to verify again.");
                self.change_target(&target, done, |data, now| {
                    data.accept_baseline(&target, measurement, now)
                });
            }
        }
    }

    /// Apply a confirmed change to the target `name` and save it. The
    /// target's result from this session no longer applies. If saving fails
    /// the change is undone (see [`Self::save_or_revert`]).
    fn change_target(
        &mut self,
        name: &str,
        done: String,
        change: impl FnOnce(&mut StoreData, u64) -> Result<()>,
    ) {
        let now = (self.now)();
        let Some(session) = self.session.as_mut() else {
            return;
        };
        let before = session.data.clone();
        let id = session.data.find(name).map(|t| t.id);
        if let Err(e) = change(&mut session.data, now) {
            self.set_status(Level::Bad, e.to_string());
            return;
        }
        if let Some(id) = id {
            self.reports.remove(&id);
        }
        self.headline = None;
        if self.save_or_revert(before) {
            self.set_status(Level::Warn, done);
        }
    }

    fn key_help(&mut self, key: KeyEvent) {
        let limit = self.scroll_limit.get();
        let Mode::Help { scroll } = &mut self.mode else {
            return;
        };
        let at = (*scroll).min(limit);
        match key.code {
            KeyCode::Down | KeyCode::Char('j') => *scroll = at.saturating_add(1).min(limit),
            KeyCode::Up | KeyCode::Char('k') => *scroll = at.saturating_sub(1),
            KeyCode::PageDown | KeyCode::Char(' ') => *scroll = at.saturating_add(15).min(limit),
            KeyCode::PageUp => *scroll = at.saturating_sub(15),
            KeyCode::Home => *scroll = 0,
            KeyCode::End => *scroll = limit,
            // Any other key closes the help.
            _ => self.mode = Mode::Dashboard,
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
            WorkerMsg::TargetStarted(idx) => self.set_current(idx, 0, 0),
            WorkerMsg::Progress(idx, done, total) => self.set_current(idx, done, total),
            WorkerMsg::TargetFinished(report) => {
                self.reports.insert(report.target_id, report);
            }
            WorkerMsg::Unlocked(result) => {
                self.job_finished();
                return self.unlocked(result);
            }
            WorkerMsg::VerifyDone(report) => {
                self.job_finished();
                self.verify_done(report);
            }
            WorkerMsg::Candidates(result) => {
                self.job_finished();
                self.show_candidates(result);
            }
            WorkerMsg::EnrollPrepared(results) => {
                self.job_finished();
                self.finish_enroll(results);
            }
            WorkerMsg::AcceptPrepared(result) => {
                self.job_finished();
                self.review_accept(result);
            }
        }
        None
    }

    fn set_current(&mut self, idx: usize, done: u64, total: u64) {
        if let Some(r) = self.running.as_mut() {
            r.current = Some((idx, done, total));
        }
    }

    /// A store was opened or created. Verifies right away if there is
    /// something to verify.
    fn unlocked(&mut self, result: Result<Session>) -> Option<Job> {
        let session = match result {
            Ok(session) => session,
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
                return None;
            }
        };
        let was_creating = matches!(self.mode, Mode::Unlock { creating: true, .. });
        self.session = Some(session);
        self.mode = Mode::Dashboard;
        if self.quit {
            // Ctrl-C while the key was derived: do not start verifying.
            return None;
        }
        if was_creating {
            self.set_status(Level::Warn, "NEW store created. Press e to enroll targets.");
            return None;
        }
        if self.targets().is_empty() {
            self.set_status(Level::Warn, "No targets enrolled. Press e to enroll.");
            return None;
        }
        self.start_verify()
    }

    /// Show a finished verification and record it in the store.
    fn verify_done(&mut self, report: Report) {
        let headline = report.headline_for(crate::verify::Interface::Tui);
        let report_cli_headline = report.headline();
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
            report.record_into(&mut session.data, now);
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
        // Put the first target that needs attention under the cursor, so
        // that it is on screen however small the terminal.
        if let Some(i) = report
            .targets
            .iter()
            .find(|t| !matches!(t.verdict, crate::verify::Verdict::Match))
            .and_then(|t| self.targets().iter().position(|x| x.id == t.target_id))
        {
            self.selected = i;
        }
        for t in report.targets {
            self.reports.insert(t.target_id, t);
        }
        self.headline = Some(headline);
        self.exit_headline = Some(report_cli_headline);
        self.set_status(status.0, status.1);
    }

    /// Open the enrollment screen with what could be enrolled. On a store
    /// without targets the recommended rows are selected already.
    fn show_candidates(&mut self, result: Result<CandidateList>) {
        let CandidateList {
            devices,
            candidates,
            excluded,
            uncovered,
        } = match result {
            Ok(found) => found,
            Err(e) => {
                self.set_status(Level::Bad, format!("Cannot list devices: {e}"));
                return;
            }
        };
        let rows: Vec<EnrollRow> = candidates
            .into_iter()
            .map(|candidate| {
                let dev = candidate.device(&devices);
                let already_enrolled =
                    crate::ops::enrolled_as(self.targets(), &devices, dev, candidate.kind)
                        .is_some();
                EnrollRow {
                    device_desc: dev
                        .map_or_else(|| "this machine".to_owned(), BlockDevice::describe),
                    already_enrolled,
                    candidate,
                }
            })
            .collect();
        let first_run = self.targets().is_empty();
        let checked: Vec<bool> = rows
            .iter()
            .map(|r| first_run && r.candidate.recommended && !r.already_enrolled)
            .collect();
        let mut status = if checked.iter().any(|c| *c) {
            "The recommended targets (*) are selected. Check that they are on the internal disk, \
             then press Enter to enroll them."
                .to_owned()
        } else {
            "Space selects a row, r selects everything recommended (*), Enter enrolls.".to_owned()
        };
        if rows.iter().any(|r| r.candidate.strict) {
            status.push_str(
                " s also selects the raw targets marked + (--strict): every byte of /boot and the \
                 ESP, for an installed system that mounts them read-only (README: \"Harden the \
                 installed system\").",
            );
        }
        if !excluded.is_empty() {
            status.push_str(&format!(" Not recommended: {}.", excluded.join("; ")));
        }
        if !uncovered.is_empty() {
            status.push_str(&format!(" Not covered: {}.", uncovered.join("; ")));
        }
        self.mode = Mode::Enroll {
            rows,
            checked,
            selected: 0,
        };
        self.set_status(Level::Good, status);
    }

    /// Ask for confirmation of a measured new baseline, if it differs.
    fn review_accept(&mut self, result: Result<AcceptCandidate>) {
        match result {
            Ok(candidate) if candidate.diff.is_none() => self.set_status(
                Level::Good,
                format!(
                    "'{}' equals its baseline. Nothing to accept.",
                    candidate.target
                ),
            ),
            Ok(candidate) => {
                self.mode = Mode::Confirm {
                    kind: ConfirmKind::Accept {
                        candidate: Box::new(candidate),
                    },
                    input: String::new(),
                    scroll: 0,
                };
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => {
                self.set_status(Level::Warn, "Cancelled. Nothing was changed.");
            }
            Err(e) => self.set_status(
                Level::Bad,
                format!("Cannot measure for a new baseline: {e}"),
            ),
        }
    }

    fn finish_enroll(&mut self, results: Vec<(EnrollRow, Result<Prepared>)>) {
        let now = (self.now)();
        let Some(session) = self.session.as_mut() else {
            return;
        };
        let before = session.data.clone();
        let mut lines = Vec::new();
        let mut notes = Vec::new();
        let (mut ok, mut failed) = (0usize, 0usize);
        let mut strict_names = Vec::new();
        for (row, result) in results {
            match result.and_then(|p| p.enroll_into(&mut session.data, None, now)) {
                Ok(report) => {
                    ok += 1;
                    if row.candidate.strict {
                        strict_names.push(report.name.clone());
                    }
                    lines.extend(report.lines);
                    crate::ops::push_distinct(&mut notes, report.notes);
                }
                Err(e) => {
                    failed += 1;
                    lines.push(format!(
                        "FAILED: {} on {}",
                        row.candidate.kind.name(),
                        row.device_desc
                    ));
                    lines.push(format!("    {e}"));
                }
            }
            lines.push(String::new());
        }
        if !strict_names.is_empty() {
            // The strict summary says what these notes say.
            let covered = [
                format!("note: {}", crate::ops::FILE_MODE_NOTE),
                format!("note: {}", crate::ops::RAW_FS_NOTE),
            ];
            notes.retain(|n| !covered.contains(n));
            notes.extend(crate::ops::strict_summary(&strict_names));
        }
        lines.extend(notes);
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

/// Measure one selected candidate of the enrollment screen.
fn prepare_row(
    sys: &dyn System,
    listing: &Listing,
    candidate: &Candidate,
    progress: &(dyn Fn(u64, u64) + Sync),
    cancel: &AtomicBool,
) -> Result<Prepared> {
    if cancel.load(Ordering::Relaxed) {
        return Err(Error::new(ErrorKind::Interrupted, "cancelled"));
    }
    let dev = match &candidate.kname {
        None => None,
        Some(kname) => Some(candidate.device(&listing.devices).ok_or_else(|| {
            Error::new(
                ErrorKind::NotFound,
                format!("{} is no longer present", sanitize(kname)),
            )
        })?),
    };
    prepare_enroll(sys, listing, dev, candidate.kind, progress, cancel)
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
        Job::Create(pw, kdf) => send(WorkerMsg::Unlocked(Session::create(
            store_path,
            &pw,
            kdf,
            sys.now(),
        ))),
        Job::Verify { targets, enrolled } => {
            let refs: Vec<&Target> = targets.iter().collect();
            let throttle = crate::util::Throttle::new();
            let on_event = |e: VerifyEvent<'_>| match e {
                VerifyEvent::Started(i) => send(WorkerMsg::TargetStarted(i)),
                VerifyEvent::Progress(i, done, total) => {
                    if throttle.ready(done, total) {
                        send(WorkerMsg::Progress(i, done, total));
                    }
                }
                VerifyEvent::Finished(_, report) => {
                    send(WorkerMsg::TargetFinished(report.clone()));
                }
            };
            let report = crate::verify::verify_targets(sys, &refs, enrolled, &on_event, cancel);
            send(WorkerMsg::VerifyDone(report));
        }
        Job::ListCandidates => {
            let result = Listing::take(sys).map(|listing| {
                let candidates = crate::ops::candidates(
                    &listing.devices,
                    &listing.mounts,
                    sys.efivars_dir().is_some(),
                );
                let excluded = listing
                    .devices
                    .iter()
                    .filter(|top| top.is_top_level())
                    .filter(|top| {
                        let subtree = crate::device::subtree_of(&listing.devices, top);
                        candidates.iter().any(|c| {
                            c.device(&listing.devices)
                                .is_some_and(|d| subtree.iter().any(|s| s.kname == d.kname))
                        })
                    })
                    .filter_map(|top| {
                        crate::ops::not_recommended_because(&listing.devices, &listing.mounts, top)
                            .map(|why| format!("{}: {why}", top.path.display()))
                    })
                    .collect();
                let uncovered = listing
                    .devices
                    .iter()
                    .filter(|top| top.is_top_level())
                    .flat_map(|top| crate::ops::uncovered_notes(&listing.devices, top))
                    .collect();
                CandidateList {
                    devices: listing.devices,
                    candidates,
                    excluded,
                    uncovered,
                }
            });
            send(WorkerMsg::Candidates(result));
        }
        Job::PrepareEnroll(rows) => {
            // One listing for all rows; each device is looked up in it.
            let listing = Listing::take(sys);
            let throttle = crate::util::Throttle::new();
            let results = rows
                .into_iter()
                .enumerate()
                .map(|(i, row)| {
                    send(WorkerMsg::TargetStarted(i));
                    let progress = |done: u64, total: u64| {
                        if throttle.ready(done, total) {
                            send(WorkerMsg::Progress(i, done, total));
                        }
                    };
                    let result = match &listing {
                        Ok(listing) => prepare_row(sys, listing, &row.candidate, &progress, cancel),
                        Err(e) => Err(Error::new(e.kind(), format!("cannot list devices: {e}"))),
                    };
                    (row, result)
                })
                .collect();
            send(WorkerMsg::EnrollPrepared(results));
        }
        Job::PrepareAccept(target) => {
            let throttle = crate::util::Throttle::new();
            send(WorkerMsg::TargetStarted(0));
            let progress = |done: u64, total: u64| {
                if throttle.ready(done, total) {
                    send(WorkerMsg::Progress(0, done, total));
                }
            };
            send(WorkerMsg::AcceptPrepared(crate::ops::prepare_accept(
                sys, &target, &progress, cancel,
            )));
        }
    }
}

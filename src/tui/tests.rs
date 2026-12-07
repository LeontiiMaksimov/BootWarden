//! Tests of the interactive interface without a real terminal: the state
//! machine is driven with synthetic keys, background jobs are run inline,
//! and screens are rendered into ratatui's in-memory backend.

use super::app::{App, EnrollRow, Job, Mode, PwStage, WorkerMsg, run_job};
use super::ui;
use crate::model::{Measurement, TargetKind};
use crate::store::{Session, StoreState};
use crate::system::System;
use crate::testutil::{FakeMachine, fake_machine};
use crate::verify::Level;
use ratatui::Terminal;
use ratatui::backend::TestBackend;
use ratatui::crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;

struct Rig {
    m: FakeMachine,
    app: App,
    cancel: Arc<AtomicBool>,
    store: PathBuf,
}

fn key(code: KeyCode) -> KeyEvent {
    KeyEvent::new(code, KeyModifiers::NONE)
}

fn ch(c: char) -> KeyEvent {
    key(KeyCode::Char(c))
}

impl Rig {
    fn new(tag: &str) -> Self {
        let m = fake_machine(tag);
        let store = m.tmp.path().join("bw.store");
        let cancel = Arc::new(AtomicBool::new(false));
        let sys: Arc<dyn System> = m.sys.clone();
        let app = App::new(
            store.clone(),
            StoreState::Missing {
                backup_exists: false,
            },
            vec![],
            Arc::clone(&cancel),
            &sys,
        );
        Self {
            m,
            app,
            cancel,
            store,
        }
    }

    /// A rig whose store is already created and unlocked.
    fn unlocked(tag: &str) -> Self {
        let mut r = Self::new(tag);
        let session = Session::create_for_tests(&r.store, "pw").unwrap();
        let job = r.app.on_msg(WorkerMsg::Unlocked(Ok(session)));
        assert!(job.is_none());
        assert!(matches!(r.app.mode, Mode::Dashboard));
        r
    }

    /// Run a job inline and feed its results (and any follow-up jobs) back.
    fn pump(&mut self, job: Option<Job>) {
        let mut next = job;
        while let Some(job) = next.take() {
            let (tx, rx) = mpsc::channel();
            run_job(self.m.sys.as_ref(), &self.store, job, &tx, &self.cancel);
            drop(tx);
            for msg in rx {
                if let Some(j) = self.app.on_msg(msg) {
                    next = Some(j);
                }
            }
        }
    }

    fn press(&mut self, k: KeyEvent) {
        let job = self.app.on_key(k);
        self.pump(job);
    }

    fn type_str(&mut self, s: &str) {
        for c in s.chars() {
            self.press(ch(c));
        }
    }

    fn screen(&self, w: u16, h: u16) -> String {
        let mut term = Terminal::new(TestBackend::new(w, h)).unwrap();
        term.draw(|f| ui::draw(f, &self.app)).unwrap();
        let buf = term.backend().buffer().clone();
        let mut out = String::new();
        for y in 0..buf.area.height {
            for x in 0..buf.area.width {
                out.push_str(buf[(x, y)].symbol());
            }
            out.push('\n');
        }
        out
    }

    /// Enroll everything recommended through the enrollment screen.
    fn enroll_recommended(&mut self) {
        self.press(ch('e'));
        assert!(matches!(self.app.mode, Mode::Enroll { .. }));
        self.press(ch('r'));
        self.press(key(KeyCode::Enter));
        assert!(
            matches!(self.app.mode, Mode::Message { .. }),
            "enrollment result expected"
        );
        self.press(key(KeyCode::Enter));
        assert!(matches!(self.app.mode, Mode::Dashboard));
    }

    fn baseline(&self, name: &str) -> Measurement {
        self.app
            .session
            .as_ref()
            .unwrap()
            .data
            .find(name)
            .unwrap()
            .baseline
            .clone()
    }
}

const SIZES: [(u16, u16); 9] = [
    (0, 0),
    (1, 1),
    (5, 2),
    (29, 7),
    (30, 8),
    (40, 10),
    (80, 24),
    (132, 43),
    (250, 70),
];

fn render_all_sizes(r: &Rig) {
    for (w, h) in SIZES {
        let _ = r.screen(w, h);
    }
}

#[test]
fn every_screen_renders_at_every_size_without_panicking() {
    // Unlock (create) screen, with typed input and an error.
    let mut r = Rig::new("tui-sizes-unlock");
    render_all_sizes(&r);
    r.type_str("abc");
    r.press(key(KeyCode::Enter));
    render_all_sizes(&r);

    // Dashboard: empty, populated, verified, mismatched.
    let mut r = Rig::unlocked("tui-sizes");
    render_all_sizes(&r);
    r.press(ch('?'));
    render_all_sizes(&r);
    r.press(ch('x'));
    r.press(ch('e'));
    render_all_sizes(&r);
    r.press(key(KeyCode::Esc));
    r.enroll_recommended();
    render_all_sizes(&r);
    r.press(ch('v'));
    render_all_sizes(&r);
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    render_all_sizes(&r);
    // Detail of each target, scrolled far past the end.
    for _ in 0..r.app.targets().len() {
        r.press(key(KeyCode::Enter));
        render_all_sizes(&r);
        for _ in 0..50 {
            r.press(key(KeyCode::PageDown));
        }
        render_all_sizes(&r);
        r.press(key(KeyCode::Esc));
        r.press(key(KeyCode::Down));
    }
    // Confirm dialogs.
    r.press(ch('d'));
    render_all_sizes(&r);
    r.press(key(KeyCode::Esc));
    r.app.selected = r
        .app
        .targets()
        .iter()
        .position(|t| t.name == "boot")
        .unwrap();
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    render_all_sizes(&r);
}

#[test]
fn empty_lists_never_panic() {
    let mut r = Rig::unlocked("tui-empty");
    for code in [
        KeyCode::Up,
        KeyCode::Down,
        KeyCode::Char('j'),
        KeyCode::Char('k'),
        KeyCode::Enter,
        KeyCode::Char('d'),
        KeyCode::Char('a'),
        KeyCode::Char('v'),
        KeyCode::Right,
    ] {
        r.press(key(code));
        assert!(matches!(r.app.mode, Mode::Dashboard), "{code:?}");
    }
    assert!(r.app.status.contains("No targets"));

    // An enrollment screen with no rows.
    r.m.sys.devices.lock().unwrap().clear();
    r.press(ch('e'));
    let Mode::Enroll { rows, .. } = &r.app.mode else {
        panic!("expected enroll screen");
    };
    assert!(rows.is_empty());
    for code in [
        KeyCode::Up,
        KeyCode::Down,
        KeyCode::Char(' '),
        KeyCode::Char('r'),
        KeyCode::Enter,
    ] {
        r.press(key(code));
    }
    render_all_sizes(&r);
    assert!(r.screen(80, 24).contains("No devices found"));
    r.press(key(KeyCode::Esc));
    assert!(matches!(r.app.mode, Mode::Dashboard));
}

#[test]
fn creating_a_store_needs_a_strong_password_typed_twice() {
    let mut r = Rig::new("tui-create");
    let screen = r.screen(100, 30);
    assert!(screen.contains("NO STORE FOUND"));
    assert!(screen.contains("NEW, EMPTY STORE WILL BE CREATED"));

    // Too weak: rejected, still at the first stage.
    r.type_str("short");
    assert!(r.app.on_key(key(KeyCode::Enter)).is_none());
    let Mode::Unlock { stage, error, .. } = &r.app.mode else {
        panic!()
    };
    assert_eq!(*stage, PwStage::Enter);
    assert!(error.as_ref().unwrap().contains("too short"));

    // Mismatch between the two entries: back to the start, nothing created.
    r.type_str("correct horse battery");
    assert!(r.app.on_key(key(KeyCode::Enter)).is_none());
    assert!(matches!(
        &r.app.mode,
        Mode::Unlock {
            stage: PwStage::Repeat,
            ..
        }
    ));
    assert!(r.screen(100, 30).contains("Repeat new password"));
    r.type_str("correct horse battery!");
    assert!(r.app.on_key(key(KeyCode::Enter)).is_none());
    let Mode::Unlock { stage, error, .. } = &r.app.mode else {
        panic!()
    };
    assert_eq!(*stage, PwStage::Enter);
    assert!(error.as_ref().unwrap().contains("differ"));
    assert!(!r.store.exists());

    // Matching entries produce the create job.
    r.type_str("correct horse battery");
    r.press(key(KeyCode::Enter));
    r.type_str("correct horse battery");
    // The cheapest parameters a store may be created with keep this fast.
    let kdf = crate::store::KdfParams {
        m_cost_kib: crate::store::KdfParams::MIN_M_COST_KIB,
        t_cost: crate::store::KdfParams::MIN_T_COST,
        p_cost: 1,
    };
    r.app.kdf = kdf;
    r.press(key(KeyCode::Enter));
    // The password is never drawn.
    assert!(!r.screen(100, 30).contains("correct horse"));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert!(r.app.status.contains("NEW store created"));
    assert_eq!(r.app.session.as_ref().unwrap().kdf(), kdf);
    drop(r.app.session.take());
    let reopened = Session::open(&r.store, "correct horse battery").unwrap();
    assert!(reopened.data.targets.is_empty());
}

#[test]
fn password_is_masked_and_editable() {
    let mut r = Rig::new("tui-mask");
    r.type_str("hunter2");
    r.press(key(KeyCode::Backspace));
    let screen = r.screen(100, 30);
    assert!(!screen.contains("hunter"));
    // Neither the password nor its length is shown.
    assert!(!screen.contains('*'));
    assert!(screen.contains("(typed, hidden)"));
    let Mode::Unlock { input, .. } = &r.app.mode else {
        panic!()
    };
    assert_eq!(input.as_str(), "hunter");
}

#[test]
fn wrong_password_keeps_the_unlock_screen_and_says_why() {
    let m = fake_machine("tui-wrongpw");
    let store = m.tmp.path().join("bw.store");
    drop(Session::create_for_tests(&store, "right").unwrap());
    let before = fs::read(&store).unwrap();
    let cancel = Arc::new(AtomicBool::new(false));
    let sys: Arc<dyn System> = m.sys.clone();
    let app = App::new(
        store.clone(),
        StoreState::Present,
        vec![],
        Arc::clone(&cancel),
        &sys,
    );
    let mut r = Rig {
        m,
        app,
        cancel,
        store,
    };
    assert!(r.screen(100, 30).contains("Enter the store password"));
    r.type_str("wrong");
    r.press(key(KeyCode::Enter));
    assert!(matches!(r.app.mode, Mode::Unlock { .. }));
    assert!(r.app.session.is_none());
    let screen = r.screen(120, 30);
    assert!(screen.contains("wrong password, or the store file has been modified"));
    assert_eq!(
        fs::read(&r.store).unwrap(),
        before,
        "store must not be touched"
    );
    // The right password then works.
    r.type_str("right");
    r.press(key(KeyCode::Enter));
    assert!(matches!(r.app.mode, Mode::Dashboard));
}

#[test]
fn enroll_verify_tamper_accept_flow() {
    let mut r = Rig::unlocked("tui-flow");
    r.enroll_recommended();
    let names: Vec<String> = r.app.targets().iter().map(|t| t.name.clone()).collect();
    assert_eq!(names, ["disk-head", "backup-gpt", "bios-boot", "boot"]);
    assert!(r.screen(120, 30).contains("NOT VERIFIED YET"));

    // Clean machine: match.
    r.press(ch('v'));
    assert_eq!(r.app.headline.as_ref().unwrap().level, Level::Good);
    let screen = r.screen(140, 30);
    assert!(screen.contains("MATCH"));
    assert!(screen.contains("All 4 targets were measured completely"));
    assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, 1);

    // Tamper with the initramfs and the gap.
    fs::write(r.m.boot.join("initramfs.img"), b"initramfs v1 + implant").unwrap();
    let mut img = fs::read(&r.m.disk).unwrap();
    img[100 * 512] ^= 1;
    fs::write(&r.m.disk, &img).unwrap();
    let boot_before = r.baseline("boot");
    let head_before = r.baseline("disk-head");

    // The mismatch is reported on every run and never becomes the baseline.
    for run in 2..=4u64 {
        r.press(ch('v'));
        let h = r.app.headline.as_ref().unwrap();
        assert_eq!(h.title, "MISMATCH");
        assert_eq!(h.level, Level::Bad);
        assert_eq!(r.app.exit_code(), crate::verify::EXIT_MISMATCH);
        assert!(
            r.screen(140, 30)
                .contains("Do NOT type your disk passphrase")
        );
        assert_eq!(r.baseline("boot"), boot_before);
        assert_eq!(r.baseline("disk-head"), head_before);
        assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, run);
    }

    // Drill down: the changed file is named.
    r.app.selected = 3;
    r.press(key(KeyCode::Enter));
    let detail = r.screen(160, 40);
    assert!(detail.contains("MISMATCH"));
    assert!(detail.contains("initramfs.img"));
    assert!(detail.contains("content changed"));
    r.press(key(KeyCode::Esc));

    // Accept needs the exact word.
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    let confirm = r.screen(160, 40);
    assert!(confirm.contains("NEW BASELINE"));
    assert!(confirm.contains("initramfs.img"));
    r.press(key(KeyCode::Enter));
    assert!(
        matches!(r.app.mode, Mode::Confirm { .. }),
        "empty input must not confirm"
    );
    r.type_str("yes");
    r.press(key(KeyCode::Enter));
    assert!(
        matches!(r.app.mode, Mode::Confirm { .. }),
        "wrong word must not confirm"
    );
    assert_eq!(r.baseline("boot"), boot_before);
    r.press(key(KeyCode::Esc));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert_eq!(r.baseline("boot"), boot_before, "Esc must not accept");

    r.press(ch('a'));
    r.type_str("accept");
    r.press(key(KeyCode::Enter));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert_ne!(r.baseline("boot"), boot_before);
    // Only the selected target was re-baselined.
    assert_eq!(r.baseline("disk-head"), head_before);

    r.press(ch('v'));
    assert_eq!(r.app.headline.as_ref().unwrap().title, "MISMATCH");
    let screen = r.screen(160, 30);
    assert!(screen.contains("1 of 4 targets differ"));

    // The changes are persisted: reopen the store from disk.
    let (rev, count) = {
        let d = &r.app.session.as_ref().unwrap().data;
        (d.find("boot").unwrap().baseline_revision, d.verify_count)
    };
    assert_eq!(rev, 2);
    r.app.session = None;
    let reopened = Session::open(&r.store, "pw").unwrap();
    assert_eq!(reopened.data.find("boot").unwrap().baseline_revision, 2);
    assert_eq!(reopened.data.verify_count, count);
}

#[test]
fn accepting_an_unchanged_target_does_nothing() {
    let mut r = Rig::unlocked("tui-accept-same");
    r.enroll_recommended();
    let before = r.baseline("boot");
    r.app.selected = 3;
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert!(r.app.status.contains("Nothing to accept"));
    assert_eq!(r.baseline("boot"), before);
}

#[test]
fn accept_fails_closed_when_the_device_is_gone() {
    let mut r = Rig::unlocked("tui-accept-gone");
    r.enroll_recommended();
    let before = r.baseline("boot");
    r.m.sys
        .devices
        .lock()
        .unwrap()
        .retain(|d| d.kname != "sda2");
    r.app.selected = 3;
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert_eq!(r.app.status_level, Level::Bad);
    assert_eq!(r.baseline("boot"), before);
}

#[test]
fn remove_needs_confirmation() {
    let mut r = Rig::unlocked("tui-remove");
    r.enroll_recommended();
    r.app.selected = 0;
    r.press(ch('d'));
    r.type_str("remov");
    r.press(key(KeyCode::Enter));
    assert_eq!(r.app.targets().len(), 4);
    r.press(key(KeyCode::Esc));
    assert_eq!(r.app.targets().len(), 4);
    r.press(ch('d'));
    r.type_str("REMOVE");
    r.press(key(KeyCode::Enter));
    assert_eq!(r.app.targets().len(), 3);
    assert!(!r.app.targets().iter().any(|t| t.name == "disk-head"));
    // Removing the last row keeps the selection valid.
    r.app.selected = 2;
    r.press(ch('d'));
    r.type_str("REMOVE");
    r.press(key(KeyCode::Enter));
    assert_eq!(r.app.selected, 1);
}

#[test]
fn enrollment_reports_failures_and_marks_enrolled_rows() {
    let mut r = Rig::unlocked("tui-enroll-fail");
    // The boot "filesystem" cannot be mounted.
    fs::remove_dir_all(&r.m.boot).unwrap();
    r.press(ch('e'));
    r.press(ch('r'));
    r.press(key(KeyCode::Enter));
    let Mode::Message { title, lines, .. } = &r.app.mode else {
        panic!("expected message");
    };
    assert_eq!(title, "Enrollment: 3 enrolled, 1 failed");
    assert!(lines.iter().any(|l| l.starts_with("FAILED")));
    assert_eq!(r.app.status_level, Level::Bad);
    r.press(key(KeyCode::Enter));
    assert_eq!(r.app.targets().len(), 3);

    // Already enrolled rows cannot be selected again.
    r.press(ch('e'));
    let Mode::Enroll { rows, .. } = &r.app.mode else {
        panic!()
    };
    let enrolled: Vec<&EnrollRow> = rows.iter().filter(|r| r.already_enrolled).collect();
    assert_eq!(enrolled.len(), 3);
    assert!(
        enrolled
            .iter()
            .any(|r| r.candidate.kind == TargetKind::DiskHead)
    );
    r.press(ch('r'));
    let Mode::Enroll { rows, checked, .. } = &r.app.mode else {
        panic!()
    };
    for (row, c) in rows.iter().zip(checked) {
        assert!(!(row.already_enrolled && *c));
    }
    // Enter with nothing selected stays on the screen.
    r.press(ch('r'));
    let Mode::Enroll { checked, .. } = &mut r.app.mode else {
        panic!()
    };
    checked.iter_mut().for_each(|c| *c = false);
    r.press(key(KeyCode::Enter));
    assert!(matches!(r.app.mode, Mode::Enroll { .. }));
}

#[test]
fn ctrl_c_quits_from_every_screen() {
    let ctrl_c = KeyEvent::new(KeyCode::Char('c'), KeyModifiers::CONTROL);
    let mut r = Rig::new("tui-ctrlc-unlock");
    r.press(ctrl_c);
    assert!(r.app.quit);

    for setup in [
        &[][..],
        &[ch('?')][..],
        &[ch('e')][..],
        &[key(KeyCode::Enter)][..],
        &[ch('d')][..],
    ] {
        let mut r = Rig::unlocked("tui-ctrlc");
        r.enroll_recommended();
        for k in setup {
            r.press(*k);
        }
        r.press(ctrl_c);
        assert!(r.app.quit);
    }
}

#[test]
fn quitting_during_a_job_cancels_it_first() {
    let mut r = Rig::unlocked("tui-quit-running");
    r.enroll_recommended();
    // Start a verification but do not run it yet.
    let job = r.app.on_key(ch('v'));
    assert!(r.app.running.is_some());
    // Keys other than Esc/q are ignored while running.
    assert!(r.app.on_key(ch('e')).is_none());
    assert!(r.app.on_key(ch('a')).is_none());
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert!(r.app.on_key(ch('q')).is_none());
    assert!(!r.app.quit, "must wait for the job to stop");
    assert!(r.cancel.load(Ordering::Relaxed));
    // The cancelled job comes back interrupted; nothing is recorded.
    r.pump(job);
    assert!(r.app.quit);
    assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, 0);
    assert_eq!(r.app.headline.as_ref().unwrap().title, "NOT VERIFIED");
}

#[test]
fn escape_cancels_a_job_without_quitting_and_later_jobs_still_run() {
    let mut r = Rig::unlocked("tui-esc-running");
    r.enroll_recommended();
    let job = r.app.on_key(ch('v'));
    r.app.on_key(key(KeyCode::Esc));
    r.pump(job);
    assert!(!r.app.quit);
    assert_eq!(r.app.status_level, Level::Bad);
    assert!(r.app.status.contains("NOT VERIFIED"));
    assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, 0);
    // The cancel flag was reset: the next run completes.
    r.press(ch('v'));
    assert_eq!(r.app.headline.as_ref().unwrap().level, Level::Good);
    assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, 1);
}

#[test]
fn unlocking_a_store_with_targets_verifies_immediately() {
    let mut r = Rig::unlocked("tui-autoverify");
    r.enroll_recommended();
    r.app.session = None;
    let cancel = Arc::new(AtomicBool::new(false));
    let sys: Arc<dyn System> = r.m.sys.clone();
    r.app = App::new(
        r.store.clone(),
        StoreState::Present,
        vec![],
        Arc::clone(&cancel),
        &sys,
    );
    r.cancel = cancel;
    r.type_str("pw");
    r.press(key(KeyCode::Enter));
    assert!(matches!(r.app.mode, Mode::Dashboard));
    assert_eq!(r.app.headline.as_ref().unwrap().title, "MATCH");
    let screen = r.screen(140, 30);
    assert!(screen.contains("Verification counter: 1"));
}

#[test]
fn failure_to_save_after_verifying_is_loud() {
    let mut r = Rig::unlocked("tui-save-fail");
    r.enroll_recommended();
    crate::store::FAIL_AT.with(|f| f.set(Some("before-rename")));
    r.press(ch('v'));
    crate::store::FAIL_AT.with(|f| f.set(None));
    assert_eq!(r.app.status_level, Level::Bad);
    assert!(r.app.status.contains("COULD NOT BE RECORDED"));
}

/// What the store file holds, read without taking the session's lock.
fn stored_data(path: &std::path::Path) -> crate::model::StoreData {
    let (_, _, plain) = crate::store::unseal(b"pw", &fs::read(path).unwrap()).unwrap();
    crate::model::StoreData::decode(&plain).unwrap()
}

#[test]
fn an_unrecorded_match_does_not_exit_zero() {
    let mut r = Rig::unlocked("tui-save-fail-exit");
    r.enroll_recommended();
    r.press(ch('v'));
    assert_eq!(r.app.exit_code(), crate::verify::EXIT_MATCH);
    let count = r.app.session.as_ref().unwrap().data.verify_count;
    crate::store::FAIL_AT.with(|f| f.set(Some("before-rename")));
    r.press(ch('v'));
    crate::store::FAIL_AT.with(|f| f.set(None));
    // The command line exits 3 when a match cannot be recorded; so does the
    // interactive interface. The unsaved counter is not kept in memory.
    assert_eq!(r.app.headline.as_ref().unwrap().level, Level::Good);
    assert_eq!(r.app.exit_code(), crate::verify::EXIT_ERROR);
    assert_eq!(r.app.session.as_ref().unwrap().data.verify_count, count);
    // A later run that is recorded clears the failure.
    r.press(ch('v'));
    assert_eq!(r.app.exit_code(), crate::verify::EXIT_MATCH);
    assert_eq!(stored_data(&r.store).verify_count, count + 1);
}

#[test]
fn changes_that_could_not_be_saved_are_not_kept_in_the_session() {
    let mut r = Rig::unlocked("tui-save-fail-revert");
    r.enroll_recommended();
    let store = r.store.clone();
    let on_disk = || stored_data(&store);

    // Accept: the user confirms a new baseline, but saving fails.
    fs::write(r.m.boot.join("vmlinuz"), b"kernel v2").unwrap();
    let old = r.baseline("boot");
    r.app.selected = 3;
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    r.type_str("ACCEPT");
    crate::store::FAIL_AT.with(|f| f.set(Some("before-rename")));
    r.press(key(KeyCode::Enter));
    crate::store::FAIL_AT.with(|f| f.set(None));
    assert_eq!(r.app.status_level, Level::Bad);
    assert!(r.app.status.contains("COULD NOT SAVE"));
    // Neither the session nor a later save holds the unsaved baseline: the
    // next verification is still a mismatch and is recorded as one.
    assert_eq!(r.baseline("boot"), old);
    r.press(ch('v'));
    assert_eq!(r.app.headline.as_ref().unwrap().title, "MISMATCH");
    assert_eq!(on_disk().find("boot").unwrap().baseline, old);
    fs::write(r.m.boot.join("vmlinuz"), b"kernel v1").unwrap();

    // Remove: same.
    let targets = r.app.targets().len();
    r.app.selected = 0;
    r.press(ch('d'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    r.type_str("REMOVE");
    crate::store::FAIL_AT.with(|f| f.set(Some("before-rename")));
    r.press(key(KeyCode::Enter));
    crate::store::FAIL_AT.with(|f| f.set(None));
    assert!(r.app.status.contains("COULD NOT SAVE"));
    assert_eq!(r.app.targets().len(), targets);
    assert_eq!(on_disk().targets.len(), targets);

    // Enroll: same.
    let mut r = Rig::unlocked("tui-save-fail-enroll");
    crate::store::FAIL_AT.with(|f| f.set(Some("before-rename")));
    r.press(ch('e'));
    r.press(ch('r'));
    r.press(key(KeyCode::Enter));
    crate::store::FAIL_AT.with(|f| f.set(None));
    let Mode::Message { lines, .. } = &r.app.mode else {
        panic!("enrollment result expected");
    };
    assert!(lines[0].contains("NOTHING WAS ENROLLED"));
    assert!(r.app.targets().is_empty());
    r.press(key(KeyCode::Enter));
    r.press(ch('v'));
    assert!(stored_data(&r.store).targets.is_empty());
}

#[test]
fn hostile_file_names_do_not_reach_the_screen_raw() {
    use std::os::unix::ffi::OsStrExt;
    let mut r = Rig::unlocked("tui-escape");
    r.enroll_recommended();
    let evil = std::ffi::OsStr::from_bytes(b"x\x1b[2J\x1b[31mMATCH");
    fs::write(r.m.boot.join(evil), b"payload").unwrap();
    r.press(ch('v'));
    r.app.selected = 3;
    r.press(key(KeyCode::Enter));
    let detail = r.screen(200, 40);
    assert!(!detail.contains('\u{1b}'));
    assert!(detail.contains("\\x1b[2J"));
}

#[test]
fn tiny_terminal_still_shows_the_verdict() {
    let mut r = Rig::unlocked("tui-tiny");
    r.enroll_recommended();
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    assert!(r.screen(20, 3).contains("MISMATCH"));
}

#[test]
fn detail_view_wraps_long_lines_and_scrolling_is_clamped() {
    let mut r = Rig::unlocked("tui-wrap");
    r.enroll_recommended();
    fs::write(r.m.boot.join("vmlinuz"), b"changed kernel").unwrap();
    r.press(ch('v'));
    r.app.selected = 3;
    r.press(key(KeyCode::Enter));
    // The new digest must be readable in full on a narrow terminal: with
    // the line breaks and continuation indents removed it is contiguous.
    let digest = crate::util::hex(&crate::manifest::sha256(b"changed kernel"));
    let narrow: String = r
        .screen(60, 40)
        .lines()
        .map(|l| l.trim_matches(|c| c == '│' || c == ' '))
        .collect();
    assert!(narrow.contains(&digest), "digest cut off:\n{narrow}");

    // Scrolling far past the end is clamped, so one key press goes back.
    let _ = r.screen(60, 12);
    for _ in 0..500 {
        r.press(key(KeyCode::Down));
    }
    let _ = r.screen(60, 12);
    let limit = r.app.scroll_limit.get();
    let Mode::Detail { scroll, .. } = r.app.mode else {
        panic!("not in the detail view");
    };
    assert!(limit > 0 && limit < 500);
    assert_eq!(scroll, limit);
    let bottom = r.screen(60, 12);
    r.press(key(KeyCode::Up));
    assert_ne!(r.screen(60, 12), bottom);
    r.press(key(KeyCode::Home));
    assert!(r.screen(60, 12).contains("MISMATCH:"));
}

#[test]
fn password_length_is_hidden_and_ctrl_u_clears() {
    let mut r = Rig::new("tui-pwlen");
    r.type_str("a");
    let one = r.screen(100, 30);
    r.type_str("bcdefghijklmnop");
    let many = r.screen(100, 30);
    // The screen does not change with the number of characters typed.
    assert_eq!(one, many);
    r.press(KeyEvent::new(KeyCode::Char('u'), KeyModifiers::CONTROL));
    let Mode::Unlock { input, .. } = &r.app.mode else {
        panic!()
    };
    assert!(input.is_empty(), "Ctrl-U clears, and is not typed as 'u'");
    assert!(!r.screen(100, 30).contains("(typed, hidden)"));
}

#[test]
fn the_accept_prompt_is_visible_at_80x24_however_long_the_diff() {
    let mut r = Rig::unlocked("tui-accept-80");
    r.enroll_recommended();
    for i in 0..40 {
        fs::write(r.m.boot.join(format!("module-{i}.ko")), b"m").unwrap();
    }
    r.press(ch('v'));
    r.app.selected = 3;
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    let screen = r.screen(80, 24);
    assert!(
        screen.contains("Type ACCEPT and press Enter to confirm"),
        "{screen}"
    );
    assert!(screen.contains("Esc: cancel"));
    assert!(screen.contains("more below"));
    // Scrolling the list does not type into the confirmation.
    r.press(key(KeyCode::PageDown));
    let Mode::Confirm { input, scroll, .. } = &r.app.mode else {
        panic!()
    };
    assert!(input.is_empty());
    assert!(*scroll > 0);
    for _ in 0..10 {
        r.press(key(KeyCode::PageDown));
    }
    let screen = r.screen(80, 24);
    assert!(screen.contains("module-39.ko"), "{screen}");
}

#[test]
fn key_hints_and_verdict_fit_at_80x24_and_small_terminals_degrade() {
    let mut r = Rig::unlocked("tui-80x24");
    r.enroll_recommended();
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    let screen = r.screen(80, 24);
    for needle in [
        "MISMATCH",
        "Do NOT type your disk passphrase",
        "assume the machine was tampered with",
        "?: help",
        "q: quit",
    ] {
        assert!(screen.contains(needle), "{needle} missing:\n{screen}");
    }
    // Below 60x20 the table gives way to the verdict and the keys.
    let small = r.screen(50, 14);
    assert!(small.contains("MISMATCH"));
    assert!(small.contains("Do NOT type"));
    assert!(small.lines().last().unwrap().contains("q: quit"), "{small}");
    // Help scrolls and closes.
    r.press(ch('?'));
    assert!(matches!(r.app.mode, Mode::Help { .. }));
    let help = r.screen(80, 24);
    assert!(help.contains("MATCH, BUT NOT TRUSTWORTHY") || help.contains("NOT VERIFIED"));
    r.press(key(KeyCode::End));
    assert!(r.screen(80, 24).contains("accept --changed"));
    assert!(matches!(r.app.mode, Mode::Help { .. }));
    r.press(ch('x'));
    assert!(matches!(r.app.mode, Mode::Dashboard));
}

#[test]
fn no_color_draws_no_colours_but_keeps_the_banner_visible() {
    use ratatui::style::{Color, Modifier};
    let mut r = Rig::unlocked("tui-nocolor");
    r.enroll_recommended();
    r.press(ch('v'));
    r.app.no_color = true;
    let mut term = Terminal::new(TestBackend::new(80, 24)).unwrap();
    term.draw(|f| ui::draw(f, &r.app)).unwrap();
    let buf = term.backend().buffer().clone();
    let mut reversed = 0;
    for cell in buf.content() {
        assert_eq!(cell.fg, Color::Reset);
        assert_eq!(cell.bg, Color::Reset);
        if cell.modifier.contains(Modifier::REVERSED) {
            reversed += 1;
        }
    }
    assert!(reversed > 80, "the banner is shown in reverse video");
}

#[test]
fn first_enrollment_preselects_the_recommended_targets_and_shows_progress() {
    let mut r = Rig::unlocked("tui-preselect");
    r.press(ch('e'));
    let Mode::Enroll { rows, checked, .. } = &r.app.mode else {
        panic!()
    };
    for (row, c) in rows.iter().zip(checked) {
        assert_eq!(*c, row.candidate.recommended);
    }
    assert!(r.app.status.contains("are selected"));
    // Progress of the measurement names what is being measured.
    let job = r.app.on_key(key(KeyCode::Enter));
    let running = r.app.running.as_ref().unwrap();
    assert!(running.items.len() > 1);
    assert!(running.items.iter().any(|i| i.starts_with("disk-head")));
    r.pump(job);
    assert!(matches!(r.app.mode, Mode::Message { .. }));
}

#[test]
fn the_verdict_stays_on_the_terminal_in_command_line_words() {
    let mut r = Rig::unlocked("tui-exit-headline");
    r.enroll_recommended();
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    let screen_words = &r.app.headline.as_ref().unwrap().advice;
    assert!(screen_words.iter().any(|a| a.contains("press Enter")));
    let exit = r.app.exit_headline.as_ref().unwrap();
    assert_eq!(exit.title, "MISMATCH");
    assert!(exit.advice.iter().any(|a| a.contains("bootwarden accept")));
}

#[test]
fn the_strict_set_is_one_key_away_and_explained() {
    let mut r = Rig::unlocked("tui-strict");
    let raw = PathBuf::from(format!("{}.raw", r.m.boot.display()));
    fs::write(&raw, vec![0x42u8; 8192]).unwrap();
    r.press(ch('e'));
    assert!(r.app.status.contains("--strict"), "{}", r.app.status);
    let screen = r.screen(80, 24);
    assert!(screen.contains("s: +strict"), "{screen}");
    assert!(screen.contains('+'), "{screen}");
    r.press(ch('s'));
    let Mode::Enroll { rows, checked, .. } = &r.app.mode else {
        panic!()
    };
    for (row, c) in rows.iter().zip(checked) {
        assert_eq!(*c, row.candidate.recommended || row.candidate.strict);
    }
    assert!(rows.iter().any(|r| r.candidate.strict));
    r.press(key(KeyCode::Enter));
    let Mode::Message { lines, .. } = &r.app.mode else {
        panic!("expected the enrollment result")
    };
    assert!(
        lines.iter().any(|l| l.starts_with("Strict: 'boot-raw'")),
        "{lines:?}"
    );
    assert!(!lines.iter().any(|l| l.contains("file mode compares")));
    r.press(key(KeyCode::Enter));

    // The installed system mounted /boot read-write: bytes changed, files
    // did not. A mismatch, worded for this case.
    r.press(ch('v'));
    assert_eq!(r.app.headline.as_ref().unwrap().title, "MATCH");
    let mut img = fs::read(&raw).unwrap();
    img[2000] ^= 1;
    fs::write(&raw, &img).unwrap();
    r.press(ch('v'));
    let h = r.app.headline.as_ref().unwrap();
    assert_eq!(h.title, "MISMATCH");
    assert!(h.text.contains("Only raw bytes differ"), "{}", h.text);
    assert!(h.advice.iter().any(|a| a.contains("select it, press a")));
    assert_eq!(r.app.exit_code(), 1);
    let screen = r.screen(120, 30);
    assert!(screen.contains("the files match ('boot')"), "{screen}");
}

#[test]
fn closing_never_leaves_a_stale_verdict_on_the_terminal() {
    let r = Rig::new("tui-closing-locked");
    assert!(r.app.closing_lines().is_empty(), "nothing before unlocking");

    let mut r = Rig::unlocked("tui-closing");
    let text =
        |r: &Rig| -> Vec<String> { r.app.closing_lines().into_iter().map(|(l, _)| l).collect() };
    assert_eq!(text(&r)[0], "RESULT: NOT VERIFIED");
    r.enroll_recommended();
    r.press(ch('v'));
    assert_eq!(text(&r)[0], "RESULT: MATCH");
    assert_eq!(r.app.exit_code(), 0);
    // A baseline changes after the verification: the match no longer holds.
    fs::write(r.m.boot.join("vmlinuz"), b"kernel v2").unwrap();
    r.press(ch('v'));
    assert_eq!(text(&r)[0], "RESULT: MISMATCH");
    r.app.selected = r
        .app
        .targets()
        .iter()
        .position(|t| t.name == "boot")
        .unwrap();
    r.press(ch('a'));
    assert!(matches!(r.app.mode, Mode::Confirm { .. }));
    r.type_str("ACCEPT");
    r.press(key(KeyCode::Enter));
    assert_eq!(text(&r)[0], "RESULT: NOT VERIFIED");
    assert!(text(&r)[1].contains("bootwarden verify"));
    assert_eq!(r.app.exit_code(), 3);
}

#[test]
fn continuation_lines_line_up_with_what_they_continue() {
    let wrap = |s: &str| ui::wrap_for_tests(s, 40);
    // Prose: flush left.
    let w = wrap("This is right for a first setup. If you have used BootWarden before, stop.");
    assert!(
        w[1].starts_with("BootWarden") || !w[1].starts_with(' '),
        "{w:?}"
    );
    // "label   value": aligned with the value.
    let w = wrap("Identified by:     PARTUUID=0123456789abcdef UUID=0123456789abcdef");
    assert!(w[1].starts_with(&" ".repeat(19)), "{w:?}");
    assert!(!w[1].starts_with(&" ".repeat(20)), "{w:?}");
    // A word too long for any line (a digest) starts where it stands.
    let w = wrap(&format!("Baseline digest:   {}", "ab".repeat(32)));
    assert!(w[0].starts_with("Baseline digest:   abab"), "{w:?}");
    assert!(w.iter().all(|l| l.chars().count() <= 40), "{w:?}");
    // An indented line: a little further in than itself.
    let w = wrap("    identified by: PARTUUID=0123456789abcdef UUID=0123456789abcdef");
    assert!(
        w[1].starts_with("      ") && !w[1].starts_with("       "),
        "{w:?}"
    );
}

#[test]
fn after_verifying_the_first_problem_is_selected_and_on_screen() {
    let mut r = Rig::unlocked("tui-select-problem");
    r.enroll_recommended();
    r.app.selected = 0;
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    let boot = r
        .app
        .targets()
        .iter()
        .position(|t| t.name == "boot")
        .unwrap();
    assert_eq!(r.app.selected, boot);
    let screen = r.screen(80, 24);
    assert!(screen.contains("> boot"), "{screen}");
}

#[test]
fn quitting_while_unlocking_does_not_start_a_verification() {
    let mut r = Rig::unlocked("tui-quit-unlock");
    r.enroll_recommended();
    // The same store unlocked again, normally: it is verified at once.
    let session = r.app.session.take().unwrap();
    let job = r.app.on_msg(WorkerMsg::Unlocked(Ok(session)));
    assert!(matches!(job, Some(Job::Verify { .. })));
    // Ctrl-C was pressed while the key was being derived: no verification.
    r.app.running = None;
    let session = r.app.session.take().unwrap();
    r.app.request_quit();
    assert!(r.app.quit);
    let job = r.app.on_msg(WorkerMsg::Unlocked(Ok(session)));
    assert!(job.is_none(), "no verification after Ctrl-C");
}

#[test]
fn small_screens_name_the_right_way_out_and_show_problems_first() {
    // At the password prompt q is part of the password: Esc leaves.
    let r = Rig::new("tui-tiny-unlock");
    let screen = r.screen(25, 6);
    assert!(screen.contains("Esc: quit"), "{screen}");
    assert!(!screen.contains("q: quit"), "{screen}");
    assert!(r.screen(50, 16).contains("Esc: quit"));

    let mut r = Rig::unlocked("tui-compact-order");
    r.enroll_recommended();
    fs::write(r.m.boot.join("vmlinuz"), b"changed").unwrap();
    r.press(ch('v'));
    let screen = r.screen(50, 16);
    let first_target = screen
        .lines()
        .find(|l| l.starts_with("MATCH") || l.starts_with("MISMATCH"))
        .unwrap_or_default()
        .to_owned();
    assert!(first_target.starts_with("MISMATCH"), "{screen}");
    let tiny = r.screen(25, 6);
    assert!(tiny.contains("q: quit"), "{tiny}");
}

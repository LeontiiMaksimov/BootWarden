//! Interactive terminal interface.
//!
//! The terminal is restored on every exit path: normal return, error, panic
//! (through a panic hook) and termination signals (through the shared cancel
//! flag, which ends the event loop). A terminal that disappears (hangup) ends
//! the session as well.

pub mod app;
pub mod ui;

#[cfg(test)]
mod tests;

use crate::cli::Context;
use crate::error::{Error, ErrorKind, Result};
use crate::password::PasswordSource;
use crate::store;
use crate::verify::EXIT_ERROR;
use app::{App, Job, WorkerMsg};
use ratatui::Terminal;
use ratatui::backend::CrosstermBackend;
use ratatui::crossterm::event::{self, Event, KeyEventKind};
use ratatui::crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::crossterm::{cursor, execute};
use std::io::{self, IsTerminal};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread::JoinHandle;
use std::time::Duration;

fn restore_terminal() {
    let _ = disable_raw_mode();
    let _ = execute!(io::stdout(), LeaveAlternateScreen, cursor::Show);
}

/// Restores the terminal when dropped.
struct TerminalGuard;

impl Drop for TerminalGuard {
    fn drop(&mut self) {
        restore_terminal();
    }
}

fn tui_err(e: io::Error) -> Error {
    Error::new(ErrorKind::Io, format!("terminal error: {e}"))
}

/// Starts background jobs and remembers the thread of the latest one.
struct Spawner<'a> {
    ctx: &'a Context,
    job_cancel: Arc<AtomicBool>,
    tx: Sender<WorkerMsg>,
    current: Option<JoinHandle<()>>,
    /// Number of job threads that have not ended yet.
    active: Arc<AtomicUsize>,
}

/// Decrements the active job count when a job thread ends, however it ends.
struct ActiveJob(Arc<AtomicUsize>);

impl Drop for ActiveJob {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

impl Spawner<'_> {
    fn spawn(&mut self, job: Job) {
        let sys = Arc::clone(&self.ctx.sys);
        let path = self.ctx.store_path.clone();
        let cancel = Arc::clone(&self.job_cancel);
        let tx = self.tx.clone();
        self.active.fetch_add(1, Ordering::Relaxed);
        let active = ActiveJob(Arc::clone(&self.active));
        self.current = Some(std::thread::spawn(move || {
            let _active = active;
            app::run_job(sys.as_ref(), &path, job, &tx, &cancel);
        }));
    }

    /// True if the latest job's thread has ended.
    fn finished(&self) -> bool {
        self.current.as_ref().is_none_or(JoinHandle::is_finished)
    }

    /// Ask the running job to stop and wait until its thread has ended, so
    /// that its unmount and cleanup code has run before the process exits.
    fn stop_and_join(&mut self) {
        if let Some(handle) = self.current.take() {
            self.job_cancel.store(true, Ordering::Relaxed);
            let _ = handle.join();
        }
    }
}

/// Run the interactive interface. Returns the process exit code: 0 if the
/// last verification in the session was a trustworthy match and was
/// recorded, 1 for a mismatch, 3 otherwise.
pub fn run(ctx: &Context) -> Result<i32> {
    if !io::stdout().is_terminal() || !io::stdin().is_terminal() {
        return Err(Error::new(
            ErrorKind::Usage,
            "the interactive interface needs a terminal; use the commands instead (see --help)",
        ));
    }
    let state = store::probe(&ctx.store_path)?;
    let mut notices = Vec::new();
    if let Some(n) = crate::legacy::notice_for_store(&ctx.store_path) {
        notices.push(n);
    }
    if matches!(state, store::StoreState::Missing { .. })
        && let Some(w) = crate::ops::store_location_warning(ctx.sys.as_ref(), &ctx.store_path)
    {
        notices.push(w);
    }
    // A password supplied by file or descriptor unlocks an existing store
    // without typing. Creating a store always requires typing it twice.
    let preset = match (&ctx.password, state) {
        (PasswordSource::Prompt, _) | (_, store::StoreState::Missing { .. }) => None,
        (source, store::StoreState::Present) => Some(crate::password::obtain(source, "")?),
    };

    // Cancels the running job only. Termination signals arrive on
    // `ctx.cancel` and are translated into a quit request by the event loop.
    let job_cancel = Arc::new(AtomicBool::new(false));
    let mut app = App::new(
        ctx.store_path.clone(),
        state,
        notices,
        Arc::clone(&job_cancel),
        &ctx.sys,
    );
    app.no_color = std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty());

    let previous_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        restore_terminal();
        previous_hook(info);
    }));

    let guard = TerminalGuard;
    enable_raw_mode().map_err(tui_err)?;
    execute!(io::stdout(), EnterAlternateScreen, cursor::Hide).map_err(tui_err)?;
    let mut terminal = Terminal::new(CrosstermBackend::new(io::stdout())).map_err(tui_err)?;

    let (tx, rx): (Sender<WorkerMsg>, Receiver<WorkerMsg>) = mpsc::channel();
    let heartbeat = Arc::new(AtomicU64::new(0));
    let done = Arc::new(AtomicBool::new(false));
    let active = Arc::new(AtomicUsize::new(0));
    spawn_watchdog(
        Arc::clone(&heartbeat),
        Arc::clone(&done),
        Arc::clone(&job_cancel),
        Arc::clone(&active),
    );
    let mut spawner = Spawner {
        ctx,
        job_cancel,
        tx,
        current: None,
        active,
    };
    if let Some(pw) = preset {
        app.running = Some(app::Running {
            label: "Unlocking (deriving key)".to_owned(),
            current: None,
            order: Vec::new(),
            items: Vec::new(),
        });
        spawner.spawn(Job::Unlock(pw));
    }

    let result = event_loop(ctx, &mut app, &mut terminal, &mut spawner, &rx, &heartbeat);
    done.store(true, Ordering::Relaxed);
    drop(terminal);
    drop(guard);
    // Whatever ended the loop, never leave while a job still has a
    // filesystem mounted.
    spawner.stop_and_join();
    let _ = std::panic::take_hook();
    result?;

    // The screen is gone; leave the verdict of the session in the terminal.
    if let (Some(h), Some(_)) = (&app.exit_headline, &app.headline) {
        crate::cli::print_headline(h);
        if app.record_failed {
            crate::util::err_line(format_args!(
                "The result could not be recorded in the store, so this run does not count as a \
                 MATCH."
            ));
        }
    }
    Ok(app.exit_code())
}

/// What the terminal's input side is doing.
enum Input {
    /// Bytes are waiting to be read.
    Ready,
    /// Nothing arrived within the wait.
    Idle,
    /// The terminal is gone (hangup or error).
    Gone,
}

/// Wait up to `wait` for input on standard input.
///
/// The event reader of the terminal library loops forever when the terminal
/// has hung up (reads return end-of-file), which would leave a spinning
/// process holding the store lock. It is therefore only called when this
/// function has seen real input and no hangup.
fn wait_for_input(wait: Duration) -> Input {
    use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
    use std::os::fd::AsFd;
    let stdin = io::stdin();
    let mut fds = [PollFd::new(stdin.as_fd(), PollFlags::POLLIN)];
    let timeout = PollTimeout::try_from(wait).unwrap_or(PollTimeout::MAX);
    match poll(&mut fds, timeout) {
        Ok(_) => {
            let revents = fds[0].revents().unwrap_or(PollFlags::POLLNVAL);
            if revents.intersects(PollFlags::POLLHUP | PollFlags::POLLERR | PollFlags::POLLNVAL) {
                Input::Gone
            } else if revents.contains(PollFlags::POLLIN) {
                Input::Ready
            } else {
                Input::Idle
            }
        }
        // A signal arrived; the caller looks at its flags and comes back.
        Err(nix::errno::Errno::EINTR) => Input::Idle,
        Err(_) => Input::Gone,
    }
}

/// How long to wait for input while a job runs (its messages are picked up
/// at this rate) and while nothing happens.
const BUSY_WAIT: Duration = Duration::from_millis(100);
const IDLE_WAIT: Duration = Duration::from_secs(1);

fn event_loop(
    ctx: &Context,
    app: &mut App,
    terminal: &mut Terminal<CrosstermBackend<io::Stdout>>,
    spawner: &mut Spawner<'_>,
    rx: &Receiver<WorkerMsg>,
    heartbeat: &AtomicU64,
) -> Result<()> {
    // A window size change interrupts the wait below (any handled signal
    // makes poll(2) return), and the size comparison then redraws.
    let _ = signal_hook::flag::register(
        signal_hook::consts::SIGWINCH,
        Arc::new(AtomicBool::new(false)),
    );
    let mut terminal_gone = false;
    // Draw only after a key, a worker message or a size change.
    let mut dirty = true;
    let mut drawn_size = None;
    loop {
        if !terminal_gone {
            let size = terminal.size().map_err(tui_err)?;
            if dirty || drawn_size != Some(size) {
                terminal.draw(|f| ui::draw(f, app)).map_err(tui_err)?;
                dirty = false;
                drawn_size = Some(size);
            }
        }

        // Check for a dead worker before draining, so that a result it sent
        // just before ending is still processed.
        let worker_ended = spawner.finished();
        while let Ok(msg) = rx.try_recv() {
            dirty = true;
            if let Some(job) = app.on_msg(msg) {
                spawner.spawn(job);
            }
        }
        if app.quit {
            return Ok(());
        }
        if worker_ended && spawner.finished() && app.running.is_some() {
            return Err(Error::new(
                ErrorKind::Measure,
                "internal error: a background task ended without a result. Nothing was verified",
            ));
        }
        // SIGTERM, SIGHUP and SIGINT (when not in raw mode) set this flag.
        if terminal_gone || ctx.cancel.load(Ordering::Relaxed) {
            app.request_quit();
            dirty = true;
            if app.quit {
                return Ok(());
            }
        }
        if terminal_gone {
            // A job is still stopping; wait for it without touching the
            // terminal.
            std::thread::sleep(Duration::from_millis(50));
            heartbeat.fetch_add(1, Ordering::Relaxed);
            continue;
        }
        let wait = if app.running.is_some() {
            BUSY_WAIT
        } else {
            IDLE_WAIT
        };
        match wait_for_input(wait) {
            Input::Idle => {}
            Input::Gone => terminal_gone = true,
            Input::Ready => {
                dirty = true;
                // One read from the terminal can carry several keys; take
                // all of them, re-checking for a hangup before every call
                // into the event reader.
                while event::poll(Duration::ZERO).map_err(tui_err)? {
                    if let Event::Key(key) = event::read().map_err(tui_err)?
                        && key.kind == KeyEventKind::Press
                        && let Some(job) = app.on_key(key)
                    {
                        spawner.spawn(job);
                    }
                    if app.quit {
                        break;
                    }
                    if matches!(wait_for_input(Duration::ZERO), Input::Gone) {
                        terminal_gone = true;
                        break;
                    }
                }
            }
        }
        heartbeat.fetch_add(1, Ordering::Relaxed);
    }
}

/// Last line of defence against a stuck event reader.
///
/// [`wait_for_input`] keeps the event reader away from a terminal that has
/// hung up, but a hangup can still land in the instant between that check and
/// the read. The reader then spins forever and the main loop never runs
/// again. This thread notices that state (no loop iteration for several
/// seconds while the terminal reports a hangup), stops the running job, waits
/// for it to finish its cleanup and ends the process.
fn spawn_watchdog(
    heartbeat: Arc<AtomicU64>,
    done: Arc<AtomicBool>,
    job_cancel: Arc<AtomicBool>,
    active_jobs: Arc<AtomicUsize>,
) {
    const STALLED_SECONDS: u32 = 5;
    const JOB_GRACE_SECONDS: u32 = 60;
    std::thread::spawn(move || {
        let mut last = heartbeat.load(Ordering::Relaxed);
        let mut stalled = 0u32;
        loop {
            std::thread::sleep(Duration::from_secs(1));
            if done.load(Ordering::Relaxed) {
                return;
            }
            let beat = heartbeat.load(Ordering::Relaxed);
            if beat == last && matches!(wait_for_input(Duration::ZERO), Input::Gone) {
                stalled += 1;
            } else {
                stalled = 0;
                last = beat;
            }
            if stalled >= STALLED_SECONDS {
                job_cancel.store(true, Ordering::Relaxed);
                for _ in 0..JOB_GRACE_SECONDS {
                    if active_jobs.load(Ordering::Relaxed) == 0 {
                        break;
                    }
                    std::thread::sleep(Duration::from_secs(1));
                }
                std::process::exit(EXIT_ERROR);
            }
        }
    });
}

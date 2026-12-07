//! Drawing. Pure functions from [`App`] state to a frame; nothing here
//! changes state or can fail.

use super::app::{App, ConfirmKind, Mode, PwStage};
use crate::model::{ResultCode, Target};
use crate::util::{fmt_time, fmt_time_opt, hex, human_size, sanitize};
use crate::verify::{Level, Verdict};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Cell, Clear, Paragraph, Row, Table, TableState, Wrap};

fn level_style(level: Level) -> Style {
    match level {
        Level::Good => Style::default().fg(Color::Black).bg(Color::Green),
        Level::Warn => Style::default().fg(Color::Black).bg(Color::Yellow),
        Level::Bad => Style::default().fg(Color::White).bg(Color::Red),
    }
    .add_modifier(Modifier::BOLD)
}

fn level_fg(level: Level) -> Style {
    Style::default().fg(match level {
        Level::Good => Color::Green,
        Level::Warn => Color::Yellow,
        Level::Bad => Color::Red,
    })
}

/// Draw the whole interface.
pub fn draw(f: &mut Frame, app: &App) {
    let area = f.area();
    if area.width < 30 || area.height < 8 {
        // Too small for any layout: show the one thing that matters.
        let text = match &app.headline {
            Some(h) => h.title.to_owned(),
            None => "BootWarden: enlarge the terminal".to_owned(),
        };
        f.render_widget(Paragraph::new(text).wrap(Wrap { trim: true }), area);
        return;
    }
    match &app.mode {
        Mode::Unlock { .. } => draw_unlock(f, app, area),
        Mode::Dashboard => draw_dashboard(f, app, area),
        Mode::Detail { target_id, scroll } => draw_detail(f, app, area, *target_id, *scroll),
        Mode::Enroll { .. } => draw_enroll(f, app, area),
        Mode::Confirm { kind, input } => {
            draw_dashboard(f, app, area);
            draw_confirm(f, area, kind, input);
        }
        Mode::Message {
            title,
            lines,
            scroll,
        } => {
            let text: Vec<Line> = lines.iter().map(|l| Line::from(sanitize(l))).collect();
            draw_scrolling(
                f,
                app,
                area,
                title,
                text,
                *scroll,
                "Up/Down scroll   Enter/Esc close",
            );
        }
        Mode::Help => draw_help(f, app, area),
    }
}

/// A binary built with the test seams only ever runs on simulated devices
/// (see `cli::make_system`); say so on every screen. Release builds do not
/// contain the text.
#[cfg(feature = "test-seams")]
const BUILD_NOTE: &str = " [TEST SEAMS: SIMULATED DEVICES]";
#[cfg(not(feature = "test-seams"))]
const BUILD_NOTE: &str = "";

fn title() -> String {
    format!(" BootWarden {}{BUILD_NOTE} ", env!("CARGO_PKG_VERSION"))
}

fn draw_unlock(f: &mut Frame, app: &App, area: Rect) {
    let Mode::Unlock {
        creating,
        backup_exists,
        stage,
        input,
        error,
        ..
    } = &app.mode
    else {
        return;
    };
    let block = Block::bordered().title(title());
    let inner = block.inner(area);
    f.render_widget(block, area);

    let mut lines: Vec<Line> = Vec::new();
    lines.push(Line::from(format!("Store: {}", app.store_path.display())));
    lines.push(Line::default());
    if *creating {
        lines.push(Line::styled(
            " NO STORE FOUND - A NEW, EMPTY STORE WILL BE CREATED ",
            level_style(Level::Warn),
        ));
        lines.push(Line::default());
        lines.push(Line::from(
            "If you have used BootWarden on this medium before, STOP. Your store has been deleted \
             or moved, or this is the wrong path. Press Esc and find out why before trusting \
             anything.",
        ));
        if *backup_exists {
            lines.push(Line::styled(
                format!(
                    "A backup copy exists: {}",
                    crate::store::backup_path(&app.store_path).display()
                ),
                level_fg(Level::Warn),
            ));
        }
        lines.push(Line::default());
        lines.push(Line::from(format!(
            "New password: at least {} characters. There is no recovery if you forget it.",
            crate::store::MIN_PASSWORD_CHARS
        )));
    } else {
        lines.push(Line::from("Enter the store password."));
    }
    for n in &app.notices {
        lines.push(Line::default());
        lines.push(Line::styled(sanitize(n), level_fg(Level::Warn)));
    }
    lines.push(Line::default());
    let prompt = match (*creating, stage) {
        (false, _) => "Password: ",
        (true, PwStage::Enter) => "New password: ",
        (true, PwStage::Repeat) => "Repeat new password: ",
    };
    if let Some(r) = &app.running {
        lines.push(Line::styled(
            format!("{} ...", r.label),
            level_fg(Level::Warn),
        ));
    } else {
        lines.push(Line::from(vec![
            Span::raw(prompt),
            Span::styled(
                "*".repeat(input.chars().count()),
                Style::default().fg(Color::Yellow),
            ),
            Span::styled("_", Style::default().add_modifier(Modifier::SLOW_BLINK)),
        ]));
    }
    if let Some(e) = error {
        lines.push(Line::default());
        lines.push(Line::styled(sanitize(e), level_fg(Level::Bad)));
    }
    lines.push(Line::default());
    lines.push(Line::styled(
        "Enter: continue   Esc: quit",
        Style::default().fg(Color::DarkGray),
    ));
    f.render_widget(Paragraph::new(lines).wrap(Wrap { trim: false }), inner);
}

fn banner(app: &App) -> (Level, String, String) {
    if let Some(r) = &app.running {
        let detail = match r.current {
            Some((idx, done, total)) => {
                let name = r
                    .order
                    .get(idx)
                    .and_then(|id| app.targets().iter().find(|t| t.id == *id))
                    .map_or("", |t| t.name.as_str());
                if total > 0 {
                    format!(
                        "{name}: {} of {} ({}%)",
                        human_size(done),
                        human_size(total),
                        done.saturating_mul(100) / total
                    )
                } else {
                    name.to_owned()
                }
            }
            None => String::new(),
        };
        return (
            Level::Warn,
            format!("{} ...", r.label.to_uppercase()),
            detail,
        );
    }
    match &app.headline {
        Some(h) => (h.level, h.title.to_owned(), h.text.clone()),
        None => (
            Level::Warn,
            "NOT VERIFIED YET".to_owned(),
            if app.targets().is_empty() {
                "No targets are enrolled. Press e to choose what to protect.".to_owned()
            } else {
                "Press v to verify all targets.".to_owned()
            },
        ),
    }
}

fn target_status(app: &App, t: &Target) -> (String, Style) {
    if let Some(r) = &app.running
        && let Some((idx, done, total)) = r.current
        && r.order.get(idx) == Some(&t.id)
        && !app.reports.contains_key(&t.id)
    {
        let pct = done.saturating_mul(100).checked_div(total).unwrap_or(0);
        return (format!("MEASURING {pct}%"), level_fg(Level::Warn));
    }
    match app.reports.get(&t.id).map(|r| &r.verdict) {
        Some(Verdict::Match) => (
            "MATCH".to_owned(),
            level_fg(Level::Good).add_modifier(Modifier::BOLD),
        ),
        Some(Verdict::Mismatch(_)) => ("MISMATCH".to_owned(), level_style(Level::Bad)),
        Some(Verdict::Error { .. }) => ("ERROR".to_owned(), level_style(Level::Bad)),
        None => (
            "not checked".to_owned(),
            Style::default().fg(Color::DarkGray),
        ),
    }
}

fn target_detail(app: &App, t: &Target) -> String {
    match app.reports.get(&t.id) {
        Some(r) => {
            let mut s = match &r.verdict {
                Verdict::Match => r
                    .measurement
                    .as_ref()
                    .map(|m| m.summary())
                    .unwrap_or_default(),
                Verdict::Mismatch(d) => d.summary(),
                Verdict::Error { message, .. } => sanitize(message),
            };
            if !r.untrusted.is_empty() {
                s = format!("NOT TRUSTWORTHY (disk in use); {s}");
            }
            s
        }
        None => format!(
            "last run: {} {}",
            t.last_result.map_or("never", ResultCode::label),
            t.last_verified_at.map(fmt_time).unwrap_or_default()
        ),
    }
}

fn draw_dashboard(f: &mut Frame, app: &App, area: Rect) {
    let [
        top,
        banner_area,
        info_area,
        table_area,
        status_area,
        keys_area,
    ] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Length(5),
        Constraint::Length(4),
        Constraint::Min(3),
        Constraint::Length(2),
        Constraint::Length(1),
    ])
    .areas(area);

    f.render_widget(
        Paragraph::new(format!("{} store {}", title(), app.store_path.display()))
            .style(Style::default().add_modifier(Modifier::REVERSED)),
        top,
    );

    let (level, head, text) = banner(app);
    let style = level_style(level);
    let banner_lines = vec![
        Line::default(),
        Line::styled(format!("  {head}  "), style.add_modifier(Modifier::BOLD)).centered(),
        Line::from(sanitize(&text)).centered(),
    ];
    f.render_widget(
        Paragraph::new(banner_lines)
            .style(style)
            .wrap(Wrap { trim: true }),
        banner_area,
    );

    let info: Vec<Line> = match &app.session {
        Some(s) => s
            .data
            .freshness_lines()
            .into_iter()
            .map(Line::from)
            .chain(std::iter::once(Line::styled(
                "Lower or older than you remember? The store may have been replaced with an old copy.",
                Style::default().fg(Color::DarkGray),
            )))
            .collect(),
        None => Vec::new(),
    };
    f.render_widget(Paragraph::new(info), info_area);

    let rows: Vec<Row> = app
        .targets()
        .iter()
        .map(|t| {
            let (status, style) = target_status(app, t);
            Row::new(vec![
                Cell::from(t.name.clone()),
                Cell::from(t.kind.name()),
                Cell::from(status).style(style),
                Cell::from(fmt_time(t.baseline_accepted_at)),
                Cell::from(target_detail(app, t)),
            ])
        })
        .collect();
    let table = Table::new(
        rows,
        [
            Constraint::Length(22),
            Constraint::Length(11),
            Constraint::Length(14),
            Constraint::Length(23),
            Constraint::Min(10),
        ],
    )
    .header(
        Row::new(vec![
            "TARGET",
            "KIND",
            "RESULT",
            "BASELINE ACCEPTED",
            "DETAIL",
        ])
        .style(Style::default().fg(Color::Cyan)),
    )
    .row_highlight_style(Style::default().add_modifier(Modifier::REVERSED))
    .highlight_symbol("> ")
    .block(Block::bordered().title(" Targets "));
    let mut state = TableState::default();
    if !app.targets().is_empty() {
        state.select(Some(app.selected.min(app.targets().len() - 1)));
    }
    f.render_stateful_widget(table, table_area, &mut state);

    f.render_widget(
        Paragraph::new(sanitize(&app.status))
            .style(level_fg(app.status_level))
            .wrap(Wrap { trim: true }),
        status_area,
    );
    let keys = if app.running.is_some() {
        "Esc: cancel   q: cancel and quit"
    } else {
        "v: verify   Enter: details   e: enroll   a: accept new baseline   d: remove   ?: help   q: quit"
    };
    f.render_widget(
        Paragraph::new(keys).style(Style::default().fg(Color::DarkGray)),
        keys_area,
    );
}

fn draw_scrolling(
    f: &mut Frame,
    app: &App,
    area: Rect,
    title: &str,
    lines: Vec<Line>,
    scroll: usize,
    keys: &str,
) {
    let [body, keys_area] =
        Layout::vertical([Constraint::Min(3), Constraint::Length(1)]).areas(area);
    let block = Block::bordered().title(format!(" {} ", sanitize(title)));
    let visible = usize::from(block.inner(body).height);
    // Wrap before scrolling so that long lines (digests, paths) are shown in
    // full and the scroll position counts what is really on screen.
    let lines = wrap_lines(lines, usize::from(block.inner(body).width));
    let max_scroll = lines.len().saturating_sub(visible.max(1));
    app.scroll_limit.set(max_scroll);
    let scroll = scroll.min(max_scroll);
    let shown: Vec<Line> = lines
        .into_iter()
        .skip(scroll)
        .take(visible.max(1))
        .collect();
    f.render_widget(Clear, area);
    f.render_widget(Paragraph::new(shown).block(block), body);
    f.render_widget(
        Paragraph::new(keys.to_owned()).style(Style::default().fg(Color::DarkGray)),
        keys_area,
    );
}

/// Hard-wrap lines to `width` terminal columns, keeping each line's style.
/// Continuation lines are indented by four columns.
fn wrap_lines(lines: Vec<Line>, width: usize) -> Vec<Line<'static>> {
    const INDENT: &str = "    ";
    let mut out = Vec::with_capacity(lines.len());
    for line in lines {
        let style = line.style;
        let text = line.to_string();
        if width < 2 * INDENT.len() || Line::raw(text.as_str()).width() <= width {
            out.push(Line::styled(text, style));
            continue;
        }
        let mut current = String::new();
        let mut used = 0usize;
        let mut buf = [0u8; 4];
        for ch in text.chars() {
            let w = Line::raw(&*ch.encode_utf8(&mut buf)).width();
            if used + w > width {
                out.push(Line::styled(std::mem::take(&mut current), style));
                current.push_str(INDENT);
                used = INDENT.len();
            }
            current.push(ch);
            used += w;
        }
        out.push(Line::styled(current, style));
    }
    out
}

fn draw_detail(f: &mut Frame, app: &App, area: Rect, target_id: u32, scroll: usize) {
    let Some(t) = app.targets().iter().find(|t| t.id == target_id) else {
        draw_dashboard(f, app, area);
        return;
    };
    let mut lines: Vec<Line> = vec![
        Line::from(format!("Kind:              {}", t.kind.name())),
        Line::from(format!("Device at enroll:  {}", sanitize(&t.description))),
        Line::from(format!("Identified by:     {}", t.locator.describe())),
        Line::from(format!("Baseline:          {}", t.baseline.summary())),
        Line::from(format!("Baseline digest:   {}", hex(&t.baseline.digest()))),
        Line::from(format!(
            "Baseline accepted: {} (revision {})",
            fmt_time(t.baseline_accepted_at),
            t.baseline_revision
        )),
        Line::from(format!(
            "Last verified:     {} {} ({} times; last match {})",
            fmt_time_opt(t.last_verified_at),
            t.last_result.map_or("", ResultCode::label),
            t.verify_count,
            fmt_time_opt(t.last_match_at)
        )),
        Line::default(),
    ];
    match app.reports.get(&t.id) {
        None => lines.push(Line::from(
            "Not checked in this session. Go back and press v to verify.",
        )),
        Some(r) => {
            if let Some(d) = &r.device {
                lines.push(Line::from(format!("Measured device:   {}", sanitize(d))));
            }
            for u in &r.untrusted {
                lines.push(Line::styled(
                    format!("NOT TRUSTWORTHY: {}", sanitize(u)),
                    level_fg(Level::Bad),
                ));
            }
            for w in &r.warnings {
                lines.push(Line::styled(
                    format!("note: {}", sanitize(w)),
                    level_fg(Level::Warn),
                ));
            }
            match &r.verdict {
                Verdict::Match => lines.push(Line::styled(
                    "MATCH: measured completely, equal to the baseline.",
                    level_fg(Level::Good),
                )),
                Verdict::Error { message, .. } => {
                    lines.push(Line::styled(
                        "ERROR: this target could NOT be measured. Treat it as unverified.",
                        level_fg(Level::Bad),
                    ));
                    lines.push(Line::from(sanitize(message)));
                }
                Verdict::Mismatch(d) => {
                    lines.push(Line::styled(
                        format!("MISMATCH: {}", d.summary()),
                        level_fg(Level::Bad),
                    ));
                    lines.push(Line::from(
                        "If you did not make these changes yourself, do not unlock the disk on this machine.",
                    ));
                    lines.push(Line::default());
                    // Diff lines are already escaped by their producers.
                    lines.extend(d.lines(true).into_iter().map(Line::from));
                }
            }
        }
    }
    draw_scrolling(
        f,
        app,
        area,
        &format!("Target '{}'", t.name),
        lines,
        scroll,
        "Up/Down/PgUp/PgDn/Home/End: scroll   a: accept new baseline   Esc: back",
    );
}

fn draw_enroll(f: &mut Frame, app: &App, area: Rect) {
    let Mode::Enroll {
        rows,
        checked,
        selected,
    } = &app.mode
    else {
        return;
    };
    let [body, status_area, keys_area] = Layout::vertical([
        Constraint::Min(3),
        Constraint::Length(2),
        Constraint::Length(1),
    ])
    .areas(area);
    let table_rows: Vec<Row> = rows
        .iter()
        .zip(checked.iter())
        .map(|(r, c)| {
            let mark = if r.already_enrolled {
                "[enrolled]"
            } else if *c {
                "[x]"
            } else {
                "[ ]"
            };
            Row::new(vec![
                Cell::from(mark),
                Cell::from(if r.candidate.recommended { "*" } else { "" }),
                Cell::from(r.candidate.kind.name()),
                Cell::from(sanitize(&r.device_desc)),
                Cell::from(sanitize(&r.candidate.reason)),
            ])
        })
        .collect();
    let table = Table::new(
        table_rows,
        [
            Constraint::Length(10),
            Constraint::Length(1),
            Constraint::Length(11),
            Constraint::Percentage(40),
            Constraint::Min(10),
        ],
    )
    .header(
        Row::new(vec!["", "", "KIND", "DEVICE", "WHAT IT COVERS"])
            .style(Style::default().fg(Color::Cyan)),
    )
    .row_highlight_style(Style::default().add_modifier(Modifier::REVERSED))
    .block(Block::bordered().title(" Enroll: choose what to protect (* = recommended) "));
    let mut state = TableState::default();
    if !rows.is_empty() {
        state.select(Some((*selected).min(rows.len() - 1)));
    }
    f.render_stateful_widget(table, body, &mut state);
    let status = if rows.is_empty() {
        "No devices found that could be enrolled.".to_owned()
    } else {
        sanitize(&app.status)
    };
    f.render_widget(
        Paragraph::new(status).wrap(Wrap { trim: true }),
        status_area,
    );
    f.render_widget(
        Paragraph::new(
            "Space: select   r: select recommended   Enter: measure and enroll   Esc: back",
        )
        .style(Style::default().fg(Color::DarkGray)),
        keys_area,
    );
}

fn centered(area: Rect, width: u16, height: u16) -> Rect {
    let w = width.min(area.width);
    let h = height.min(area.height);
    Rect {
        x: area.x + (area.width - w) / 2,
        y: area.y + (area.height - h) / 2,
        width: w,
        height: h,
    }
}

fn draw_confirm(f: &mut Frame, area: Rect, kind: &ConfirmKind, input: &str) {
    let mut lines: Vec<Line> = Vec::new();
    let title = match kind {
        ConfirmKind::Remove { name } => {
            lines.push(Line::from(format!(
                "Remove target '{name}' and its baseline? It will no longer be checked."
            )));
            " Remove target "
        }
        ConfirmKind::Accept { candidate } => {
            lines.push(Line::from(format!(
                "Store the current state of '{}' as its NEW BASELINE?",
                candidate.target
            )));
            lines.push(Line::styled(
                "Everything listed below will be trusted from now on. Only do this for changes you made yourself.",
                level_fg(Level::Bad),
            ));
            for u in &candidate.untrusted {
                lines.push(Line::styled(
                    format!("NOT TRUSTWORTHY: {}", sanitize(u)),
                    level_fg(Level::Bad),
                ));
            }
            if let Some(d) = &candidate.diff {
                lines.push(Line::default());
                lines.push(Line::from(format!("Changes: {}", d.summary())));
                let all = d.lines(false);
                let room = usize::from(area.height).saturating_sub(14).max(3);
                for l in all.iter().take(room) {
                    lines.push(Line::from(l.clone()));
                }
                if all.len() > room {
                    lines.push(Line::from(format!(
                        "... and {} more. Press Esc and open the target's details to read them all.",
                        all.len() - room
                    )));
                }
            }
            lines.push(Line::from(format!(
                "New digest: {}",
                hex(&candidate.measurement.digest())
            )));
            " Accept new baseline "
        }
    };
    lines.push(Line::default());
    lines.push(Line::from(vec![
        Span::raw(format!(
            "Type {} and press Enter to confirm, Esc to cancel: ",
            kind.word()
        )),
        Span::styled(input.to_owned(), Style::default().fg(Color::Yellow)),
    ]));
    let popup = centered(
        area,
        area.width.saturating_sub(4),
        (lines.len() as u16)
            .saturating_add(4)
            .min(area.height.saturating_sub(2)),
    );
    f.render_widget(Clear, popup);
    f.render_widget(
        Paragraph::new(lines).wrap(Wrap { trim: false }).block(
            Block::bordered()
                .title(title)
                .border_style(level_fg(Level::Bad)),
        ),
        popup,
    );
}

fn draw_help(f: &mut Frame, app: &App, area: Rect) {
    let text = [
        "BootWarden compares the unencrypted boot material of the internal disk with a",
        "baseline you recorded earlier. Run it from the live USB before every boot.",
        "",
        "MATCH          every target was measured completely and equals its baseline.",
        "MISMATCH       something differs. If you did not change it yourself (kernel or",
        "               bootloader update), assume tampering: do not type your disk",
        "               passphrase on this machine.",
        "NOT VERIFIED   a target could not be measured (missing, unreadable, ambiguous).",
        "               This is a failure, not a pass.",
        "",
        "v      verify all targets (never changes a baseline)",
        "Enter  details of the selected target, including every changed file",
        "e      enroll new targets",
        "a      measure the selected target and, after confirmation, store the result",
        "       as its new baseline",
        "d      remove the selected target",
        "q      quit        Ctrl-C  quit from anywhere",
        "",
        "Press any key to close this help.",
    ];
    let lines: Vec<Line> = text.iter().map(|l| Line::from(*l)).collect();
    draw_scrolling(f, app, area, "Help", lines, 0, "any key: close");
}

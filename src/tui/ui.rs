//! Drawing. Pure functions from [`App`] state to a frame; nothing here
//! changes state or can fail.
//!
//! Every screen shows its keys on the bottom line. Meaning is always carried
//! by words (MATCH, MISMATCH, ERROR ...); colour only repeats it, and is
//! dropped entirely when `NO_COLOR` is set.

use super::app::{App, ConfirmKind, Mode, PwStage};
use crate::model::{ResultCode, Target};
use crate::util::{fmt_time, fmt_time_opt, hex, human_size, sanitize};
use crate::verify::{Headline, Level, Verdict};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Cell, Clear, Paragraph, Row, Table, TableState};

/// Below this size the dashboard drops the target table and shows the
/// verdict and what to do, which is what matters most.
const COMPACT_WIDTH: u16 = 60;
const COMPACT_HEIGHT: u16 = 20;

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

fn keys_style() -> Style {
    Style::default().fg(Color::Gray)
}

/// Draw the whole interface.
pub fn draw(f: &mut Frame, app: &App) {
    let area = f.area();
    if area.width < 30 || area.height < 8 {
        draw_tiny(f, app, area);
    } else {
        match &app.mode {
            Mode::Unlock { .. } => draw_unlock(f, app, area),
            Mode::Dashboard => draw_dashboard(f, app, area),
            Mode::Detail { target_id, scroll } => draw_detail(f, app, area, *target_id, *scroll),
            Mode::Enroll { .. } => draw_enroll(f, app, area),
            Mode::Confirm {
                kind,
                input,
                scroll,
            } => draw_confirm(f, app, area, kind, input, *scroll),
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
                    "Up/Down: scroll   Enter or Esc: close",
                );
            }
            Mode::Help { scroll } => draw_help(f, app, area, *scroll),
        }
    }
    if app.no_color {
        strip_colours(f);
    }
}

/// Remove every colour from the frame. Highlighted cells (those that had a
/// background colour) are shown in reverse video instead, so that the
/// verdict banner and selected rows still stand out.
fn strip_colours(f: &mut Frame) {
    let area = f.area();
    let buf = f.buffer_mut();
    for y in area.top()..area.bottom() {
        for x in area.left()..area.right() {
            let cell = &mut buf[(x, y)];
            if cell.bg != Color::Reset {
                cell.modifier.insert(Modifier::REVERSED);
            }
            cell.fg = Color::Reset;
            cell.bg = Color::Reset;
        }
    }
}

/// Word-wrap `text` to `width` columns. Words longer than a line (digests,
/// paths) are broken. Continuation lines start with `indent`; leading
/// spaces of `text` are kept on its first line.
pub(crate) fn wrap_text(text: &str, width: usize, indent: &str) -> Vec<String> {
    let w = |s: &str| Line::raw(s).width();
    if width <= indent.len() + 4 || w(text) <= width {
        return vec![text.to_owned()];
    }
    let mut out = Vec::new();
    let lead: String = text.chars().take_while(|c| *c == ' ').collect();
    let mut current = lead.clone();
    let mut buf = [0u8; 4];
    for word in text[lead.len()..].split(' ') {
        let sep = usize::from(!current.trim().is_empty());
        if w(&current) + sep + w(word) <= width {
            if sep == 1 {
                current.push(' ');
            }
            current.push_str(word);
            continue;
        }
        if !current.trim().is_empty() {
            if w(word) <= width - w(indent) {
                out.push(std::mem::take(&mut current));
                current.push_str(indent);
            } else if w(&current) + 2 < width {
                // A word that must be broken anyway (a digest) starts on
                // this line rather than leaving most of it empty.
                current.push(' ');
            } else {
                out.push(std::mem::take(&mut current));
                current.push_str(indent);
            }
        }
        for ch in word.chars() {
            if w(&current) + w(ch.encode_utf8(&mut buf)) > width {
                out.push(std::mem::take(&mut current));
                current.push_str(indent);
            }
            current.push(ch);
        }
    }
    if !current.trim().is_empty() {
        out.push(current);
    }
    out
}

/// The indentation for the continuation lines of `text`: aligned with the
/// value of a "label   value" line (two or more spaces after a label near
/// the start), else two more than the line's own indentation, else none
/// for plain prose.
fn hanging_indent(text: &str) -> String {
    let lead = text.len() - text.trim_start_matches(' ').len();
    let body = &text[lead..];
    if let Some(gap) = body.find("  ")
        && gap > 0
        && lead + gap < 24
    {
        let value = body[gap..].len() - body[gap..].trim_start_matches(' ').len();
        if lead + gap + value < 30 {
            return " ".repeat(lead + gap + value);
        }
    }
    if lead > 0 {
        " ".repeat(lead + 2)
    } else {
        String::new()
    }
}

/// [`wrap_lines`] on plain text, for tests.
#[cfg(test)]
pub(crate) fn wrap_for_tests(text: &str, width: usize) -> Vec<String> {
    wrap_lines(vec![Line::from(text.to_owned())], width)
        .into_iter()
        .map(|l| l.to_string())
        .collect()
}

/// Wrap styled lines to `width`, keeping each line's style.
fn wrap_lines(lines: Vec<Line>, width: usize) -> Vec<Line<'static>> {
    let mut out = Vec::with_capacity(lines.len());
    for line in lines {
        let style = line.style;
        let text = line.to_string();
        if text.is_empty() {
            out.push(Line::default());
            continue;
        }
        out.extend(
            wrap_text(&text, width, &hanging_indent(&text))
                .into_iter()
                .map(|l| Line::styled(l, style)),
        );
    }
    out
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

/// Smallest possible screen: the verdict word and how to leave.
fn draw_tiny(f: &mut Frame, app: &App, area: Rect) {
    let head = match (&app.running, &app.headline) {
        (Some(r), _) => format!("{} ...", r.label),
        (None, Some(h)) => h.title.to_owned(),
        (None, None) => "BootWarden".to_owned(),
    };
    let width = usize::from(area.width);
    let mut lines: Vec<Line> = wrap_text(&head, width, "")
        .into_iter()
        .map(|l| Line::styled(l, Style::default().add_modifier(Modifier::BOLD)))
        .collect();
    // In these screens q is typed, not a command.
    let leave = match app.mode {
        Mode::Unlock { .. } => "Esc: quit",
        Mode::Confirm { .. } => "Esc: cancel",
        _ => "q: quit",
    };
    lines.extend(
        wrap_text(
            &format!("Terminal too small. Enlarge it. {leave}"),
            width,
            "",
        )
        .into_iter()
        .map(Line::from),
    );
    f.render_widget(Paragraph::new(lines), area);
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
            "This is right for a first setup. If you have used BootWarden on this medium \
             before, STOP: your store has been deleted or moved, or this is the wrong path. \
             Press Esc and find out why before trusting anything.",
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
            "Choose a store password: at least {} characters, different from your disk \
             passphrase. There is no recovery if you forget it.",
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
            format!("{} ... (this takes a few seconds)", r.label),
            level_fg(Level::Warn),
        ));
    } else {
        // The length of the password is not shown.
        let typed = if input.is_empty() {
            ""
        } else {
            "(typed, hidden) "
        };
        lines.push(Line::from(vec![
            Span::raw(prompt),
            Span::styled(typed, Style::default().fg(Color::Yellow)),
            Span::styled("_", Style::default().add_modifier(Modifier::SLOW_BLINK)),
        ]));
    }
    if let Some(e) = error {
        lines.push(Line::default());
        lines.push(Line::styled(sanitize(e), level_fg(Level::Bad)));
    }
    let mut lines = wrap_lines(lines, usize::from(inner.width));
    // Keep the key line visible at the bottom.
    let room = usize::from(inner.height).saturating_sub(2);
    lines.truncate(room);
    lines.resize(room, Line::default());
    lines.push(Line::default());
    lines.push(Line::styled(
        if inner.width >= 66 {
            "Enter: continue   Backspace: delete   Ctrl-U: clear   Esc: quit"
        } else {
            "Enter: continue   Esc: quit"
        },
        keys_style(),
    ));
    f.render_widget(Paragraph::new(lines), inner);
}

/// The banner: a title, what it means and what to do now.
fn banner(app: &App) -> (Level, String, String, Vec<String>) {
    if let Some(r) = &app.running {
        let detail = match r.current {
            Some((idx, done, total)) => {
                let item = r.items.get(idx).map_or("", String::as_str);
                let of = if r.items.len() > 1 {
                    format!(" ({} of {})", idx + 1, r.items.len())
                } else {
                    String::new()
                };
                if total > 0 {
                    format!(
                        "{item}{of}: {} of {} ({}%)",
                        human_size(done),
                        human_size(total),
                        done.saturating_mul(100) / total
                    )
                } else {
                    format!("{item}{of}")
                }
            }
            None => String::new(),
        };
        return (
            Level::Warn,
            format!("{} ...", r.label.to_uppercase()),
            detail,
            vec!["Esc cancels.".to_owned()],
        );
    }
    match &app.headline {
        Some(Headline {
            level,
            title,
            text,
            advice,
            ..
        }) => (*level, (*title).to_owned(), text.clone(), advice.clone()),
        None => (
            Level::Warn,
            "NOT VERIFIED YET".to_owned(),
            if app.targets().is_empty() {
                "No targets are enrolled, so nothing can be checked.".to_owned()
            } else {
                "Nothing has been verified in this session.".to_owned()
            },
            vec![if app.targets().is_empty() {
                "Press e to choose what to protect.".to_owned()
            } else {
                "Press v to verify all targets.".to_owned()
            }],
        ),
    }
}

/// The banner as wrapped lines for `width` columns, and its style.
fn banner_lines(app: &App, width: usize) -> (Style, Vec<Line<'static>>) {
    let (level, head, text, advice) = banner(app);
    let style = level_style(level);
    let mut lines = vec![Line::from(format!("  {head}  ")).centered()];
    let w = width.saturating_sub(2).max(10);
    for l in wrap_text(&sanitize(&text), w, "") {
        lines.push(Line::from(format!(" {l}")));
    }
    let (first, rest) = if advice.len() > 1 {
        ("- ", "  ")
    } else {
        ("", "")
    };
    for a in &advice {
        for l in wrap_text(&format!("{first}{}", sanitize(a)), w, rest) {
            lines.push(Line::from(format!(" {l}")));
        }
    }
    (style, lines)
}

fn target_status(app: &App, t: &Target) -> (String, Style) {
    if let Some(r) = &app.running
        && let Some((idx, done, total)) = r.current
        && r.order.get(idx) == Some(&t.id)
        && !app.reports.contains_key(&t.id)
    {
        let pct = done.saturating_mul(100).checked_div(total).unwrap_or(0);
        return (format!("measuring {pct}%"), level_fg(Level::Warn));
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
                Verdict::Mismatch(d) => match &r.files_match {
                    Some(f) => format!("{}; the files match ('{f}')", d.summary()),
                    None => d.summary(),
                },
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

const DASHBOARD_KEYS: &str =
    "v: verify  Enter: details  a: accept  e: enroll  d: remove  ?: help  q: quit";
const RUNNING_KEYS: &str = "Esc: cancel   q: cancel and quit";

fn draw_dashboard(f: &mut Frame, app: &App, area: Rect) {
    if area.width < COMPACT_WIDTH || area.height < COMPACT_HEIGHT {
        draw_compact_dashboard(f, app, area);
        return;
    }
    let (style, banner) = banner_lines(app, usize::from(area.width));
    let roomy = area.height >= 30;
    let info_height: u16 = if roomy { 4 } else { 3 };
    let status_height: u16 = if roomy { 2 } else { 1 };
    // The table keeps room for its header and a few rows; the banner gets
    // the rest, up to what it needs.
    let fixed = 1 + info_height + status_height + 1;
    let table_min = (app.targets().len() as u16 + 3).clamp(4, 8);
    let banner_height = (banner.len() as u16 + 1)
        .min(area.height.saturating_sub(fixed + table_min))
        .max(3);
    let [
        top,
        banner_area,
        info_area,
        table_area,
        status_area,
        keys_area,
    ] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Length(banner_height),
        Constraint::Length(info_height),
        Constraint::Min(3),
        Constraint::Length(status_height),
        Constraint::Length(1),
    ])
    .areas(area);

    f.render_widget(
        Paragraph::new(format!("{} store {}", title(), app.store_path.display()))
            .style(Style::default().add_modifier(Modifier::REVERSED)),
        top,
    );
    let mut shown = vec![Line::default()];
    shown.extend(banner);
    f.render_widget(Paragraph::new(shown).style(style), banner_area);

    let info: Vec<Line> = match &app.session {
        Some(s) => {
            let mut v: Vec<Line> = s
                .data
                .freshness_lines()
                .into_iter()
                .map(Line::from)
                .collect();
            if roomy {
                v.push(Line::styled(
                    "Lower or older than you remember? The store may be an old copy.",
                    Style::default().fg(Color::DarkGray),
                ));
            }
            v
        }
        None => Vec::new(),
    };
    f.render_widget(Paragraph::new(info), info_area);

    let wide = area.width >= 110;
    let rows: Vec<Row> = app
        .targets()
        .iter()
        .map(|t| {
            let (status, style) = target_status(app, t);
            let mut cells = vec![
                Cell::from(t.name.clone()),
                Cell::from(t.kind.name()),
                Cell::from(status).style(style),
            ];
            if wide {
                cells.push(Cell::from(fmt_time(t.baseline_accepted_at)));
            }
            cells.push(Cell::from(target_detail(app, t)));
            Row::new(cells)
        })
        .collect();
    let name_width = app
        .targets()
        .iter()
        .map(|t| t.name.len() as u16)
        .max()
        .unwrap_or(6)
        .clamp(6, 22);
    let mut widths = vec![
        Constraint::Length(name_width),
        Constraint::Length(11),
        Constraint::Length(13),
    ];
    let mut header = vec!["TARGET", "KIND", "RESULT"];
    if wide {
        widths.push(Constraint::Length(23));
        header.push("BASELINE ACCEPTED");
    }
    widths.push(Constraint::Min(10));
    header.push("DETAIL");
    let table = Table::new(rows, widths)
        .header(Row::new(header).style(Style::default().fg(Color::Cyan)))
        .row_highlight_style(Style::default().add_modifier(Modifier::REVERSED))
        .highlight_symbol("> ")
        .block(Block::bordered().title(" Targets "));
    let mut state = TableState::default();
    if !app.targets().is_empty() {
        state.select(Some(app.selected.min(app.targets().len() - 1)));
    }
    f.render_stateful_widget(table, table_area, &mut state);

    let status: Vec<Line> = wrap_text(&sanitize(&app.status), usize::from(area.width), "")
        .into_iter()
        .map(Line::from)
        .collect();
    f.render_widget(
        Paragraph::new(status).style(level_fg(app.status_level)),
        status_area,
    );
    let keys = if app.running.is_some() {
        RUNNING_KEYS
    } else {
        DASHBOARD_KEYS
    };
    f.render_widget(Paragraph::new(keys).style(keys_style()), keys_area);
}

/// The dashboard on a small terminal: the verdict, what to do and one line
/// per target, with the keys always on the last line.
fn draw_compact_dashboard(f: &mut Frame, app: &App, area: Rect) {
    let [body, keys_area] =
        Layout::vertical([Constraint::Min(1), Constraint::Length(1)]).areas(area);
    let width = usize::from(area.width);
    let (style, banner) = banner_lines(app, width);
    let mut lines: Vec<Line> = banner
        .into_iter()
        .enumerate()
        .map(|(i, l)| if i == 0 { l.style(style) } else { l })
        .collect();
    lines.push(Line::default());
    // Targets that need attention first: on a small screen the list is
    // the first thing to be cut off.
    let mut targets: Vec<&Target> = app.targets().iter().collect();
    targets.sort_by_key(|t| {
        !matches!(
            app.reports.get(&t.id).map(|r| &r.verdict),
            Some(Verdict::Mismatch(_) | Verdict::Error { .. })
        )
    });
    for t in targets {
        let (status, s) = target_status(app, t);
        lines.push(Line::from(vec![
            Span::styled(format!("{status:<11}"), s),
            Span::raw(format!(" {}", t.name)),
        ]));
    }
    lines.push(Line::styled(
        "Enlarge the terminal (60x20 or more) for details.",
        Style::default().fg(Color::DarkGray),
    ));
    f.render_widget(Paragraph::new(wrap_lines(lines, width)), body);
    let keys = if app.running.is_some() {
        "Esc: cancel  q: quit"
    } else {
        "v: verify  Enter: details  ?: help  q: quit"
    };
    f.render_widget(Paragraph::new(keys).style(keys_style()), keys_area);
}

/// A bordered, scrollable text view with a key line under it.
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
    let visible = usize::from(block.inner(body).height).max(1);
    // Wrap before scrolling so that long lines (digests, paths) are shown in
    // full and the scroll position counts what is really on screen.
    let lines = wrap_lines(lines, usize::from(block.inner(body).width));
    let max_scroll = lines.len().saturating_sub(visible);
    app.scroll_limit.set(max_scroll);
    let scroll = scroll.min(max_scroll);
    let block = if max_scroll > scroll {
        block.title_bottom(" more below: Down/PgDn ")
    } else {
        block
    };
    let shown: Vec<Line> = lines.into_iter().skip(scroll).take(visible).collect();
    f.render_widget(Clear, area);
    f.render_widget(Paragraph::new(shown).block(block), body);
    f.render_widget(
        Paragraph::new(keys.to_owned()).style(keys_style()),
        keys_area,
    );
}

fn draw_detail(f: &mut Frame, app: &App, area: Rect, target_id: u32, scroll: usize) {
    let Some(t) = app.targets().iter().find(|t| t.id == target_id) else {
        draw_dashboard(f, app, area);
        return;
    };
    let mut lines: Vec<Line> = Vec::new();
    match app.reports.get(&t.id) {
        None => lines.push(Line::from(
            "Not checked in this session. Go back (Esc) and press v to verify.",
        )),
        Some(r) => {
            match &r.verdict {
                Verdict::Match => lines.push(Line::styled(
                    "MATCH: measured completely, equal to the baseline.",
                    level_fg(Level::Good),
                )),
                Verdict::Error { message, .. } => {
                    lines.push(Line::styled(
                        "ERROR: this target could NOT be measured. Nothing is known about it.",
                        level_fg(Level::Bad),
                    ));
                    lines.push(Line::from(sanitize(message)));
                }
                Verdict::Mismatch(d) => {
                    lines.push(Line::styled(
                        format!("MISMATCH: {}", d.summary()),
                        level_fg(Level::Bad),
                    ));
                    lines.push(Line::from(format!(
                        "A {} target changes when {}. If you did not make these changes \
                         yourself, do NOT type your disk passphrase on this machine.",
                        t.kind.name(),
                        t.kind.legitimate_changes()
                    )));
                    if let Some(n) = r.files_match_note() {
                        lines.push(Line::styled(n, level_fg(Level::Warn)));
                    }
                    lines.push(Line::default());
                    // Diff lines are already escaped by their producers.
                    lines.extend(d.lines(true).into_iter().map(Line::from));
                    lines.push(Line::default());
                    lines.push(Line::from(
                        "Press a to store this state as the new baseline (you will be asked to \
                         confirm).",
                    ));
                }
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
            if let Some(d) = &r.device {
                lines.push(Line::from(format!("Measured device:   {}", sanitize(d))));
            }
        }
    }
    lines.push(Line::default());
    lines.extend([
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
    ]);
    draw_scrolling(
        f,
        app,
        area,
        &format!("Target '{}'", t.name),
        lines,
        scroll,
        "Up/Down/PgUp/PgDn: scroll   a: accept new baseline   Esc: back",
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
    let width = usize::from(area.width);
    let status: Vec<Line> = match rows.get(*selected) {
        None => vec![Line::from("No devices found that could be enrolled.")],
        Some(row) => {
            // The table has room for the device path only; the selected
            // row is described in full here.
            let mut v: Vec<Line> = wrap_text(
                &format!(
                    "> {}: {}",
                    sanitize(&row.device_desc),
                    sanitize(&row.candidate.reason)
                ),
                width,
                "  ",
            )
            .into_iter()
            .map(|l| Line::styled(l, Style::default().add_modifier(Modifier::BOLD)))
            .collect();
            v.extend(
                wrap_text(&sanitize(&app.status), width, "")
                    .into_iter()
                    .map(Line::from),
            );
            v
        }
    };
    let status_height = (status.len() as u16).clamp(1, area.height.saturating_sub(8).clamp(1, 8));
    let [body, status_area, keys_area] = Layout::vertical([
        Constraint::Min(3),
        Constraint::Length(status_height),
        Constraint::Length(1),
    ])
    .areas(area);
    let table_rows: Vec<Row> = rows
        .iter()
        .zip(checked.iter())
        .map(|(r, c)| {
            let mark = if r.already_enrolled {
                "enrolled"
            } else if *c {
                "[x]"
            } else {
                "[ ]"
            };
            Row::new(vec![
                Cell::from(mark),
                Cell::from(if r.candidate.recommended {
                    "*"
                } else if r.candidate.strict {
                    "+"
                } else {
                    ""
                }),
                Cell::from(r.candidate.kind.name()),
                Cell::from(sanitize(device_path(&r.device_desc))),
                Cell::from(sanitize(&r.candidate.reason)),
            ])
        })
        .collect();
    let path_width = rows
        .iter()
        .map(|r| device_path(&r.device_desc).chars().count() as u16)
        .max()
        .unwrap_or(8)
        .clamp(8, 24);
    let table = Table::new(
        table_rows,
        [
            Constraint::Length(8),
            Constraint::Length(1),
            Constraint::Length(11),
            Constraint::Length(path_width),
            Constraint::Min(10),
        ],
    )
    .header(
        Row::new(vec!["", "", "KIND", "DEVICE", "WHAT IT COVERS"])
            .style(Style::default().fg(Color::Cyan)),
    )
    .row_highlight_style(Style::default().add_modifier(Modifier::REVERSED))
    .highlight_symbol("> ")
    .block(Block::bordered().title(" Enroll: what to protect (* recommended, + strict) "));
    let mut state = TableState::default();
    if !rows.is_empty() {
        state.select(Some((*selected).min(rows.len() - 1)));
    }
    f.render_stateful_widget(table, body, &mut state);
    f.render_widget(Paragraph::new(status), status_area);
    f.render_widget(
        Paragraph::new("Space: select  r: recommended  s: +strict  Enter: enroll  Esc: back")
            .style(keys_style()),
        keys_area,
    );
}

/// The device path at the start of a [`crate::device::BlockDevice::describe`]
/// text.
fn device_path(desc: &str) -> &str {
    desc.split(" (").next().unwrap_or(desc)
}

/// A full-screen confirmation: what will change (scrollable), then the
/// prompt, which is always visible.
fn draw_confirm(
    f: &mut Frame,
    app: &App,
    area: Rect,
    kind: &ConfirmKind,
    input: &str,
    scroll: usize,
) {
    let mut lines: Vec<Line> = Vec::new();
    let title = match kind {
        ConfirmKind::Remove { name } => {
            lines.push(Line::from(format!(
                "Remove target '{name}' and its baseline?"
            )));
            lines.push(Line::styled(
                "It will no longer be checked. To protect it again you would have to enroll it \
                 again, at a moment when you trust the machine.",
                level_fg(Level::Bad),
            ));
            "Remove target"
        }
        ConfirmKind::Accept { candidate } => {
            lines.push(Line::from(format!(
                "Store the current state of '{}' as its NEW BASELINE?",
                candidate.target
            )));
            lines.push(Line::styled(
                "Every change listed below will be trusted from now on. Only do this for \
                 changes you made yourself (kernel or boot loader update).",
                level_fg(Level::Bad),
            ));
            for u in &candidate.untrusted {
                lines.push(Line::styled(
                    format!("NOT TRUSTWORTHY: {}", sanitize(u)),
                    level_fg(Level::Bad),
                ));
            }
            for w in &candidate.warnings {
                lines.push(Line::styled(
                    format!("note: {}", sanitize(w)),
                    level_fg(Level::Warn),
                ));
            }
            if let Some(d) = &candidate.diff {
                lines.push(Line::default());
                lines.push(Line::from(format!("Changes: {}", d.summary())));
                lines.extend(d.lines(true).into_iter().map(Line::from));
            }
            "Accept new baseline"
        }
    };
    let [body, prompt_area, keys_area] = Layout::vertical([
        Constraint::Min(3),
        Constraint::Length(1),
        Constraint::Length(1),
    ])
    .areas(area);
    let block = Block::bordered()
        .title(format!(" {title} "))
        .border_style(level_fg(Level::Bad));
    let inner = block.inner(body);
    let visible = usize::from(inner.height).max(1);
    let lines = wrap_lines(lines, usize::from(inner.width));
    let max_scroll = lines.len().saturating_sub(visible);
    app.scroll_limit.set(max_scroll);
    let scroll = scroll.min(max_scroll);
    let block = if max_scroll > scroll {
        block.title_bottom(" more below: Down/PgDn ")
    } else {
        block
    };
    let shown: Vec<Line> = lines.into_iter().skip(scroll).take(visible).collect();
    f.render_widget(Clear, area);
    f.render_widget(Paragraph::new(shown).block(block), body);
    f.render_widget(
        Paragraph::new(Line::from(vec![
            Span::styled(
                format!("Type {} and press Enter to confirm: ", kind.word()),
                Style::default().add_modifier(Modifier::BOLD),
            ),
            Span::styled(input.to_owned(), Style::default().fg(Color::Yellow)),
            Span::styled("_", Style::default().add_modifier(Modifier::SLOW_BLINK)),
        ])),
        prompt_area,
    );
    f.render_widget(
        Paragraph::new("Esc: cancel, nothing changes   Up/Down/PgUp/PgDn: scroll")
            .style(keys_style()),
        keys_area,
    );
}

const HELP: &[&str] = &[
    "BootWarden compares the unencrypted boot material of the internal disk with a baseline \
     you recorded earlier. Run it from the live USB before every boot of the internal disk.",
    "",
    "RESULTS",
    "MATCH: every target was measured completely and equals its baseline. You can boot the \
     internal disk.",
    "MISMATCH: something differs. Do NOT type your disk passphrase. If you made the change \
     yourself (kernel or boot loader update), review it (Enter) and accept it (a). Otherwise \
     assume the machine was tampered with.",
    "NOT VERIFIED: a target could not be measured (disk missing, unreadable, ambiguous, \
     interrupted). Nothing is known about it. This is a failure, not a pass.",
    "MATCH, BUT NOT TRUSTWORTHY: the measurements match, but a filesystem of the disk under \
     test is mounted, so this system may be running from it (unmount it or boot the live \
     USB), or a disk that no target is on is attached, which the firmware could boot \
     instead (disconnect it, or enroll it). Then verify again.",
    "Only MATCH means go ahead.",
    "",
    "KEYS",
    "v       verify all targets (never changes a baseline)",
    "Up/Down select a target",
    "Enter   details of the selected target, including every changed file",
    "a       measure the selected target and, after you type ACCEPT, store the result as its \
     new baseline",
    "e       enroll new targets (r selects the recommended set, s adds the raw targets of \
     --strict)",
    "d       remove the selected target (you type REMOVE to confirm)",
    "?       this help",
    "q, Esc  quit (or go back); Ctrl-C quits from anywhere",
    "",
    "On the command line, `bootwarden accept --changed` accepts every changed target at once, \
     after the same review.",
];

fn draw_help(f: &mut Frame, app: &App, area: Rect, scroll: usize) {
    let lines: Vec<Line> = HELP
        .iter()
        .map(|l| {
            if !l.is_empty() && l.chars().all(|c| c.is_ascii_uppercase()) {
                Line::styled(*l, Style::default().add_modifier(Modifier::BOLD))
            } else {
                Line::from(*l)
            }
        })
        .collect();
    draw_scrolling(
        f,
        app,
        area,
        "Help",
        lines,
        scroll,
        "Up/Down: scroll   any other key: close",
    );
}

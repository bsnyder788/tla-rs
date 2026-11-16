//! The Debug Adapter Protocol server of `AttachingDebugger`: listens on a
//! TCP port, reads `Content-Length`-framed JSON requests and answers them
//! with the messages lsp4j's `DSPLauncher` sends (Gson serialization: the
//! field order of lsp4j's classes, null fields omitted, HTML-safe string
//! escaping).

use super::{Client, Debugger, SourceBreakpoint};
use crate::json::Json;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, Weak};

/// The listening socket and its thread.
pub struct Server {
    stop: Arc<AtomicBool>,
    port: u16,
    conn: Arc<Mutex<Option<TcpStream>>>,
}

impl Server {
    /// `new ServerSocket(port)` and the accept loop of
    /// `AttachingDebugger.setTool`. Prints `Debugger is listening on ...`
    /// like Java. If the port cannot be bound, Java's executor swallows the
    /// exception: no message, and TLC runs without a debugger front-end.
    pub fn start(d: &Arc<Debugger>, port: u32) -> Option<Server> {
        let port = u16::try_from(port).ok()?;
        let listener = TcpListener::bind(("0.0.0.0", port)).ok()?;
        let port = listener.local_addr().ok()?.port();
        crate::mp::println(&format!(
            "Debugger is listening on 0.0.0.0/0.0.0.0:{}",
            port
        ));
        let stop = Arc::new(AtomicBool::new(false));
        let conn: Arc<Mutex<Option<TcpStream>>> = Arc::new(Mutex::new(None));
        let weak = Arc::downgrade(d);
        let (stop2, conn2) = (stop.clone(), conn.clone());
        let _ = std::thread::Builder::new()
            .name("tlc-debugger".into())
            .spawn(move || accept_loop(listener, weak, stop2, conn2, port));
        Some(Server { stop, port, conn })
    }

    /// Stop listening (the end of an in-process run; Java's thread lives
    /// until the JVM exits).
    pub fn stop(self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(c) = self.conn.lock().unwrap_or_else(|e| e.into_inner()).take() {
            let _ = c.shutdown(std::net::Shutdown::Both);
        }
        // Wake up accept().
        let _ = TcpStream::connect(("127.0.0.1", self.port));
    }
}

fn accept_loop(
    listener: TcpListener,
    d: Weak<Debugger>,
    stop: Arc<AtomicBool>,
    conn: Arc<Mutex<Option<TcpStream>>>,
    port: u16,
) {
    let mut first = true;
    loop {
        if !first {
            // Re-open the debugger to front-end requests after a front-end
            // disconnected (System.out, like Java).
            let mut out = std::io::stdout();
            let _ = writeln!(out, "Debugger is listening on 0.0.0.0/0.0.0.0:{}", port);
            let _ = out.flush();
        }
        first = false;
        let stream = match listener.accept() {
            Ok((s, _)) => s,
            Err(_) => return,
        };
        if stop.load(Ordering::SeqCst) {
            return;
        }
        let dbg = match d.upgrade() {
            Some(d) => d,
            None => return,
        };
        *conn.lock().unwrap_or_else(|e| e.into_inner()) = stream.try_clone().ok();
        serve(&dbg, stream);
        dbg.set_client(None);
        if stop.load(Ordering::SeqCst) {
            return;
        }
    }
}

/// The client side of a connection: writes events and responses.
pub struct Connection {
    out: Mutex<TcpStream>,
    seq: AtomicI64,
}

impl Connection {
    fn write(&self, mut fields: Vec<(String, Json)>) {
        let seq = self.seq.fetch_add(1, Ordering::SeqCst);
        fields.insert(1, ("seq".into(), Json::int(seq)));
        let body = Json::Obj(fields).to_html_safe_string();
        let msg = format!("Content-Length: {}\r\n\r\n{}", body.len(), body);
        let mut out = self.out.lock().unwrap_or_else(|e| e.into_inner());
        let _ = out.write_all(msg.as_bytes());
        let _ = out.flush();
    }

    fn respond(&self, req_seq: i64, command: &str, body: Option<Json>) {
        let mut f = vec![
            ("type".into(), Json::str("response")),
            ("request_seq".into(), Json::int(req_seq)),
            ("command".into(), Json::str(command)),
            ("success".into(), Json::Bool(true)),
        ];
        if let Some(b) = body {
            f.push(("body".into(), b));
        }
        self.write(f);
    }

    fn respond_error(&self, req_seq: i64, command: &str, message: &str) {
        self.write(vec![
            ("type".into(), Json::str("response")),
            ("request_seq".into(), Json::int(req_seq)),
            ("command".into(), Json::str(command)),
            ("success".into(), Json::Bool(false)),
            ("message".into(), Json::str(message)),
        ]);
    }
}

impl Client for Connection {
    fn event(&self, event: &str, body: Option<Json>) {
        let mut f = vec![
            ("type".into(), Json::str("event")),
            ("event".into(), Json::str(event)),
        ];
        if let Some(b) = body {
            f.push(("body".into(), b));
        }
        self.write(f);
    }
}

/// Read one `Content-Length` framed message.
fn read_message(r: &mut BufReader<TcpStream>) -> Option<String> {
    let mut len: Option<usize> = None;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let l = line.trim_end_matches(['\r', '\n']);
        if l.is_empty() {
            if len.is_some() {
                break;
            }
            continue;
        }
        if let Some((k, v)) = l.split_once(':') {
            if k.trim().eq_ignore_ascii_case("Content-Length") {
                len = v.trim().parse().ok();
            }
        }
    }
    let mut buf = vec![0u8; len?];
    r.read_exact(&mut buf).ok()?;
    String::from_utf8(buf).ok()
}

/// `DSPLauncher.createServerLauncher(..).startListening()`: handle the
/// requests of one front-end until it disconnects.
fn serve(d: &Arc<Debugger>, stream: TcpStream) {
    let out = match stream.try_clone() {
        Ok(o) => o,
        Err(_) => return,
    };
    let conn = Arc::new(Connection {
        out: Mutex::new(out),
        seq: AtomicI64::new(1),
    });
    d.set_client(Some(conn.clone()));
    let mut r = BufReader::new(stream);
    while let Some(msg) = read_message(&mut r) {
        let j = match Json::parse(&msg) {
            Ok(j) => j,
            Err(_) => continue,
        };
        if j.get("type").and_then(|t| t.as_str()) != Some("request") {
            continue;
        }
        let seq = j.get("seq").and_then(|s| s.as_i64()).unwrap_or(0);
        let command = j
            .get("command")
            .and_then(|c| c.as_str())
            .unwrap_or("")
            .to_string();
        let args = j.get("arguments").cloned().unwrap_or(Json::Obj(vec![]));
        handle(d, &conn, seq, &command, &args);
    }
}

fn opt_i64(a: &Json, k: &str) -> Option<i64> {
    a.get(k).and_then(|v| v.as_i64())
}

fn opt_str(a: &Json, k: &str) -> Option<String> {
    a.get(k).and_then(|v| v.as_str()).map(|s| s.to_string())
}

/// lsp4j's `Source` (fields in declaration order).
fn source_json(src: &Json) -> Json {
    let mut o = vec![];
    for k in [
        "name",
        "path",
        "sourceReference",
        "presentationHint",
        "origin",
        "sources",
        "adapterData",
        "checksums",
    ] {
        if let Some(v) = src.get(k) {
            if !v.is_null() {
                o.push((k.to_string(), v.clone()));
            }
        }
    }
    Json::Obj(o)
}

fn empty() -> Json {
    Json::Obj(vec![])
}

fn handle(d: &Arc<Debugger>, conn: &Arc<Connection>, seq: i64, command: &str, a: &Json) {
    match command {
        "initialize" => conn.respond(seq, command, Some(d.initialize())),
        "launch" => {
            conn.respond(seq, command, None);
            d.launch();
        }
        "attach" => conn.respond(seq, command, None),
        "configurationDone" => conn.respond(seq, command, None),
        "setBreakpoints" => {
            let src = a.get("source").cloned().unwrap_or_else(empty);
            let name = opt_str(&src, "name").unwrap_or_default();
            let bps: Option<Vec<SourceBreakpoint>> =
                a.get("breakpoints").and_then(|b| b.as_array()).map(|arr| {
                    arr.iter()
                        .map(|b| SourceBreakpoint {
                            line: opt_i64(b, "line").unwrap_or(0),
                            column: opt_i64(b, "column"),
                            condition: opt_str(b, "condition"),
                            hit_condition: opt_str(b, "hitCondition"),
                            log_message: opt_str(b, "logMessage"),
                        })
                        .collect()
                });
            let res = d.set_breakpoints(&name, bps);
            let body = match res {
                Some(list) => Json::Obj(vec![(
                    "breakpoints".into(),
                    Json::Arr(
                        list.iter()
                            .map(|b| {
                                let mut o = vec![
                                    ("id".to_string(), Json::int(b.id)),
                                    ("verified".into(), Json::Bool(b.verified)),
                                ];
                                if let Some(m) = &b.message {
                                    o.push(("message".into(), Json::str(m.clone())));
                                }
                                o.push(("source".into(), source_json(&src)));
                                o.push(("line".into(), Json::int(b.line)));
                                if let Some(c) = b.column {
                                    o.push(("column".into(), Json::int(c)));
                                }
                                Json::Obj(o)
                            })
                            .collect(),
                    ),
                )]),
                None => empty(),
            };
            conn.respond(seq, command, Some(body));
        }
        "setExceptionBreakpoints" => {
            let fo = match a.get("filterOptions").and_then(|f| f.as_array()) {
                Some(f) => f,
                None => {
                    conn.respond_error(seq, command, "Internal error.");
                    return;
                }
            };
            let filters = fo
                .iter()
                .map(|f| {
                    (
                        opt_str(f, "filterId").unwrap_or_default(),
                        opt_str(f, "condition"),
                    )
                })
                .collect();
            d.set_exception_breakpoints(filters);
            conn.respond(seq, command, Some(empty()));
        }
        "threads" => conn.respond(seq, command, Some(d.threads())),
        "stackTrace" => {
            let start = opt_i64(a, "startFrame");
            let levels = opt_i64(a, "levels");
            let out_of_range = {
                let (frames, total) = d.stack_trace(start, levels);
                let paths: Vec<String> = frames
                    .iter()
                    .map(|f| d.source_path(&f.node.module))
                    .collect();
                let arr = Json::Arr(
                    frames
                        .iter()
                        .zip(paths.iter())
                        .map(|(f, p)| f.to_json(p))
                        .collect(),
                );
                let mut o = vec![("stackFrames".to_string(), arr)];
                // An out-of-range startFrame leaves totalFrames unset.
                let unset = frames.is_empty() && total == 0 && start.is_some_and(|s| s != 0);
                if !unset {
                    o.push(("totalFrames".into(), Json::int(total)));
                }
                Json::Obj(o)
            };
            conn.respond(seq, command, Some(out_of_range));
        }
        "scopes" => {
            let id = opt_i64(a, "frameId").unwrap_or(0);
            let body = match d.scopes(id) {
                Some(s) => Json::Obj(vec![(
                    "scopes".into(),
                    Json::Arr(s.iter().map(|s| s.to_json()).collect()),
                )]),
                None => empty(),
            };
            conn.respond(seq, command, Some(body));
        }
        "variables" => {
            let vr = opt_i64(a, "variablesReference").unwrap_or(0);
            let vars = d.variables(vr);
            conn.respond(
                seq,
                command,
                Some(Json::Obj(vec![(
                    "variables".into(),
                    Json::Arr(vars.iter().map(|v| v.to_json()).collect()),
                )])),
            );
        }
        "evaluate" => {
            let fid = opt_i64(a, "frameId").unwrap_or(0);
            let expr = opt_str(a, "expression").unwrap_or_default();
            let ctx = opt_str(a, "context");
            let r = d.evaluate(fid, expr, ctx);
            let mut o = vec![];
            if let Some(res) = r.result {
                o.push(("result".to_string(), Json::str(res)));
            }
            if let Some(t) = r.type_ {
                o.push(("type".into(), Json::str(t)));
            }
            o.push((
                "variablesReference".into(),
                Json::int(r.variables_reference as i64),
            ));
            conn.respond(seq, command, Some(Json::Obj(o)));
        }
        "setVariable" => conn.respond(seq, command, Some(empty())),
        "continue" => {
            conn.respond(seq, command, Some(empty()));
            d.continue_();
        }
        "next" => {
            conn.respond(seq, command, None);
            d.next();
        }
        "stepIn" => {
            conn.respond(seq, command, None);
            d.step_in();
        }
        "stepOut" => {
            conn.respond(seq, command, None);
            d.step_out();
        }
        "stepBack" => {
            conn.respond(seq, command, None);
            d.step_back();
        }
        "reverseContinue" => {
            conn.respond(seq, command, None);
            d.reverse_continue();
        }
        "pause" => {
            conn.respond(seq, command, None);
            d.pause();
        }
        "tlaplus/gotoState" => {
            conn.respond(seq, command, None);
            d.goto_state(opt_i64(a, "variablesReference").unwrap_or(0));
        }
        "disconnect" => {
            d.disconnect();
            conn.respond(seq, command, None);
        }
        "terminate" => {
            d.terminate();
            conn.respond(seq, command, None);
        }
        // AbstractDebugger: print the request's name, answer with nothing.
        "source"
        | "loadedSources"
        | "goto"
        | "restart"
        | "setFunctionBreakpoints"
        | "dataBreakpointInfo"
        | "setDataBreakpoints"
        | "setInstructionBreakpoints"
        | "terminateThreads"
        | "modules"
        | "restartFrame"
        | "setExpression"
        | "stepInTargets"
        | "completions"
        | "readMemory"
        | "disassemble"
        | "breakpointLocations" => {
            let printed = match command {
                "source" => "SourceResponse",
                "setFunctionBreakpoints" => "setFunctionBreakpoint",
                "modules" => "ModulesResponse",
                c => c,
            };
            let mut o = std::io::stdout();
            let _ = writeln!(o, "{}", printed);
            let void = matches!(
                command,
                "goto" | "restart" | "terminateThreads" | "restartFrame"
            );
            conn.respond(seq, command, if void { None } else { Some(empty()) });
        }
        _ => conn.respond_error(seq, command, &format!("Unsupported request: {}", command)),
    }
}

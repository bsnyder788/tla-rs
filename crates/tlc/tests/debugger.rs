//! Hand ports of the TLC debugger's unit tests (`tlc2.debug.TLCDebuggerTest`,
//! `DebugTLCVariableTest`, `GetScopedIdentifiersTests`) and an end-to-end
//! test of the Debug Adapter Protocol server of the `tlc` binary.

mod common;

use std::sync::Arc;
use tlc::debug::frame::Frame;
use tlc::debug::var::DebugVar;
use tlc::debug::{Debugger, Rnd};
use tlc::value::{LazySet, Value};

// ------------------------------------------------------- TLCDebuggerTest

/// `TestTLCDebugger(n[, executionIsHalted])`: frames with ids 0..n (the top
/// has id n-1).
fn dbg_n(n: i32, halted: bool) -> Arc<Debugger> {
    let frames = (0..n).map(|i| Frame::test_frame(i, i as u64 + 1)).collect();
    Debugger::new_halted(frames, halted)
}

fn ids(d: &Arc<Debugger>, start: Option<i64>, levels: Option<i64>) -> Vec<i32> {
    d.stack_trace(start, levels)
        .0
        .iter()
        .map(|f| f.id)
        .collect()
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFrameWhileRunning`
#[test]
fn tlc_debugger_test_stack_frame_while_running() {
    // Debugger returns no stack frames when execution is not halted.
    assert_eq!(0, ids(&dbg_n(20, false), None, None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty() {
    assert_eq!(0, ids(&dbg_n(0, true), None, None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty2`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty2() {
    assert_eq!(0, ids(&dbg_n(0, true), None, Some(20)).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty3`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty3() {
    assert_eq!(0, ids(&dbg_n(0, true), Some(20), None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty4`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty4() {
    assert_eq!(0, ids(&dbg_n(0, true), Some(20), Some(20)).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty5`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty5() {
    assert_eq!(0, ids(&dbg_n(0, true), Some(-20), None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty6`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty6() {
    assert_eq!(0, ids(&dbg_n(0, true), None, Some(-20)).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationEmpty7`
#[test]
fn tlc_debugger_test_stack_frame_pagination_empty7() {
    assert_eq!(0, ids(&dbg_n(0, true), Some(-20), Some(-20)).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationLevelNull`
#[test]
fn tlc_debugger_test_stack_frame_pagination_level_null() {
    assert_eq!(1, ids(&dbg_n(1, true), None, None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationLevel0`
#[test]
fn tlc_debugger_test_stack_frame_pagination_level0() {
    // null and 0 map to all frames.
    assert_eq!(1, ids(&dbg_n(1, true), None, Some(0)).len());
    assert_eq!(1, ids(&dbg_n(1, true), None, None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationStartFrame0`
#[test]
fn tlc_debugger_test_stack_frame_pagination_start_frame0() {
    assert_eq!(1, ids(&dbg_n(1, true), Some(0), None).len());
    assert_eq!(1, ids(&dbg_n(1, true), None, None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationStartFrame1`
#[test]
fn tlc_debugger_test_stack_frame_pagination_start_frame1() {
    assert_eq!(0, ids(&dbg_n(1, true), Some(1), None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationStartFrameNegative`
#[test]
fn tlc_debugger_test_stack_frame_pagination_start_frame_negative() {
    assert_eq!(0, ids(&dbg_n(1, true), Some(-1), None).len());
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePagination`
#[test]
fn tlc_debugger_test_stack_frame_pagination() {
    let mut frames = ids(&dbg_n(20, true), None, None);
    assert_eq!(20, frames.len());
    frames.reverse(); // Re-reverse to make the loop simpler.
    for (i, f) in frames.iter().enumerate() {
        assert_eq!(i as i32, *f);
    }
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationsStartFrame1`
#[test]
fn tlc_debugger_test_stack_frame_paginations_start_frame1() {
    let mut frames = ids(&dbg_n(20, true), Some(1), None);
    assert_eq!(19, frames.len());
    frames.reverse();
    for (i, f) in frames.iter().enumerate() {
        assert_eq!(i as i32, *f);
    }
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationsStartFrameSubList`
#[test]
fn tlc_debugger_test_stack_frame_paginations_start_frame_sub_list() {
    let frames = ids(&dbg_n(20, true), Some(5), Some(5));
    assert_eq!(vec![14, 13, 12, 11, 10], frames);
}

/// Java: `tlc2.debug.TLCDebuggerTest#testStackFramePaginationsStartFrameOutOfRange`
#[test]
fn tlc_debugger_test_stack_frame_paginations_start_frame_out_of_range() {
    assert_eq!(0, ids(&dbg_n(20, true), Some(20), None).len());
}

// --------------------------------------------------- DebugTLCVariableTest

fn var_of(v: Value) -> DebugVar {
    let mut d = DebugVar::new("4711");
    d.tlc_value = Some(v);
    d
}

fn set(vs: Vec<Value>) -> Value {
    Value::set_enum(vs, false)
}

/// Java: `tlc2.debug.DebugTLCVariableTest#testFiniteEmptySetValue`
#[test]
fn debug_tlc_variable_test_finite_empty_set_value() {
    let mut rnd = Rnd::new();
    assert_eq!(0, var_of(set(vec![])).nested(&mut rnd).len());
}

/// Java: `tlc2.debug.DebugTLCVariableTest#testFiniteSetValue`
#[test]
fn debug_tlc_variable_test_finite_set_value() {
    let mut rnd = Rnd::new();
    let outer = var_of(set(vec![set(vec![])])).nested(&mut rnd);
    assert_eq!(1, outer.len());
    assert_eq!(0, outer[0].nested(&mut rnd).len());
}

/// Java: `tlc2.debug.DebugTLCVariableTest#testFiniteNestedValue`
#[test]
fn debug_tlc_variable_test_finite_nested_value() {
    let mut rnd = Rnd::new();
    let vars = var_of(set(vec![set(vec![Value::tuple(vec![
        Value::Int(0),
        Value::Int(1),
    ])])]))
    .nested(&mut rnd);
    assert_eq!(1, vars.len());
    let vars = vars[0].nested(&mut rnd);
    assert_eq!(1, vars.len());
    let vars = vars[0].nested(&mut rnd);
    assert_eq!(2, vars.len());
    for v in &vars {
        assert_eq!(0, v.nested(&mut rnd).len());
    }
}

/// Java: `tlc2.debug.DebugTLCVariableTest#testInfiniteValue`
#[test]
fn debug_tlc_variable_test_infinite_value() {
    let mut rnd = Rnd::new();
    assert_eq!(
        0,
        var_of(Value::lazy(LazySet::StringSet))
            .nested(&mut rnd)
            .len()
    );
}

// ----------------------------------------------- GetScopedIdentifiersTests

/// `GetScopedIdentifiersTests#test`: the identifiers in scope at the `TRUE`
/// that follows each input (at line 5, column 1).
/// Java: `tlc2.debug.GetScopedIdentifiersTests#test`
#[test]
fn get_scoped_identifiers_tests() {
    let cases: &[(&str, &str, &[&str])] = &[
        ("op ≜", "", &[]),
        ("op(i, j, k) ≜", "", &["j", "i", "k"]),
        ("op(i) ≜ ∀ j ∈ {} :", "", &["i", "j"]),
        ("op ≜ ∀ i, j ∈ {} :", "", &["i", "j"]),
        ("op ≜ ∀ ⟨i, j, k⟩ ∈ {} :", "", &["i", "j", "k"]),
        (
            "op(i, j) ≜ LET k == TRUE l == TRUE IN",
            "",
            &["i", "j", "k", "l"],
        ),
        ("op ≜ LET i(j, k) == ", " IN TRUE", &["i(_,_)", "j", "k"]),
        ("op ≜ LET RECURSIVE i i == TRUE IN", "", &["i"]),
        ("op ≜ LET i == TRUE j ==", " IN TRUE", &["i", "j"]),
        ("op(i) ≜ [j, k ∈ {} ↦", "]", &["i", "j", "k"]),
        ("op ≜ [⟨i, j, k⟩ ∈ {} ↦", "]", &["i", "j", "k"]),
        ("op(i, j) ≜ {k ∈ {} :", "}", &["i", "j", "k"]),
        (
            "RECURSIVE op(_, _) op(f(_,_), i) ≜ op(LAMBDA j, k : ",
            ", TRUE)",
            &["f(_,_)", "i", "j", "k"],
        ),
        ("op ≜ {⟨i, j, k⟩ ∈ {} : ", "}", &["i", "j", "k"]),
        ("op(i) ≜ {j ∈ {} : ", "}", &["i", "j"]),
        ("op ≜ {", ": i, j ∈ {}}", &["i", "j"]),
        ("op ≜ {", ": ⟨i, j, k⟩ ∈ {}}", &["i", "j", "k"]),
        // Java's test documents this as a bug to be fixed.
        ("op(_+_) ≜", "", &["+(_,_)"]),
    ];
    for (input, term, expected) in cases {
        let src = format!(
            "---- MODULE Test ----\nVARIABLE x\nCONSTANT y\n{}\nTRUE{}\n====",
            input, term
        );
        let actual = tlc::debug::expr::scoped_identifiers_of_source(&src, 5, 1, 5, 2)
            .unwrap_or_else(|e| panic!("{}: {}", input, e));
        let expected: std::collections::BTreeSet<String> =
            expected.iter().map(|s| s.to_string()).collect();
        assert_eq!(expected, actual, "{} TRUE {}", input, term);
    }
}

// ------------------------------------------- DAP over TCP (tlc binary)

mod dap_e2e {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpStream;
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};
    use tlc::json::Json;

    struct Client {
        out: TcpStream,
        r: BufReader<TcpStream>,
        seq: i64,
        pending: Vec<Json>,
    }

    impl Client {
        fn connect(port: u16) -> Client {
            let t0 = Instant::now();
            loop {
                if let Ok(s) = TcpStream::connect(("127.0.0.1", port)) {
                    s.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
                    return Client {
                        out: s.try_clone().unwrap(),
                        r: BufReader::new(s),
                        seq: 1,
                        pending: vec![],
                    };
                }
                assert!(t0.elapsed() < Duration::from_secs(60), "cannot connect");
                std::thread::sleep(Duration::from_millis(50));
            }
        }

        fn read(&mut self) -> (String, Json) {
            let mut len = 0usize;
            loop {
                let mut line = String::new();
                assert!(
                    self.r.read_line(&mut line).unwrap() > 0,
                    "connection closed"
                );
                let l = line.trim_end();
                if l.is_empty() {
                    break;
                }
                if let Some(v) = l.strip_prefix("Content-Length: ") {
                    len = v.parse().unwrap();
                }
            }
            let mut b = vec![0u8; len];
            self.r.read_exact(&mut b).unwrap();
            let s = String::from_utf8(b).unwrap();
            let j = Json::parse(&s).unwrap();
            (s, j)
        }

        /// Send a request; returns the raw response text and its JSON.
        fn request(&mut self, command: &str, args: &str) -> (String, Json) {
            let seq = self.seq;
            self.seq += 1;
            let msg = format!(
                "{{\"seq\":{},\"type\":\"request\",\"command\":\"{}\",\"arguments\":{}}}",
                seq, command, args
            );
            write!(self.out, "Content-Length: {}\r\n\r\n{}", msg.len(), msg).unwrap();
            self.out.flush().unwrap();
            loop {
                let (s, j) = self.read();
                if j.get("type").and_then(|t| t.as_str()) == Some("response")
                    && j.get("request_seq").and_then(|t| t.as_i64()) == Some(seq)
                {
                    return (s, j);
                }
                self.pending.push(j);
            }
        }

        fn event(&mut self, name: &str) -> Json {
            if let Some(i) = self
                .pending
                .iter()
                .position(|j| j.get("event").and_then(|e| e.as_str()) == Some(name))
            {
                return self.pending.remove(i);
            }
            loop {
                let (_, j) = self.read();
                if j.get("event").and_then(|e| e.as_str()) == Some(name) {
                    return j;
                }
                self.pending.push(j);
            }
        }
    }

    fn body(j: &Json) -> &Json {
        j.get("body").expect("body")
    }

    /// A front-end session with the `tlc` binary: initialize, launch,
    /// breakpoints, stack trace, scopes, variables, evaluate, stepping,
    /// continue and disconnect. The message shapes are those Java TLC sends
    /// (recorded from `tla2tools.jar` for the same spec).
    #[test]
    fn dap_session_with_tlc_binary() {
        let dir = super::common::base_path().join("debug");
        // `port=0`: TLC binds a free port itself and prints it. (A port
        // picked by the test and released before TLC binds it could be
        // taken by a concurrently started TLC -- e.g. another test's
        // `-debugger nosuspend,port=N,nohalt` -- which TLC silently ignores
        // like Java; the client then talked to the other TLC, which closed
        // the connection when it finished.)
        let meta = std::env::temp_dir().join(format!("tlc-dap-e2e-{}", std::process::id()));
        let mut child = Command::new(env!("CARGO_BIN_EXE_tlc"))
            .args([
                "-noGenerateSpecTE",
                "-metadir",
                &meta.to_string_lossy(),
                "-config",
                "Debug03.tla",
                "-debugger",
                "port=0",
                "Debug03.tla",
            ])
            .current_dir(&dir)
            .stdout(Stdio::piped())
            .spawn()
            .expect("tlc binary");
        /// Kill TLC if the test fails.
        struct Kill(Option<std::process::Child>);
        impl Drop for Kill {
            fn drop(&mut self) {
                if let Some(c) = self.0.as_mut() {
                    let _ = c.kill();
                }
            }
        }
        // Read the port from "Debugger is listening on 0.0.0.0/0.0.0.0:<port>"
        // and keep draining TLC's output.
        let out = child.stdout.take().expect("stdout");
        let mut child = Kill(Some(child));
        let (tx, rx) = std::sync::mpsc::channel();
        let reader = std::thread::spawn(move || {
            let mut all = String::new();
            for line in BufReader::new(out).lines().map_while(Result::ok) {
                if let Some(p) = line.strip_prefix("Debugger is listening on 0.0.0.0/0.0.0.0:") {
                    let _ = tx.send(p.trim().parse::<u16>().ok());
                }
                all.push_str(&line);
                all.push('\n');
            }
            all
        });
        let port = rx
            .recv_timeout(Duration::from_secs(120))
            .ok()
            .flatten()
            .expect("TLC did not print the debugger's port");
        let mut c = Client::connect(port);
        let (raw, _) = c.request(
            "initialize",
            "{\"clientID\":\"test\",\"adapterID\":\"tlaplus\",\"linesStartAt1\":true}",
        );
        // Java (lsp4j/Gson): the capabilities in their declaration order,
        // TLCCapabilities' supportsGotoState first; HTML-safe escaping.
        assert!(
            raw.starts_with("{\"type\":\"response\",\"seq\":"),
            "{}",
            raw
        );
        let caps = raw.split("\"body\":").nth(1).unwrap();
        assert_eq!(
            "{\"supportsGotoState\":false,\"supportsFunctionBreakpoints\":false,\"supportsConditionalBreakpoints\":true,\"supportsHitConditionalBreakpoints\":true,\"supportsEvaluateForHovers\":true,\"exceptionBreakpointFilters\":[{\"filter\":\"ExceptionBreakpointsFilter\",\"label\":\"Halt (break) on exceptions\",\"description\":\"TLC will halt when it encounters a silly expression\",\"default\":true},{\"filter\":\"UnsatisfiedBreakpointsFilter\",\"label\":\"Halt (break) on unsatisfied\",\"description\":\"TLC will halt when a successor state does not satisfy the next-state relation.\",\"default\":false,\"supportsCondition\":true,\"conditionDescription\":\"A constant, state, or action level formula\"},{\"filter\":\"SpecBreakpointsFilter\",\"label\":\"Halt (break) after Init and Next\",\"description\":\"TLC will halt after initial- and next-states have been generated.\",\"default\":false,\"supportsCondition\":true,\"conditionDescription\":\"Init: constant or state formula. Next: constant, state, or action-level formula.\"}],\"supportsStepBack\":true,\"supportsGotoTargetsRequest\":false,\"supportsValueFormattingOptions\":false,\"supportsExceptionInfoRequest\":false,\"supportsLogPoints\":false,\"supportsTerminateRequest\":true,\"supportsDataBreakpoints\":false,\"supportsDisassembleRequest\":false,\"supportsClipboardContext\":true,\"supportsSteppingGranularity\":false,\"supportsInstructionBreakpoints\":false,\"supportsExceptionFilterOptions\":true}}",
            caps
        );
        let (raw, _) = c.request("launch", "{}");
        assert!(
            raw.ends_with("\"command\":\"launch\",\"success\":true}"),
            "{}",
            raw
        );
        c.event("initialized");
        c.event("stopped");
        let (raw, _) = c.request(
            "setBreakpoints",
            "{\"source\":{\"name\":\"Debug03.tla\",\"path\":\"/x/Debug03.tla\"},\"breakpoints\":[{\"line\":11}]}",
        );
        assert!(
            raw.ends_with("\"body\":{\"breakpoints\":[{\"id\":0,\"verified\":true,\"source\":{\"name\":\"Debug03.tla\",\"path\":\"/x/Debug03.tla\"},\"line\":11}]}}"),
            "{}",
            raw
        );
        let (raw, _) = c.request(
            "setExceptionBreakpoints",
            "{\"filters\":[],\"filterOptions\":[{\"filterId\":\"ExceptionBreakpointsFilter\"}]}",
        );
        assert!(raw.ends_with("\"success\":true,\"body\":{}}"), "{}", raw);
        c.request("configurationDone", "{}");
        let (raw, _) = c.request("threads", "{}");
        assert!(
            raw.ends_with("\"body\":{\"threads\":[{\"id\":0,\"name\":\"worker\"}]}}"),
            "{}",
            raw
        );
        // TLC suspends at the first frame (Init).
        let t0 = Instant::now();
        let frames = loop {
            let (_, j) = c.request("stackTrace", "{\"threadId\":0}");
            let f = body(&j)
                .get("stackFrames")
                .unwrap()
                .as_array()
                .unwrap()
                .to_vec();
            if !f.is_empty() {
                break f;
            }
            assert!(t0.elapsed() < Duration::from_secs(60));
            std::thread::sleep(Duration::from_millis(20));
        };
        let top = &frames[0];
        assert_eq!(
            Some("line 7, col 5 to line 7, col 14 of module Debug03"),
            top.get("name").and_then(|n| n.as_str())
        );
        assert_eq!(Some(7), top.get("line").and_then(|n| n.as_i64()));
        assert_eq!(Some(15), top.get("endColumn").and_then(|n| n.as_i64()));
        let src = top.get("source").unwrap();
        assert_eq!(Some("Debug03"), src.get("name").and_then(|n| n.as_str()));
        assert!(src
            .get("path")
            .and_then(|p| p.as_str())
            .unwrap()
            .ends_with("Debug03.tla"));
        // Continue to the breakpoint on line 11 (x' \in 1..9 in Next).
        c.request("continue", "{\"threadId\":0}");
        // A `stopped` event of the earlier halt at Init may still be queued
        // (TLC sends one after `launch` and one when it halts), so wait for a
        // `stopped` after which TLC actually reports frames again.
        let t0 = Instant::now();
        let frames = loop {
            c.event("stopped");
            let (_, j) = c.request("stackTrace", "{\"threadId\":0}");
            let f = body(&j)
                .get("stackFrames")
                .unwrap()
                .as_array()
                .unwrap()
                .to_vec();
            if !f.is_empty() {
                break f;
            }
            assert!(t0.elapsed() < Duration::from_secs(60), "TLC did not halt");
        };
        let top = frames[0].clone();
        assert_eq!(Some(11), top.get("line").and_then(|n| n.as_i64()));
        let fid = top.get("id").and_then(|n| n.as_i64()).unwrap();
        let (_, j) = c.request("scopes", &format!("{{\"frameId\":{}}}", fid));
        let scopes = body(&j).get("scopes").unwrap().as_array().unwrap().to_vec();
        let names: Vec<&str> = scopes
            .iter()
            .map(|s| s.get("name").unwrap().as_str().unwrap())
            .collect();
        assert_eq!(vec!["Action", "Trace"], names);
        let vr = scopes[0]
            .get("variablesReference")
            .and_then(|v| v.as_i64())
            .unwrap();
        let (raw, j) = c.request("variables", &format!("{{\"variablesReference\":{}}}", vr));
        let vars = body(&j)
            .get("variables")
            .unwrap()
            .as_array()
            .unwrap()
            .to_vec();
        assert_eq!(1, vars.len());
        assert!(raw.contains("\"__vscodeVariableMenuContext\":\"state\",\"name\":\"2: \\u003cNext line 10, col 5 to line 11, col 18 of module Debug03\\u003e\""), "{}", raw);
        let (_, j) = c.request(
            "evaluate",
            &format!(
                "{{\"expression\":\"x + 1\",\"frameId\":{},\"context\":\"repl\"}}",
                fid
            ),
        );
        assert_eq!(Some("1"), body(&j).get("result").and_then(|r| r.as_str()));
        // Step in and out.
        c.request("stepIn", "{\"threadId\":0}");
        c.event("stopped");
        c.request("stepOut", "{\"threadId\":0}");
        c.event("stopped");
        let (raw, _) = c.request("disconnect", "{}");
        assert!(
            raw.ends_with("\"command\":\"disconnect\",\"success\":true}"),
            "{}",
            raw
        );
        let status = child.0.take().unwrap().wait().unwrap();
        assert!(status.success(), "{:?}", status);
        let stdout = reader.join().unwrap();
        assert!(stdout.contains(&format!(
            "Debugger is listening on 0.0.0.0/0.0.0.0:{}",
            port
        )));
        assert!(stdout.contains("Model checking completed. No error has been found."));
        let _ = std::fs::remove_dir_all(&meta);
    }
}

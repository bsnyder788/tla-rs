//! The TCP protocol that replaces Java's RMI between the distributed TLC
//! server, its workers and the fingerprint-set servers.
//!
//! Every message is a frame: a big-endian `u32` length followed by that
//! many bytes. The first frame a client sends on a new connection is a
//! hello (`"TLCD"`, protocol version, role, role-specific data); the server
//! answers with a status byte ([`HELLO_OK`], [`HELLO_NOT_BOUND`] while the
//! server computes its initial states and workers cannot register yet, or
//! [`HELLO_ERROR`] and a message). After that, a connection carries
//! requests (one tag byte and arguments) and replies (a status byte,
//! [`OK`] and the result or [`ERR`] and a message), strictly alternating.
//! Integers are big-endian (Java's `DataOutputStream`); states are written
//! with `.vos` ([`crate::vos::ValueOutputStream::wire`]): their level, trace
//! location and variable values.

use crate::varc::VArc;
use crate::distributed::app::{PState, TLCState};
use crate::value::Value;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};

pub const MAGIC: &[u8; 4] = b"TLCD";
pub const VERSION: u32 = 1;

// Roles (hello).
/// A worker process's connection for the server's `TLCServerRMI` methods
/// (spec, files, intern table, fingerprint-set manager, `isDone`).
pub const ROLE_CONTROL: u8 = 1;
/// `TLCServerRMI.registerWorker`: the connection then carries the server's
/// calls of the worker's `TLCWorkerRMI` methods.
pub const ROLE_WORKER: u8 = 2;
/// Calls of `FPSetRMI` methods.
pub const ROLE_FPSET: u8 = 3;
/// `TLCServerRMI.registerFPSet`.
pub const ROLE_FPSET_REGISTER: u8 = 4;

pub const HELLO_OK: u8 = 0;
pub const HELLO_NOT_BOUND: u8 = 1;
pub const HELLO_ERROR: u8 = 2;

pub const OK: u8 = 0;
pub const ERR: u8 = 1;

// Control requests (TLCServerRMI, InternRMI).
pub const C_IRRED_POLY: u8 = 1;
pub const C_SPEC: u8 = 2;
pub const C_FILES: u8 = 3;
pub const C_INTERN: u8 = 4;
pub const C_FPSET_MANAGER: u8 = 5;
pub const C_IS_DONE: u8 = 6;

// Worker requests (TLCWorkerRMI), sent by the server.
pub const W_NEXT_STATES: u8 = 1;
pub const W_IS_ALIVE: u8 = 2;
pub const W_EXIT: u8 = 3;
pub const W_CACHE_RATIO: u8 = 4;

// Replies to W_NEXT_STATES.
pub const R_RESULT: u8 = 0;
/// A `WorkerException`.
pub const R_WORKER_EXCEPTION: u8 = 1;
/// A `RemoteException` (out of memory, rejected execution).
pub const R_REMOTE: u8 = 2;

// Fingerprint-set requests (FPSetRMI).
pub const F_PUT: u8 = 1;
pub const F_CONTAINS: u8 = 2;
pub const F_PUT_BLOCK: u8 = 3;
pub const F_CONTAINS_BLOCK: u8 = 4;
pub const F_SIZE: u8 = 5;
pub const F_STATES_SEEN: u8 = 6;
pub const F_CHECK_FPS: u8 = 7;
pub const F_CHECK_INVARIANT: u8 = 8;
pub const F_BEGIN_CHKPT: u8 = 9;
pub const F_COMMIT_CHKPT: u8 = 10;
pub const F_RECOVER: u8 = 11;
pub const F_CLOSE: u8 = 12;
pub const F_EXIT: u8 = 13;

/// A message being built.
#[derive(Default)]
pub struct Out {
    pub buf: Vec<u8>,
}

impl Out {
    pub fn new(tag: u8) -> Out {
        Out { buf: vec![tag] }
    }
    pub fn u8(&mut self, x: u8) -> &mut Self {
        self.buf.push(x);
        self
    }
    pub fn bool(&mut self, x: bool) -> &mut Self {
        self.u8(x as u8)
    }
    pub fn i32(&mut self, x: i32) -> &mut Self {
        self.buf.extend_from_slice(&x.to_be_bytes());
        self
    }
    pub fn i64(&mut self, x: i64) -> &mut Self {
        self.buf.extend_from_slice(&x.to_be_bytes());
        self
    }
    pub fn u64(&mut self, x: u64) -> &mut Self {
        self.buf.extend_from_slice(&x.to_be_bytes());
        self
    }
    pub fn f64(&mut self, x: f64) -> &mut Self {
        self.u64(x.to_bits())
    }
    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.i32(b.len() as i32);
        self.buf.extend_from_slice(b);
        self
    }
    pub fn str(&mut self, s: &str) -> &mut Self {
        self.bytes(s.as_bytes())
    }
    pub fn u64s(&mut self, v: &[u64]) -> &mut Self {
        self.i32(v.len() as i32);
        self.buf.reserve(v.len() * 8);
        for x in v {
            self.buf.extend_from_slice(&x.to_be_bytes());
        }
        self
    }
    pub fn bits(&mut self, b: &crate::distributed::fp::BitVector) -> &mut Self {
        self.i32(b.len() as i32);
        self.i32(b.words().len() as i32);
        for w in b.words() {
            self.buf.extend_from_slice(&w.to_be_bytes());
        }
        self
    }
    pub fn states(&mut self, states: &[TLCState]) -> io::Result<&mut Self> {
        let mut vos = crate::vos::ValueOutputStream::wire();
        vos.write_int(states.len() as i32);
        for s in states {
            vos.write_int(s.level as i32);
            vos.write_long(s.uid as i64);
            for v in s.vals.iter() {
                vos.write_value(v)?;
            }
        }
        let b = vos.into_bytes();
        Ok(self.bytes(&b))
    }
    pub fn pstate(&mut self, s: Option<&PState>) -> io::Result<&mut Self> {
        let Some(s) = s else {
            return Ok(self.bool(false));
        };
        self.bool(true);
        let mut vos = crate::vos::ValueOutputStream::wire();
        vos.write_int(s.level as i32);
        vos.write_int(s.vals.len() as i32);
        for v in &s.vals {
            match v {
                Some(v) => {
                    vos.write_boolean(true);
                    vos.write_value(v)?;
                }
                None => vos.write_boolean(false),
            }
        }
        let b = vos.into_bytes();
        Ok(self.bytes(&b))
    }
}

/// A message being read.
pub struct In<'a> {
    b: &'a [u8],
    pos: usize,
}

fn short() -> io::Error {
    io::Error::new(io::ErrorKind::UnexpectedEof, "truncated message")
}

impl<'a> In<'a> {
    pub fn new(b: &'a [u8]) -> In<'a> {
        In { b, pos: 0 }
    }
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if self.pos + n > self.b.len() {
            return Err(short());
        }
        let s = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }
    pub fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }
    pub fn bool(&mut self) -> io::Result<bool> {
        Ok(self.u8()? != 0)
    }
    pub fn i32(&mut self) -> io::Result<i32> {
        Ok(i32::from_be_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub fn i64(&mut self) -> io::Result<i64> {
        Ok(i64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn f64(&mut self) -> io::Result<f64> {
        Ok(f64::from_bits(self.u64()?))
    }
    fn len(&mut self) -> io::Result<usize> {
        let n = self.i32()?;
        if n < 0 {
            return Err(io::Error::other("negative length"));
        }
        Ok(n as usize)
    }
    pub fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let n = self.len()?;
        self.take(n)
    }
    pub fn str(&mut self) -> io::Result<String> {
        let b = self.bytes()?;
        String::from_utf8(b.to_vec()).map_err(io::Error::other)
    }
    pub fn u64s(&mut self) -> io::Result<Vec<u64>> {
        let n = self.len()?;
        let b = self.take(n.checked_mul(8).ok_or_else(short)?)?;
        Ok(b.as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_be_bytes(*c))
            .collect())
    }
    pub fn bits(&mut self) -> io::Result<crate::distributed::fp::BitVector> {
        let len = self.len()?;
        let nw = self.len()?;
        let mut words = Vec::with_capacity(nw);
        for _ in 0..nw {
            words.push(self.u64()?);
        }
        crate::distributed::fp::BitVector::from_words(len, words)
    }
    pub fn states(&mut self, nvars: usize) -> io::Result<Vec<TLCState>> {
        let b = self.bytes()?;
        let mut vis = crate::vos::ValueInputStream::wire(b.to_vec());
        let n = vis.read_int()?;
        let mut out = Vec::with_capacity(n.max(0) as usize);
        for _ in 0..n {
            let level = vis.read_int()? as u32;
            let uid = vis.read_long()? as u64;
            let mut vals = Vec::with_capacity(nvars);
            for _ in 0..nvars {
                vals.push(vis.read_external()?);
            }
            out.push(TLCState {
                vals: VArc::new(vals),
                level,
                uid,
            });
        }
        Ok(out)
    }
    pub fn pstate(&mut self) -> io::Result<Option<PState>> {
        if !self.bool()? {
            return Ok(None);
        }
        let b = self.bytes()?;
        let mut vis = crate::vos::ValueInputStream::wire(b.to_vec());
        let level = vis.read_int()? as u32;
        let n = vis.read_int()?;
        let mut vals: Vec<Option<Value>> = Vec::with_capacity(n.max(0) as usize);
        for _ in 0..n {
            vals.push(if vis.read_boolean()? {
                Some(vis.read_external()?)
            } else {
                None
            });
        }
        Ok(Some(PState { vals, level }))
    }
}

/// A connection: buffered, framed messages.
pub struct Conn {
    r: BufReader<TcpStream>,
    w: BufWriter<TcpStream>,
}

impl Conn {
    pub fn new(s: TcpStream) -> io::Result<Conn> {
        let _ = s.set_nodelay(true);
        Ok(Conn {
            r: BufReader::with_capacity(1 << 16, s.try_clone()?),
            w: BufWriter::with_capacity(1 << 16, s),
        })
    }

    pub fn connect(addr: impl ToSocketAddrs) -> io::Result<Conn> {
        Conn::new(TcpStream::connect(addr)?)
    }

    pub fn stream(&self) -> &TcpStream {
        self.w.get_ref()
    }

    pub fn send(&mut self, payload: &[u8]) -> io::Result<()> {
        let n = u32::try_from(payload.len()).map_err(|_| io::Error::other("message too large"))?;
        self.w.write_all(&n.to_be_bytes())?;
        self.w.write_all(payload)?;
        self.w.flush()
    }

    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        let mut n = [0u8; 4];
        self.r.read_exact(&mut n)?;
        let n = u32::from_be_bytes(n) as usize;
        let mut b = vec![0u8; n];
        self.r.read_exact(&mut b)?;
        Ok(b)
    }

    /// Send a request and receive its reply: `Ok(Ok(result))` for [`OK`],
    /// `Ok(Err(message))` for an error the peer reported ([`ERR`]).
    pub fn call(&mut self, req: &Out) -> io::Result<Result<Vec<u8>, String>> {
        self.send(&req.buf)?;
        let r = self.recv()?;
        match r.first() {
            Some(&OK) => Ok(Ok(r[1..].to_vec())),
            Some(&ERR) => Ok(Err(In::new(&r[1..]).str()?)),
            _ => Err(io::Error::other("malformed reply")),
        }
    }

    /// [`call`](Self::call), with a peer-reported error as an `io::Error`.
    pub fn call_ok(&mut self, req: &Out) -> io::Result<Vec<u8>> {
        self.call(req)?.map_err(io::Error::other)
    }

    /// Reply to a request.
    pub fn reply(&mut self, r: Result<Out, String>) -> io::Result<()> {
        match r {
            Ok(o) => {
                let mut b = Vec::with_capacity(o.buf.len() + 1);
                b.push(OK);
                b.extend_from_slice(&o.buf);
                self.send(&b)
            }
            Err(m) => {
                let mut o = Out::new(ERR);
                o.str(&m);
                self.send(&o.buf)
            }
        }
    }

    /// Client side of the hello: returns the server's status and message.
    pub fn hello(&mut self, role: u8, data: &[u8]) -> io::Result<(u8, String)> {
        let mut o = Out::default();
        o.buf.extend_from_slice(MAGIC);
        o.i32(VERSION as i32).u8(role);
        o.buf.extend_from_slice(data);
        self.send(&o.buf)?;
        let r = self.recv()?;
        let mut i = In::new(&r);
        let st = i.u8()?;
        let msg = if st == HELLO_ERROR {
            i.str()?
        } else {
            String::new()
        };
        Ok((st, msg))
    }

    /// Server side of the hello: the client's role and its data.
    pub fn accept_hello(&mut self) -> io::Result<(u8, Vec<u8>)> {
        let b = self.recv()?;
        if b.len() < 9 || &b[..4] != MAGIC {
            return Err(io::Error::other("not a distributed TLC peer"));
        }
        let v = u32::from_be_bytes(b[4..8].try_into().unwrap());
        if v != VERSION {
            let mut o = Out::new(HELLO_ERROR);
            o.str(&format!(
                "protocol version {} not supported (expected {})",
                v, VERSION
            ));
            let _ = self.send(&o.buf);
            return Err(io::Error::other("protocol version mismatch"));
        }
        Ok((b[8], b[9..].to_vec()))
    }

    pub fn hello_reply(&mut self, status: u8, msg: &str) -> io::Result<()> {
        let mut o = Out::new(status);
        if status == HELLO_ERROR {
            o.str(msg);
        }
        self.send(&o.buf)
    }

    pub fn shutdown(&self) {
        let _ = self.w.get_ref().shutdown(std::net::Shutdown::Both);
    }
}

//! Fingerprint sets of distributed TLC: `tlc2.tool.distributed.fp`
//! (`FPSetRMI`, `IFPSetManager`, `FPSetManager`, `DynamicFPSetManager`,
//! `NonDistributedFPSetManager`, the callables, `DistributedFPSet`) and the
//! parts of `tlc2.tool.fp.FPSet` and `tlc2.util.BitVector` they use.

use crate::distributed::wire::{self, Conn, In, Out};
use crate::ec;
use crate::mp;
use std::io;
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};

// ------------------------------------------------------------ BitVector

/// `tlc2.util.BitVector`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitVector {
    len: usize,
    words: Vec<u64>,
}

impl BitVector {
    /// `new BitVector(len)`: all bits clear.
    pub fn new(len: usize) -> BitVector {
        BitVector {
            len,
            words: vec![0; len.div_ceil(64)],
        }
    }

    /// `new BitVector(len, true)`: all bits set.
    pub fn all_set(len: usize) -> BitVector {
        let mut b = BitVector::new(len);
        for i in 0..len {
            b.set(i);
        }
        b
    }

    pub(crate) fn from_words(len: usize, words: Vec<u64>) -> io::Result<BitVector> {
        if words.len() != len.div_ceil(64) {
            return Err(io::Error::other("malformed bit vector"));
        }
        Ok(BitVector { len, words })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(crate) fn words(&self) -> &[u64] {
        &self.words
    }

    pub fn set(&mut self, i: usize) {
        self.words[i / 64] |= 1 << (i % 64);
    }

    pub fn get(&self, i: usize) -> bool {
        self.words[i / 64] & (1 << (i % 64)) != 0
    }

    /// `trueCnt()`.
    pub fn true_cnt(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// `BitVector.Iter`: the indices of the set bits in ascending order.
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.len).filter(|&i| self.get(i))
    }
}

// ------------------------------------------------------------ FPSetRMI

/// `tlc2.tool.distributed.fp.FPSetRMI`. The `*_block` methods return a
/// bit vector whose set bits mark the fingerprints that were *not* in the
/// set.
pub trait FpSetRmi: Send + Sync {
    fn put(&self, fp: u64) -> io::Result<bool>;
    fn contains(&self, fp: u64) -> io::Result<bool>;
    fn put_block(&self, fps: &[u64]) -> io::Result<BitVector> {
        let mut bv = BitVector::new(fps.len());
        for (i, &fp) in fps.iter().enumerate() {
            if !self.put(fp)? {
                bv.set(i);
            }
        }
        Ok(bv)
    }
    fn contains_block(&self, fps: &[u64]) -> io::Result<BitVector>;
    fn size(&self) -> io::Result<u64>;
    /// `getStatesSeen()`: fingerprints looked up with `containsBlock`.
    fn states_seen(&self) -> io::Result<u64>;
    /// The minimum distance between two fingerprints (`checkFPs`).
    fn check_fps(&self) -> io::Result<i64>;
    fn check_invariant(&self) -> io::Result<bool>;
    /// `beginChkpt(filename)` (`None`: `beginChkpt()`).
    fn begin_chkpt(&self, fname: Option<&str>) -> io::Result<()>;
    fn commit_chkpt(&self, fname: Option<&str>) -> io::Result<()>;
    /// `recover(filename)`.
    fn recover(&self, fname: &str) -> io::Result<()>;
    /// `recover(TLCTrace)`: re-insert the trace's fingerprints.
    fn recover_fps(&self, fps: &mut dyn Iterator<Item = u64>) -> io::Result<()> {
        for fp in fps {
            if self.put(fp)? {
                return Err(io::Error::other("SYSTEM_CHECKPOINT_RECOVERY_CORRUPT"));
            }
        }
        Ok(())
    }
    fn close(&self) -> io::Result<()> {
        Ok(())
    }
    /// `exit(cleanup)`.
    fn exit(&self, cleanup: bool) -> io::Result<()>;
    /// `toString()`.
    fn name(&self) -> String;
}

/// An in-memory fingerprint set (the port's counterpart of the disk-based
/// `MultiFPSet` of `MSBDiskFPSet`s Java uses). `fpbits` leftmost bits select
/// the nested set (`MultiFPSet`), which matters only for `checkFPs`.
pub struct MemFpSet {
    shards: crate::parallel::FpShards,
    size: AtomicU64,
    states_seen: AtomicU64,
    fpbits: u32,
    /// The metadata directory (checkpoints, `exit(true)` deletes it).
    metadir: Option<PathBuf>,
    /// `DistributedFPSet`: woken by `exit` (`FPSet.exit`).
    exit_signal: Option<Arc<(Mutex<bool>, Condvar)>>,
}

impl Default for MemFpSet {
    fn default() -> Self {
        MemFpSet::new(1, None)
    }
}

impl MemFpSet {
    pub fn new(fpbits: u32, metadir: Option<PathBuf>) -> MemFpSet {
        MemFpSet {
            shards: crate::parallel::FpShards::from_set(Default::default()),
            size: AtomicU64::new(0),
            states_seen: AtomicU64::new(0),
            fpbits,
            metadir,
            exit_signal: None,
        }
    }

    pub fn all(&self) -> Vec<u64> {
        self.shards.all()
    }

    fn chkpt_path(&self, fname: &str, ext: &str) -> Option<PathBuf> {
        self.metadir
            .as_ref()
            .map(|d| d.join(format!("{}.fp{}", fname, ext)))
    }
}

impl FpSetRmi for MemFpSet {
    fn put(&self, fp: u64) -> io::Result<bool> {
        let new = self.shards.insert(fp);
        if new {
            self.size.fetch_add(1, Ordering::Relaxed);
        }
        Ok(!new)
    }
    fn contains(&self, fp: u64) -> io::Result<bool> {
        Ok(self.shards.contains(fp))
    }
    fn contains_block(&self, fps: &[u64]) -> io::Result<BitVector> {
        self.states_seen
            .fetch_add(fps.len() as u64, Ordering::Relaxed);
        let mut bv = BitVector::new(fps.len());
        for (i, &fp) in fps.iter().enumerate() {
            if !self.shards.contains(fp) {
                bv.set(i);
            }
        }
        Ok(bv)
    }
    fn size(&self) -> io::Result<u64> {
        Ok(self.size.load(Ordering::Relaxed))
    }
    fn states_seen(&self) -> io::Result<u64> {
        Ok(self.states_seen.load(Ordering::Relaxed))
    }
    /// `MultiFPSet.checkFPs`: the minimum of the nested sets' minimum
    /// distances between their (63-bit) fingerprints.
    fn check_fps(&self) -> io::Result<i64> {
        let mut fps = self.shards.all();
        let key = |fp: u64| -> (u64, u64) {
            let nested = if self.fpbits == 0 {
                0
            } else {
                fp >> (64 - self.fpbits)
            };
            (nested, fp & 0x7FFF_FFFF_FFFF_FFFF)
        };
        fps.sort_unstable_by_key(|&fp| key(fp));
        let mut dis = i64::MAX;
        for w in fps.windows(2) {
            let (a, b) = (key(w[0]), key(w[1]));
            if a.0 == b.0 {
                dis = dis.min((b.1 - a.1) as i64);
            }
        }
        Ok(dis)
    }
    fn check_invariant(&self) -> io::Result<bool> {
        Ok(true)
    }
    fn begin_chkpt(&self, fname: Option<&str>) -> io::Result<()> {
        // beginChkpt(): nothing; the trace recovers the set (see recover_fps).
        let Some(p) = fname.and_then(|f| self.chkpt_path(f, ".tmp")) else {
            return Ok(());
        };
        let mut fps = self.shards.all();
        fps.sort_unstable();
        let mut out = crate::checkpoint::DataOut::default();
        for fp in fps {
            out.write_long(fp as i64);
        }
        std::fs::write(p, out.buf)
    }
    fn commit_chkpt(&self, fname: Option<&str>) -> io::Result<()> {
        let (Some(tmp), Some(chk)) = (
            fname.and_then(|f| self.chkpt_path(f, ".tmp")),
            fname.and_then(|f| self.chkpt_path(f, ".chkpt")),
        ) else {
            return Ok(());
        };
        std::fs::rename(tmp, chk)
    }
    fn recover(&self, fname: &str) -> io::Result<()> {
        let p = self
            .chkpt_path(fname, ".chkpt")
            .ok_or_else(|| io::Error::other("no metadata directory"))?;
        let b = crate::checkpoint::read_file(&p)?;
        let mut i = crate::checkpoint::DataIn::new(&b);
        while !i.at_eof() {
            self.put(i.read_long()? as u64)?;
        }
        Ok(())
    }
    fn exit(&self, cleanup: bool) -> io::Result<()> {
        // DiskFPSet.exit (then System.exit(0)).
        if cleanup {
            if let Some(d) = &self.metadir {
                let _ = std::fs::remove_dir_all(d);
            }
        }
        mp::print_message(ec::TLC_FP_COMPLETED, &[crate::distributed::hostname()]);
        // FPSet.exit: wake DistributedFPSet's reporting loop (which ends
        // the process).
        if let Some(sig) = &self.exit_signal {
            *sig.0.lock().unwrap() = true;
            sig.1.notify_all();
        }
        Ok(())
    }
    fn name(&self) -> String {
        format!("MemFpSet@{:x}", self as *const _ as usize)
    }
}

/// A fingerprint set in another process (an RMI stub of `FPSetRMI`).
pub struct RemoteFpSet {
    addr: String,
    pool: Mutex<Vec<Conn>>,
}

impl RemoteFpSet {
    pub fn new(addr: &str) -> RemoteFpSet {
        RemoteFpSet {
            addr: addr.to_string(),
            pool: Mutex::new(vec![]),
        }
    }

    pub fn addr(&self) -> &str {
        &self.addr
    }

    fn call(&self, req: &Out) -> io::Result<Vec<u8>> {
        let pooled = self.pool.lock().unwrap().pop();
        let mut c = match pooled {
            Some(c) => c,
            None => {
                let mut c = Conn::connect(self.addr.as_str()).map_err(|e| {
                    io::Error::new(
                        e.kind(),
                        format!(
                            "Connection refused to host: {}; nested exception is: \n\tjava.net.ConnectException: {}",
                            self.addr, e
                        ),
                    )
                })?;
                let (st, msg) = c.hello(wire::ROLE_FPSET, &[])?;
                if st != wire::HELLO_OK {
                    return Err(io::Error::other(msg));
                }
                c
            }
        };
        let r = c.call_ok(req)?;
        self.pool.lock().unwrap().push(c);
        Ok(r)
    }

    fn call_bool(&self, req: &Out) -> io::Result<bool> {
        In::new(&self.call(req)?).bool()
    }

    fn call_long(&self, req: &Out) -> io::Result<i64> {
        In::new(&self.call(req)?).i64()
    }
}

fn name_req(tag: u8, fname: Option<&str>) -> Out {
    let mut o = Out::new(tag);
    match fname {
        Some(f) => o.bool(true).str(f),
        None => o.bool(false),
    };
    o
}

impl FpSetRmi for RemoteFpSet {
    fn put(&self, fp: u64) -> io::Result<bool> {
        self.call_bool(Out::new(wire::F_PUT).u64(fp))
    }
    fn contains(&self, fp: u64) -> io::Result<bool> {
        self.call_bool(Out::new(wire::F_CONTAINS).u64(fp))
    }
    fn put_block(&self, fps: &[u64]) -> io::Result<BitVector> {
        In::new(&self.call(Out::new(wire::F_PUT_BLOCK).u64s(fps))?).bits()
    }
    fn contains_block(&self, fps: &[u64]) -> io::Result<BitVector> {
        In::new(&self.call(Out::new(wire::F_CONTAINS_BLOCK).u64s(fps))?).bits()
    }
    fn size(&self) -> io::Result<u64> {
        Ok(self.call_long(&Out::new(wire::F_SIZE))? as u64)
    }
    fn states_seen(&self) -> io::Result<u64> {
        Ok(self.call_long(&Out::new(wire::F_STATES_SEEN))? as u64)
    }
    fn check_fps(&self) -> io::Result<i64> {
        self.call_long(&Out::new(wire::F_CHECK_FPS))
    }
    fn check_invariant(&self) -> io::Result<bool> {
        self.call_bool(&Out::new(wire::F_CHECK_INVARIANT))
    }
    fn begin_chkpt(&self, fname: Option<&str>) -> io::Result<()> {
        self.call(&name_req(wire::F_BEGIN_CHKPT, fname)).map(|_| ())
    }
    fn commit_chkpt(&self, fname: Option<&str>) -> io::Result<()> {
        self.call(&name_req(wire::F_COMMIT_CHKPT, fname))
            .map(|_| ())
    }
    fn recover(&self, fname: &str) -> io::Result<()> {
        self.call(&name_req(wire::F_RECOVER, Some(fname)))
            .map(|_| ())
    }
    fn close(&self) -> io::Result<()> {
        self.call(&Out::new(wire::F_CLOSE)).map(|_| ())
    }
    fn exit(&self, cleanup: bool) -> io::Result<()> {
        self.call(Out::new(wire::F_EXIT).bool(cleanup)).map(|_| ())
    }
    fn name(&self) -> String {
        format!("FPSetRMI[{}]", self.addr)
    }
}

/// Serve `FPSetRMI` calls on `c` (until the peer disconnects or `exit`).
pub fn serve_fpset(mut c: Conn, set: &dyn FpSetRmi) -> io::Result<()> {
    loop {
        let req = match c.recv() {
            Ok(r) => r,
            Err(_) => return Ok(()),
        };
        let mut i = In::new(&req);
        let tag = i.u8()?;
        let fname = |i: &mut In| -> io::Result<Option<String>> {
            Ok(if i.bool()? { Some(i.str()?) } else { None })
        };
        let err = |e: io::Error| e.to_string();
        let r: Result<Out, String> = match tag {
            wire::F_PUT => set
                .put(i.u64()?)
                .map(|b| {
                    let mut o = Out::default();
                    o.bool(b);
                    o
                })
                .map_err(err),
            wire::F_CONTAINS => set
                .contains(i.u64()?)
                .map(|b| {
                    let mut o = Out::default();
                    o.bool(b);
                    o
                })
                .map_err(err),
            wire::F_PUT_BLOCK => set
                .put_block(&i.u64s()?)
                .map(|b| {
                    let mut o = Out::default();
                    o.bits(&b);
                    o
                })
                .map_err(err),
            wire::F_CONTAINS_BLOCK => set
                .contains_block(&i.u64s()?)
                .map(|b| {
                    let mut o = Out::default();
                    o.bits(&b);
                    o
                })
                .map_err(err),
            wire::F_SIZE | wire::F_STATES_SEEN | wire::F_CHECK_FPS => {
                let v = match tag {
                    wire::F_SIZE => set.size().map(|x| x as i64),
                    wire::F_STATES_SEEN => set.states_seen().map(|x| x as i64),
                    _ => set.check_fps(),
                };
                v.map(|x| {
                    let mut o = Out::default();
                    o.i64(x);
                    o
                })
                .map_err(err)
            }
            wire::F_CHECK_INVARIANT => set
                .check_invariant()
                .map(|b| {
                    let mut o = Out::default();
                    o.bool(b);
                    o
                })
                .map_err(err),
            wire::F_BEGIN_CHKPT => {
                let f = fname(&mut i)?;
                set.begin_chkpt(f.as_deref())
                    .map(|_| Out::default())
                    .map_err(err)
            }
            wire::F_COMMIT_CHKPT => {
                let f = fname(&mut i)?;
                set.commit_chkpt(f.as_deref())
                    .map(|_| Out::default())
                    .map_err(err)
            }
            wire::F_RECOVER => {
                let f = fname(&mut i)?.unwrap_or_default();
                set.recover(&f).map(|_| Out::default()).map_err(err)
            }
            wire::F_CLOSE => set.close().map(|_| Out::default()).map_err(err),
            wire::F_EXIT => {
                let cleanup = i.bool()?;
                let r = set.exit(cleanup).map(|_| Out::default()).map_err(err);
                let _ = c.reply(r);
                return Ok(());
            }
            t => Err(format!("unknown FPSet request {}", t)),
        };
        c.reply(r)?;
    }
}

// ------------------------------------------------------------ IFPSetManager

/// `tlc2.tool.distributed.fp.IFPSetManager`.
pub trait FpSetManager: Send + Sync {
    fn check_fps(&self) -> i64;
    fn check_invariant(&self) -> bool;
    fn checkpoint(&self, fname: &str) -> io::Result<()>;
    fn close(&self, cleanup: bool);
    fn commit_chkpt(&self) -> io::Result<()>;
    fn contains(&self, fp: u64) -> bool;
    /// `fps[i]` holds the fingerprints of the i-th set (`getFPSetIndex`).
    fn contains_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector>;
    /// `containsBlock(fps, executorService)`: the sets are called concurrently.
    fn contains_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector>;
    fn get_fpset_index(&self, fp: u64) -> usize;
    fn states_seen(&self) -> u64;
    fn num_of_servers(&self) -> usize;
    fn num_of_alive_servers(&self) -> usize;
    fn put(&self, fp: u64) -> bool;
    fn put_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector>;
    fn put_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector>;
    /// `recover(fname)`; `trace_fps` are the fingerprints of the recovered
    /// trace (`NonDistributedFPSetManager`: `fpSet.recover(trace)`).
    fn recover(&self, fname: &str, trace_fps: &mut dyn Iterator<Item = u64>) -> io::Result<()>;
    fn register(&self, set: Arc<dyn FpSetRmi>, hostname: &str) -> Result<(), String>;
    fn size(&self) -> u64;
    fn get_mask(&self) -> u64;
    /// Wire description for the workers (see [`manager_from_wire`]).
    fn describe(&self) -> Out;
}

/// `FPSetManager.FPSets`: a fingerprint set and its host name.
pub struct FpSets {
    hostname: String,
    fpset: Arc<dyn FpSetRmi>,
    available: AtomicBool,
}

impl FpSets {
    pub fn new(fpset: Arc<dyn FpSetRmi>, hostname: &str) -> Arc<FpSets> {
        Arc::new(FpSets {
            hostname: hostname.to_string(),
            fpset,
            available: AtomicBool::new(true),
        })
    }
    pub fn hostname(&self) -> &str {
        &self.hostname
    }
    pub fn fpset(&self) -> &Arc<dyn FpSetRmi> {
        &self.fpset
    }
    pub fn is_available(&self) -> bool {
        self.available.load(Ordering::SeqCst)
    }
}

/// `FPSetManager` / `DynamicFPSetManager`: the fingerprint space is
/// partitioned by the fingerprints' least significant bits
/// (`(fp & mask) % numOfServers`).
pub struct DynamicFpSetManager {
    mask: u64,
    expected: usize,
    sets: RwLock<Vec<Arc<FpSets>>>,
    broken: Mutex<bool>,
}

fn warn_failed(set: &FpSets, e: &io::Error) {
    mp::println(&format!(
        "Warning: Failed to connect from {} to the fp server at {}.\n{}",
        crate::distributed::hostname(),
        set.hostname(),
        e
    ));
}

fn warn_none() {
    mp::println("Warning: there is no fp server available.");
}

impl DynamicFpSetManager {
    /// `new DynamicFPSetManager(expectedNumOfServers)`; `Err` for a
    /// non-positive number (`IllegalArgumentException`).
    pub fn new(expected: i32) -> Result<DynamicFpSetManager, String> {
        if expected <= 0 {
            return Err("IllegalArgumentException".into());
        }
        // Round expectedNumOfServers to the next power of two (mask).
        let mut n = expected;
        let mut log = 0;
        while n > 0 {
            n /= 2;
            log += 1;
        }
        Ok(DynamicFpSetManager {
            mask: (1u64 << log) - 1,
            expected: expected as usize,
            sets: RwLock::new(vec![]),
            broken: Mutex::new(false),
        })
    }

    /// A manager over the given sets (a worker's copy of the server's).
    fn with_sets(mask: u64, sets: Vec<Arc<FpSets>>) -> DynamicFpSetManager {
        DynamicFpSetManager {
            mask,
            expected: sets.len(),
            sets: RwLock::new(sets),
            broken: Mutex::new(false),
        }
    }

    fn set(&self, i: usize) -> Arc<FpSets> {
        self.sets.read().unwrap()[i].clone()
    }

    fn len(&self) -> usize {
        self.sets.read().unwrap().len()
    }

    /// `reassign(index)`: replace the broken set at `index` by the next
    /// available one; the index of the replacement or -1 if none is left.
    pub fn reassign(&self, index: i32) -> Result<i32, String> {
        let mut broken = self.broken.lock().unwrap();
        let mut sets = self.sets.write().unwrap();
        if index < 0 || index as usize >= sets.len() {
            return Err("index not within bounds".into());
        }
        if *broken {
            return Ok(-1);
        }
        let index = index as usize;
        sets[index].available.store(false, Ordering::SeqCst);
        let n = sets.len();
        let mut next = (index + 1) % n;
        while next != index {
            let replacement = sets[next].clone();
            if replacement.is_available() {
                // Java's loop `for (j = index; j < next; j++)` (nothing is
                // replaced when the replacement wraps around).
                for s in sets.iter_mut().take(next).skip(index) {
                    *s = replacement.clone();
                }
                return Ok(next as i32);
            }
            next = (next + 1) % n;
        }
        *broken = true;
        Ok(-1)
    }

    fn reassign_or_none(&self, i: usize) -> i32 {
        let r = self.reassign(i as i32).unwrap_or(-1);
        if r == -1 {
            warn_none();
        }
        r
    }

    /// The block operation on set `i`, failing over like the callables.
    fn block_call(&self, fps: &[Vec<u64>], i: usize, put: bool) -> BitVector {
        loop {
            let s = self.set(i);
            let r = if put {
                s.fpset.put_block(&fps[i])
            } else {
                s.fpset.contains_block(&fps[i])
            };
            match r {
                Ok(b) => return b,
                Err(e) => {
                    warn_failed(&s, &e);
                    if self.reassign_or_none(i) == -1 {
                        // All fingerprints of the lost set count as new.
                        return BitVector::all_set(fps[i].len());
                    }
                }
            }
        }
    }

    fn block(&self, fps: &[Vec<u64>], put: bool) -> Vec<BitVector> {
        (0..self.len())
            .map(|i| self.block_call(fps, i, put))
            .collect()
    }

    fn block_concurrent(&self, fps: &[Vec<u64>], put: bool) -> Vec<BitVector> {
        let n = self.len();
        if n <= 1 {
            return self.block(fps, put);
        }
        std::thread::scope(|sc| {
            let hs: Vec<_> = (0..n)
                .map(|i| sc.spawn(move || self.block_call(fps, i, put)))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        })
    }

    /// The distinct consecutive sets (`close`, `chkptInner`).
    fn distinct_runs(&self) -> Vec<Arc<FpSets>> {
        let sets = self.sets.read().unwrap();
        let mut out: Vec<Arc<FpSets>> = vec![];
        for s in sets.iter() {
            if out.last().is_none_or(|l| !Arc::ptr_eq(l, s)) {
                out.push(s.clone());
            }
        }
        out
    }
}

impl FpSetManager for DynamicFpSetManager {
    fn check_fps(&self) -> i64 {
        let sets: Vec<Arc<FpSets>> = self.sets.read().unwrap().clone();
        std::thread::scope(|sc| {
            let hs: Vec<_> = sets
                .iter()
                .map(|s| sc.spawn(move || s.fpset.check_fps()))
                .collect();
            hs.into_iter()
                .map(|h| match h.join().unwrap() {
                    Ok(v) => v,
                    Err(e) => {
                        crate::checker::report_io_error(&e);
                        i64::MAX
                    }
                })
                .min()
                .unwrap_or(i64::MAX)
        })
    }

    fn check_invariant(&self) -> bool {
        let sets: Vec<Arc<FpSets>> = self.sets.read().unwrap().clone();
        sets.iter().all(|s| match s.fpset.check_invariant() {
            Ok(b) => b,
            Err(e) => {
                crate::checker::report_io_error(&e);
                false
            }
        })
    }

    fn checkpoint(&self, fname: &str) -> io::Result<()> {
        for s in self.distinct_runs() {
            let r = s
                .fpset
                .begin_chkpt(Some(fname))
                .and_then(|_| s.fpset.commit_chkpt(Some(fname)));
            if r.is_err() {
                mp::println(&format!(
                    "Error: Failed to checkpoint the fingerprint server at {}. This server might be down.",
                    s.hostname
                ));
            }
        }
        Ok(())
    }

    fn close(&self, cleanup: bool) {
        for s in self.distinct_runs() {
            // An exiting fingerprint set may close the connection first.
            let _ = s.fpset.exit(cleanup);
        }
    }

    fn commit_chkpt(&self) -> io::Result<()> {
        Ok(())
    }

    fn contains(&self, fp: u64) -> bool {
        let i = self.get_fpset_index(fp);
        loop {
            let s = self.set(i);
            match s.fpset.contains(fp) {
                Ok(b) => return b,
                Err(e) => {
                    warn_failed(&s, &e);
                    if self.reassign_or_none(i) == -1 {
                        return false;
                    }
                }
            }
        }
    }

    fn contains_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.block(fps, false)
    }

    fn contains_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.block_concurrent(fps, false)
    }

    fn get_fpset_index(&self, fp: u64) -> usize {
        let n = self.len() as u64;
        if n == 0 {
            return 0;
        }
        ((fp & self.mask) % n) as usize
    }

    fn states_seen(&self) -> u64 {
        let mut res = 1; // the initial state
        for i in 0..self.len() {
            let s = self.set(i);
            match s.fpset.states_seen() {
                Ok(v) => res += v,
                Err(e) => {
                    warn_failed(&s, &e);
                    self.reassign_or_none(i);
                }
            }
        }
        res
    }

    fn num_of_servers(&self) -> usize {
        self.len()
    }

    fn num_of_alive_servers(&self) -> usize {
        let sets = self.sets.read().unwrap();
        let mut seen: Vec<&Arc<FpSets>> = vec![];
        for s in sets.iter() {
            if !seen.iter().any(|x| Arc::ptr_eq(x, s)) {
                seen.push(s);
            }
        }
        seen.iter().filter(|s| s.is_available()).count()
    }

    fn put(&self, fp: u64) -> bool {
        let i = self.get_fpset_index(fp);
        loop {
            let s = self.set(i);
            match s.fpset.put(fp) {
                Ok(b) => return b,
                Err(e) => {
                    warn_failed(&s, &e);
                    if self.reassign_or_none(i) == -1 {
                        return false;
                    }
                }
            }
        }
    }

    fn put_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.block(fps, true)
    }

    fn put_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.block_concurrent(fps, true)
    }

    fn recover(&self, fname: &str, _trace: &mut dyn Iterator<Item = u64>) -> io::Result<()> {
        for s in self.distinct_runs() {
            if s.fpset.recover(fname).is_err() {
                mp::println(&format!(
                    "Error: Failed to checkpoint the fingerprint server at {}. This server might be down.",
                    s.hostname
                ));
            }
        }
        Ok(())
    }

    fn register(&self, set: Arc<dyn FpSetRmi>, hostname: &str) -> Result<(), String> {
        let mut sets = self.sets.write().unwrap();
        if sets.len() < self.expected {
            sets.push(FpSets::new(set, hostname));
            Ok(())
        } else {
            Err(format!(
                "Limit for FPset servers reached ({}). Cannot handle additional servers",
                self.expected
            ))
        }
    }

    fn size(&self) -> u64 {
        let mut res = 0;
        for i in 0..self.len() {
            let s = self.set(i);
            match s.fpset.size() {
                Ok(v) => res += v,
                Err(e) => {
                    warn_failed(&s, &e);
                    self.reassign_or_none(i);
                }
            }
        }
        res
    }

    fn get_mask(&self) -> u64 {
        self.mask
    }

    fn describe(&self) -> Out {
        let sets = self.sets.read().unwrap();
        let mut o = Out::default();
        o.u8(1).u64(self.mask).i32(sets.len() as i32);
        for s in sets.iter() {
            let addr = s
                .fpset
                .name()
                .strip_prefix("FPSetRMI[")
                .and_then(|x| x.strip_suffix(']'))
                .unwrap_or("")
                .to_string();
            o.str(&s.hostname).str(&addr).bool(s.is_available());
        }
        o
    }
}

/// `NonDistributedFPSetManager`: the single fingerprint set of the server.
pub struct NonDistributedFpSetManager {
    set: Arc<dyn FpSetRmi>,
}

impl NonDistributedFpSetManager {
    pub fn new(set: Arc<dyn FpSetRmi>) -> NonDistributedFpSetManager {
        NonDistributedFpSetManager { set }
    }

    fn general(e: &io::Error) {
        crate::checker::report_io_error(e);
    }
}

impl FpSetManager for NonDistributedFpSetManager {
    fn check_fps(&self) -> i64 {
        self.set.check_fps().unwrap_or_else(|e| {
            Self::general(&e);
            -1
        })
    }
    fn check_invariant(&self) -> bool {
        self.set.check_invariant().unwrap_or_else(|e| {
            Self::general(&e);
            false
        })
    }
    fn checkpoint(&self, _fname: &str) -> io::Result<()> {
        self.set.begin_chkpt(None)
    }
    fn close(&self, cleanup: bool) {
        let _ = self.set.close();
        let _ = self.set.exit(cleanup);
    }
    fn commit_chkpt(&self) -> io::Result<()> {
        self.set.commit_chkpt(None)
    }
    fn contains(&self, fp: u64) -> bool {
        self.set.contains(fp).unwrap_or_else(|e| {
            Self::general(&e);
            false
        })
    }
    fn contains_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        fps.iter()
            .map(|v| {
                self.set.contains_block(v).unwrap_or_else(|e| {
                    Self::general(&e);
                    BitVector::new(0)
                })
            })
            .collect()
    }
    fn contains_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.contains_block(fps)
    }
    fn get_fpset_index(&self, _fp: u64) -> usize {
        0
    }
    fn states_seen(&self) -> u64 {
        // NonDistributedFPSetManager.getStatesSeen: fpSet.size().
        self.set.size().unwrap_or_else(|e| {
            Self::general(&e);
            u64::MAX
        })
    }
    fn num_of_servers(&self) -> usize {
        1
    }
    fn num_of_alive_servers(&self) -> usize {
        1
    }
    fn put(&self, fp: u64) -> bool {
        self.set.put(fp).unwrap_or_else(|e| {
            Self::general(&e);
            false
        })
    }
    fn put_block(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        fps.iter()
            .map(|v| {
                self.set.put_block(v).unwrap_or_else(|e| {
                    Self::general(&e);
                    BitVector::new(0)
                })
            })
            .collect()
    }
    fn put_block_concurrent(&self, fps: &[Vec<u64>]) -> Vec<BitVector> {
        self.put_block(fps)
    }
    fn recover(&self, _fname: &str, trace: &mut dyn Iterator<Item = u64>) -> io::Result<()> {
        self.set.recover_fps(trace)
    }
    fn register(&self, _set: Arc<dyn FpSetRmi>, _hostname: &str) -> Result<(), String> {
        Err("Not applicable for non-distributed FPSetManager".into())
    }
    fn size(&self) -> u64 {
        self.set.size().unwrap_or_else(|e| {
            Self::general(&e);
            u64::MAX
        })
    }
    fn get_mask(&self) -> u64 {
        i64::MAX as u64
    }
    fn describe(&self) -> Out {
        let mut o = Out::default();
        o.u8(0);
        o
    }
}

/// The manager a worker uses: a copy of the server's whose sets are stubs
/// (`server_addr`: the server, which hosts a non-distributed set).
pub fn manager_from_wire(b: &[u8], server_addr: &str) -> io::Result<Arc<dyn FpSetManager>> {
    let mut i = In::new(b);
    match i.u8()? {
        0 => Ok(Arc::new(NonDistributedFpSetManager::new(Arc::new(
            RemoteFpSet::new(server_addr),
        )))),
        _ => {
            let mask = i.u64()?;
            let n = i.i32()?;
            let mut sets: Vec<Arc<FpSets>> = vec![];
            let mut by_addr: Vec<(String, Arc<FpSets>)> = vec![];
            for _ in 0..n {
                let host = i.str()?;
                let addr = i.str()?;
                let avail = i.bool()?;
                // Java serialization keeps shared (reassigned) entries shared.
                let s = match by_addr.iter().find(|(a, _)| *a == addr) {
                    Some((_, s)) => s.clone(),
                    None => {
                        let s = FpSets::new(Arc::new(RemoteFpSet::new(&addr)), &host);
                        s.available.store(avail, Ordering::SeqCst);
                        by_addr.push((addr, s.clone()));
                        s
                    }
                };
                sets.push(s);
            }
            Ok(Arc::new(DynamicFpSetManager::with_sets(mask, sets)))
        }
    }
}

// ------------------------------------------------------------ DistributedFPSet

fn fpset_usage(msg: &str) -> i32 {
    mp::println(msg);
    mp::println("Usage: java tlc2.tool.distributed.fp.DistributedFPSet host");
    0
}

/// `DistributedFPSet.main`: register a fingerprint set with the server at
/// `args[0]` and serve it until the server exits it.
pub fn distributed_fpset_main(args: &[String]) -> i32 {
    mp::println(&format!(
        "TLC Distributed FP Server {}",
        crate::driver::VERSION
    ));
    if args.len() != 1 {
        return fpset_usage("Error: Missing hostname of the TLC server to be contacted.");
    }
    let server_name = &args[0];
    match run_fpset(server_name) {
        Ok(()) => {}
        Err(e) => {
            mp::print_error(
                ec::GENERAL,
                &[mp::ec_general_msg(
                    "",
                    "java.io.IOException",
                    Some(&e.to_string()),
                )],
            );
            mp::println(&format!(
                "Error: Failed to start FPSet  for server {}.\n{}",
                server_name, e
            ));
        }
    }
    mp::flush();
    0
}

fn run_fpset(server_name: &str) -> io::Result<()> {
    // Lookup the server (TLCServer.SERVER_NAME).
    let mut c = crate::distributed::worker::lookup(server_name, wire::ROLE_FPSET_REGISTER, true)?;
    let metadir = std::env::temp_dir().join(format!("FPSet{}", crate::distributed::now_millis()));
    std::fs::create_dir_all(&metadir)?;
    let signal = Arc::new((Mutex::new(false), Condvar::new()));
    let mut set = MemFpSet::new(1, Some(metadir));
    set.exit_signal = Some(signal.clone());
    let set = Arc::new(set);
    eprintln!("FPSet instance type is: tlc2.tool.fp.MultiFPSet");
    eprintln!("...with nested instance type: tlc2.tool.fp.MSBDiskFPSet");
    eprintln!("...with nested instance type: tlc2.tool.fp.MSBDiskFPSet");
    // UnicastRemoteObject.exportObject: serve the set on a port of its own.
    let listener = TcpListener::bind((crate::distributed::bind_addr().as_str(), 0))?;
    let local = listener.local_addr()?;
    let addr = format!(
        "{}:{}",
        crate::distributed::advertised_host(&local),
        local.port()
    );
    {
        let set = set.clone();
        std::thread::Builder::new()
            .name("FPSet listener".into())
            .spawn(move || {
                for s in listener.incoming() {
                    let Ok(s) = s else { continue };
                    let set = set.clone();
                    std::thread::spawn(move || {
                        let Ok(mut c) = Conn::new(s) else { return };
                        match c.accept_hello() {
                            Ok((wire::ROLE_FPSET, _)) => {
                                let _ = c.hello_reply(wire::HELLO_OK, "");
                                let _ = serve_fpset(c, &*set);
                            }
                            Ok(_) => {
                                let _ = c.hello_reply(wire::HELLO_ERROR, "not a TLC server");
                            }
                            Err(_) => {}
                        }
                    });
                }
            })?;
    }
    let hostname = crate::distributed::hostname();
    // registerFPSet(fpSet, hostname)
    let mut o = Out::default();
    o.str(&hostname).str(&addr);
    let r = c.call(&o)?;
    if let Err(m) = r {
        // FPSetManagerException: unexport, print the message, exit main.
        mp::println(&m);
        return Ok(());
    }
    println!("Fingerprint set server at {} is ready.", hostname);
    let (lock, cv) = &*signal;
    let mut done = lock.lock().unwrap();
    while !*done {
        mp::println(&format!(
            "Progress: The number of fingerprints stored at {} is {}.",
            hostname,
            set.size().unwrap_or(0)
        ));
        done = cv
            .wait_timeout(done, std::time::Duration::from_millis(300_000))
            .unwrap()
            .0;
    }
    // DiskFPSet.exit: System.exit(0) (after its message).
    drop(c);
    Ok(())
}

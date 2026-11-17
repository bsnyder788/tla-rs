//! `tlc2.tool.distributed.selector`: how many states of the queue a worker
//! gets (`BlockSelector`, `LimitingBlockSelector`,
//! `StatisticalBlockSelector`, `StaticBlockSelector`, `BlockSelectorFactory`).

use crate::distributed::app::TLCState;
use crate::distributed::server::StateQueue;
use crate::distributed::{prop, prop_int};
use std::sync::atomic::{AtomicI64, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `StaticBlockSelector`: always `TLCServerThread.BlockSize` states.
    Static,
    /// `BlockSelector`: 1/n of the queue for n workers.
    Unlimiting,
    /// `LimitingBlockSelector`: at most `maximum` (8192) states.
    Limiting,
    /// `StatisticalBlockSelector` (default): scaled by the worker's network
    /// overhead, at most `maximum`.
    Statistical,
}

/// `IBlockSelector`.
pub struct BlockSelector {
    pub kind: Kind,
    maximum: AtomicI64,
    average: AtomicI64,
    static_size: i64,
}

const FACTORY: &str = "tlc2.tool.distributed.selector";

fn parse_boolean(name: &str) -> bool {
    prop(name).is_some_and(|v| v.eq_ignore_ascii_case("true"))
}

impl BlockSelector {
    pub fn new(kind: Kind) -> BlockSelector {
        let static_size = prop_int("tlc2.tool.distributed.TLCServerThread.BlockSize", 1024);
        BlockSelector {
            kind,
            maximum: AtomicI64::new(8192),
            average: AtomicI64::new(if kind == Kind::Static { static_size } else { 0 }),
            static_size,
        }
    }

    /// `BlockSelectorFactory.getBlockSelector`: chosen by the system
    /// properties `tlc2.tool.distributed.selector.bsf.*` (a custom factory
    /// class, `tlc2.tool.distributed.selector.factory`, is not supported).
    pub fn from_properties() -> BlockSelector {
        let kind = if parse_boolean(&format!("{}.bsf.staticselector", FACTORY)) {
            Kind::Static
        } else if parse_boolean(&format!("{}.bsf.unlimitingselector", FACTORY)) {
            Kind::Unlimiting
        } else if parse_boolean(&format!("{}.bsf.limitingselector", FACTORY)) {
            Kind::Limiting
        } else {
            Kind::Statistical
        };
        BlockSelector::new(kind)
    }

    /// `getBlockSize(size, worker)`; `overhead`: the worker's
    /// `TLCWorkerSmartProxy.getNetworkOverhead()`.
    pub fn block_size(&self, size: i64, worker_count: usize, overhead: f64) -> i64 {
        let base = || -> i64 {
            // (long) Math.ceil(size * (1.0 / workerCount))
            let x = (size as f64 * (1.0 / worker_count as f64)).ceil();
            java_d2l(x)
        };
        match self.kind {
            Kind::Static => self.static_size,
            Kind::Unlimiting => base(),
            Kind::Limiting => base().min(self.maximum.load(Ordering::Relaxed)),
            Kind::Statistical => {
                let max = self.maximum.load(Ordering::Relaxed) as f64;
                let x = (size as f64 * (overhead / (2.5 / 100.0))).ceil().abs();
                // Math.min(Math.max(x, 1), max), cast to int (NaN -> 0).
                let v = java_min(java_max(x, 1.0), max);
                java_d2i(v) as i64
            }
        }
    }

    /// `getBlocks(stateQueue, worker)`: `None` when model checking is done.
    pub fn get_blocks(
        &self,
        q: &StateQueue,
        worker_count: usize,
        overhead: f64,
    ) -> Option<Vec<TLCState>> {
        if self.kind == Kind::Static {
            return q.s_dequeue(self.static_size.max(1) as usize);
        }
        let amount = q.size() as i64;
        let mut bs = self.block_size(amount, worker_count, overhead);
        bs = bs.min(amount);
        bs = bs.max(1);
        bs = bs.min(i32::MAX as i64);
        let r = q.s_dequeue(bs as usize);
        self.set_average(r.as_ref().map_or(0, |v| v.len() as i64));
        r
    }

    /// `setMaxTXSize(aMaximum)`.
    pub fn set_max_tx_size(&self, m: i64) {
        if matches!(self.kind, Kind::Limiting | Kind::Statistical) {
            self.maximum.store(m, Ordering::Relaxed);
        }
    }

    fn set_average(&self, cnt: i64) {
        let a = self.average.load(Ordering::Relaxed);
        self.average
            .store(if a > 0 { (cnt + a) / 2 } else { cnt }, Ordering::Relaxed);
    }

    /// `getAverageBlockCnt()`.
    pub fn average_block_cnt(&self) -> i64 {
        self.average.load(Ordering::Relaxed)
    }
}

/// Java's `Math.max(double, double)` (NaN wins).
fn java_max(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else {
        a.max(b)
    }
}

/// Java's `Math.min(double, double)` (NaN wins).
fn java_min(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else {
        a.min(b)
    }
}

/// Java's `(int) d`.
fn java_d2i(d: f64) -> i32 {
    if d.is_nan() {
        0
    } else {
        d as i32
    }
}

/// Java's `(long) d`.
fn java_d2l(d: f64) -> i64 {
    if d.is_nan() {
        0
    } else {
        d as i64
    }
}

//! Port of `tlc2.util.FP64`: 64-bit Rabin fingerprints over GF(2).
//!
//! Matching the Java implementation bit-for-bit lets state fingerprints and the
//! "based on the actual fingerprints" collision estimate agree with TLC.

pub const POLYS: [u64; 131] = [
    0x911498ae0e66bad6,
    0xda8a0ba66dae0181,
    0xc02f176b8f268d9f,
    0xd617bb1220fc7812,
    0xc6fd951ad34f9f74,
    0xdd1897bd991704d4,
    0xf5394c541cbfd343,
    0xb1dded37b5c7b8f7,
    0xb713ff61039dc632,
    0xdfb340cb2fb03d43,
    0xbc3e7e4c5ecb76a3,
    0xdbb4b1349cd7058a,
    0xf53e9dcb9e915cdf,
    0xca5f58e90dd01848,
    0x80e7ff4406891aa1,
    0xab541bf881fa8571,
    0xbf274e07ac5499d5,
    0x939b1ea933040a4e,
    0xb791a595448d75b1,
    0x8bf88d6ef85563a2,
    0xecb33ec339513a53,
    0xfa2d3e722db5208a,
    0xb4e2058aac479d24,
    0xafbd6474e7213b82,
    0x98c1694d14ffaeef,
    0xe188fb5c0a125e24,
    0xfa71cc3865487d80,
    0x891135f7c1c94569,
    0xcf77cdd16d22e3e6,
    0xeb5e3a1d2e2bb4b5,
    0x92f7f5b69cd00c55,
    0xa9fbbe40ca3b9ae9,
    0x84a7b33d85295bde,
    0xebd4680dbb6fdee2,
    0xa31fc46a0583b4d0,
    0xa792c94f15de3e49,
    0xd9d60a9feff4521a,
    0x9227ba31dfdda04b,
    0xfb4c89c607ce162d,
    0xa89b3b2e01479cc0,
    0xb35a0c2a28b89f7d,
    0x91d0b700b99d9ec2,
    0xf0646bbda05020b0,
    0xcb5d5f63ce043056,
    0xd276b6a04f42a1b8,
    0xbc1a7a7dbfeb47a3,
    0xe138acff7a963036,
    0xed860223c1557ee7,
    0x9b2491e980150ab6,
    0xe7e03dd8a5b4e59e,
    0xaaa3f5eac516783c,
    0xfe78cc267a724180,
    0xc22519a21edfac64,
    0xcdb2941933fec60f,
    0xc5f485551ef38aa1,
    0xa19293d250bd3335,
    0xa4d4c215a50b7afe,
    0xc1155176406a5070,
    0xecadaa8200e123ec,
    0xbacfe629d58b2f08,
    0xded991082148cb42,
    0x9a0ccbe5deaa88db,
    0x9a83246f342061bb,
    0xb71482842297ab05,
    0xf2407eeb997592bd,
    0xb7b43d4b5c4c4bcc,
    0xb339a2568221ffe7,
    0xdb4b6b379446ef9e,
    0xe43c205bb5c0b2b6,
    0xe8e1d141f19d6db0,
    0xd19e8710a4ea1c86,
    0x9704cecfa8d6d07b,
    0xb0a35716162c3f26,
    0xa2a68c0cf56390ac,
    0xe4a74bc601c95b46,
    0xe668fff675595e56,
    0xe0ea77ebe06fabbb,
    0xa8bb94f585279523,
    0xbeb667b42b684f21,
    0xd7b65410189e28af,
    0x85722037beffc5b9,
    0xe7e7c5f773426204,
    0xa5fd0cc8e060c6f4,
    0xb8f91ee9065dcf95,
    0xb4047008040f8b50,
    0xecb9ab6291c8cfcc,
    0xe08bb9b70caad6df,
    0xd6e086a301d95d56,
    0xf6a808f5f3fb9da3,
    0xfa74b8a8ef86fbc5,
    0xa0b6b33ba9e6381c,
    0x8c78703427873dbb,
    0xc5516ea423011021,
    0xb075cce8528ae7e2,
    0x92e4a37979e2b13b,
    0xafc9ab000ed81026,
    0xf1873f2a861a518a,
    0xf885d6b35770192c,
    0xd2a82f27f71f5f7e,
    0xd5e7a4dd8beb2d9f,
    0xbab9e7e65dc23e0f,
    0xd5fc877c0bdf5b85,
    0xab428169b9f31c02,
    0xb7b1351f9266d3ea,
    0xfad564914328f635,
    0x9623ecb1000db9bd,
    0x88d371ec6644c892,
    0xd0a71270573e271c,
    0xbd200d763f9d81b4,
    0x8484fd96374bf2ea,
    0xe0d0810749432294,
    0x8ebe9dadc88658ba,
    0xf6268c58993ae542,
    0xd6cc88fed0d359c9,
    0xbcaddb8d40a16690,
    0x92817c6db421cbf6,
    0xac63721120a371b5,
    0xd6cc137fdced0820,
    0xf1c5fbaebb617bd7,
    0xac35d78c765237a5,
    0xbd0a471fa9a23116,
    0x943a7031b946a5ae,
    0xe4e83520cb1aaebb,
    0xe92a4b73246dd124,
    0xafc1e070787c4c86,
    0xdfe84d42cf06286b,
    0x8b29ec962e4b964b,
    0x807eb5de812ede0f,
    0xa3cd71299c8b3bfd,
    0x845b8031ef886f35,
    0x91f5a5fa9c5515a5,
];

const ONE: u64 = 0x8000000000000000;
const ZERO: u64 = 0;
const X63: u64 = 0x1;

/// Table for `Fp64::shift` by a fixed byte count.
pub type ShiftTable = std::rc::Rc<Box<[[u64; 256]; 8]>>;

thread_local! {
    /// `shift` tables per (polynomial, byte count).
    static SHIFT_TABLES: std::cell::RefCell<std::collections::HashMap<(u64, u64), ShiftTable>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// Carry-less multiplication is available: shifts (multiplications by
/// `x^(8n)` modulo the polynomial) use it instead of per-length tables.
const HAS_CLMUL: bool = cfg!(all(target_arch = "aarch64", target_feature = "aes"))
    || cfg!(all(target_arch = "x86_64", target_feature = "pclmulqdq"));

/// The 128-bit carry-less product of `a` and `b` as `(low, high)`.
#[inline(always)]
fn clmul(a: u64, b: u64) -> (u64, u64) {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: the `aes` target feature (PMULL) is enabled at compile time.
        let r: u128 = unsafe { std::arch::aarch64::vmull_p64(a, b) };
        (r as u64, (r >> 64) as u64)
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        use std::arch::x86_64::*;
        // SAFETY: the `pclmulqdq` target feature is enabled at compile time.
        unsafe {
            let r = _mm_clmulepi64_si128(
                _mm_set_epi64x(0, a as i64),
                _mm_set_epi64x(0, b as i64),
                0,
            );
            (_mm_cvtsi128_si64(r) as u64, _mm_extract_epi64(r, 1) as u64)
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq")
    )))]
    {
        let mut r: u128 = 0;
        for i in 0..64 {
            if b >> i & 1 == 1 {
                r ^= (a as u128) << i;
            }
        }
        (r as u64, (r >> 64) as u64)
    }
}

/// Shift constants `x^(8n) mod P` are cached for `n` below this.
const XPOW_CACHE: usize = 1 << 16;

/// The shift-constant cache of polynomial `poly`, shared by its `Fp64`s.
fn xpow_cache(poly: u64) -> std::sync::Arc<[std::sync::atomic::AtomicU64]> {
    type Caches = Vec<(u64, std::sync::Arc<[std::sync::atomic::AtomicU64]>)>;
    static CACHES: std::sync::Mutex<Caches> = std::sync::Mutex::new(Vec::new());
    if !HAS_CLMUL {
        return std::sync::Arc::from(Vec::new());
    }
    let mut c = CACHES.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, a)) = c.iter().find(|(p, _)| *p == poly) {
        return a.clone();
    }
    let a: std::sync::Arc<[std::sync::atomic::AtomicU64]> =
        (0..XPOW_CACHE).map(|_| std::sync::atomic::AtomicU64::new(0)).collect();
    c.push((poly, a.clone()));
    a
}

#[derive(Clone)]
pub struct Fp64 {
    pub irred_poly: u64,
    /// The polynomial without its `x^64` term in the usual bit order (bit `i`
    /// is the coefficient of `x^i`; FP64's own order is reversed).
    p_norm: u64,
    /// Barrett constant: `x^128 div P` without its `x^64` term.
    mu: u64,
    /// `x^(8n) mod P` (usual bit order) by `n`, 0 if not computed yet.
    xpow: std::sync::Arc<[std::sync::atomic::AtomicU64]>,
    table: [u64; 256],
    /// Slicing tables: `slice[k][i]` is `table[i]` extended by `k` further
    /// zero bytes. They let `extend_int`/`extend_long`/`extend_str` absorb
    /// 4 or 8 bytes per step instead of one (FP64 is linear over GF(2), like a
    /// reflected CRC), with results identical to the byte-at-a-time loop.
    slice: Box<[[u64; 256]; 8]>,
}

impl Fp64 {
    pub fn new(index: usize) -> Fp64 {
        Self::with_poly(POLYS[index])
    }

    pub fn with_poly(poly: u64) -> Fp64 {
        let mut power = [0u64; 72];
        let mut t = ONE;
        for p in power.iter_mut() {
            *p = t;
            let mask = if t & X63 != 0 { poly } else { 0 };
            t = (t >> 1) ^ mask;
        }
        let mut table = [0u64; 256];
        for (j, slot) in table.iter_mut().enumerate() {
            let mut v = ZERO;
            for k in 0..=7 {
                if j & (1 << k) != 0 {
                    v ^= power[127 - 7 * 8 - k];
                }
            }
            *slot = v;
        }
        let mut slice = Box::new([[0u64; 256]; 8]);
        slice[0] = table;
        for k in 1..8 {
            for i in 0..256 {
                let prev = slice[k - 1][i];
                slice[k][i] = (prev >> 8) ^ table[(prev & 0xff) as usize];
            }
        }
        let p_norm = poly.reverse_bits();
        // x^128 div P by long division: x^128 - x^64 * P = x^64 * p_norm.
        let mut r: u128 = (p_norm as u128) << 64;
        let mut mu = 0u64;
        for d in (64..128).rev() {
            if r >> d & 1 == 1 {
                mu |= 1 << (d - 64);
                r ^= (1u128 << d) ^ ((p_norm as u128) << (d - 64));
            }
        }
        let xpow = xpow_cache(poly);
        Fp64 {
            irred_poly: poly,
            p_norm,
            mu,
            xpow,
            table,
            slice,
        }
    }

    /// `a * b mod P` in the usual bit order (Barrett reduction).
    #[inline(always)]
    fn mulmod(&self, a: u64, b: u64) -> u64 {
        let (lo, hi) = clmul(a, b);
        let q = hi ^ clmul(hi, self.mu).1;
        lo ^ clmul(q, self.p_norm).0
    }

    /// `x^(8n) mod P` in the usual bit order.
    #[inline]
    fn xpow8(&self, n: u64) -> u64 {
        use std::sync::atomic::Ordering::Relaxed;
        if let Some(c) = self.xpow.get(n as usize) {
            let v = c.load(Relaxed);
            if v != 0 {
                return v;
            }
            let v = self.xpow8_slow(n);
            c.store(v, Relaxed);
            return v;
        }
        self.xpow8_slow(n)
    }

    #[cold]
    fn xpow8_slow(&self, n: u64) -> u64 {
        // Square-and-multiply from x^8.
        let (mut r, mut b, mut k) = (1u64, 1u64 << 8, n);
        while k > 0 {
            if k & 1 == 1 {
                r = self.mulmod(r, b);
            }
            b = self.mulmod(b, b);
            k >>= 1;
        }
        r
    }

    /// [`Fp64::shift`] by carry-less multiplication.
    #[inline]
    fn shift_clmul(&self, fp: u64, n: u64) -> u64 {
        self.mulmod(fp.reverse_bits(), self.xpow8(n)).reverse_bits()
    }

    /// Absorb the 4 bytes of `x` (lowest first), i.e. 4 × `extend_byte`.
    #[inline(always)]
    fn extend4(&self, fp: u64, x: u32) -> u64 {
        let t = &self.slice;
        let v = fp ^ x as u64;
        (fp >> 32)
            ^ t[3][(v & 0xff) as usize]
            ^ t[2][((v >> 8) & 0xff) as usize]
            ^ t[1][((v >> 16) & 0xff) as usize]
            ^ t[0][((v >> 24) & 0xff) as usize]
    }

    /// Absorb the 8 bytes of `x` (lowest first), i.e. 8 × `extend_byte`.
    #[inline(always)]
    fn extend8(&self, fp: u64, x: u64) -> u64 {
        let t = &self.slice;
        let v = fp ^ x;
        t[7][(v & 0xff) as usize]
            ^ t[6][((v >> 8) & 0xff) as usize]
            ^ t[5][((v >> 16) & 0xff) as usize]
            ^ t[4][((v >> 24) & 0xff) as usize]
            ^ t[3][((v >> 32) & 0xff) as usize]
            ^ t[2][((v >> 40) & 0xff) as usize]
            ^ t[1][((v >> 48) & 0xff) as usize]
            ^ t[0][(v >> 56) as usize]
    }

    /// `fp` extended by `n` zero bytes. Since FP64 is linear over GF(2),
    /// `F(fp, bytes) = shift(fp, len(bytes)) ^ F(0, bytes)`, which lets the
    /// fingerprint contribution of an immutable value be cached.
    pub fn shift(&self, fp: u64, n: u64) -> u64 {
        if HAS_CLMUL {
            return self.shift_clmul(fp, n);
        }
        match self.shift_table(n) {
            Some(t) => Self::apply_shift(&t, fp),
            None => self.shift_steps(fp, n),
        }
    }

    /// Precomputed table for `shift(_, n)` (None when stepping is as cheap or
    /// the table cache is full).
    pub fn shift_table(&self, n: u64) -> Option<ShiftTable> {
        if n <= 32 || HAS_CLMUL {
            return None;
        }
        SHIFT_TABLES.with(|c| {
            let mut c = c.borrow_mut();
            if let Some(t) = c.get(&(self.irred_poly, n)) {
                return Some(t.clone());
            }
            if c.len() >= 1024 {
                return None;
            }
            // Images of the 64 basis vectors, combined per byte of `fp`.
            let basis = self.shift_basis(n);
            let mut t = Box::new([[0u64; 256]; 8]);
            for (p, row) in t.iter_mut().enumerate() {
                for x in 1..256usize {
                    let low = x.trailing_zeros() as usize;
                    row[x] = row[x & (x - 1)] ^ basis[8 * p + low];
                }
            }
            let t: ShiftTable = std::rc::Rc::new(t);
            c.insert((self.irred_poly, n), t.clone());
            Some(t)
        })
    }

    #[inline]
    pub fn apply_shift(t: &[[u64; 256]; 8], fp: u64) -> u64 {
        t[0][(fp & 0xff) as usize]
            ^ t[1][((fp >> 8) & 0xff) as usize]
            ^ t[2][((fp >> 16) & 0xff) as usize]
            ^ t[3][((fp >> 24) & 0xff) as usize]
            ^ t[4][((fp >> 32) & 0xff) as usize]
            ^ t[5][((fp >> 40) & 0xff) as usize]
            ^ t[6][((fp >> 48) & 0xff) as usize]
            ^ t[7][(fp >> 56) as usize]
    }

    /// Images of the 64 basis vectors under `shift(_, n)`: stepping for small
    /// `n`, square-and-multiply of the (GF(2)-linear) one-byte shift
    /// otherwise (a huge cached value, e.g. an enumerated `SUBSET (1..20)`,
    /// absorbs tens of megabytes).
    fn shift_basis(&self, n: u64) -> [u64; 64] {
        let mut basis = [0u64; 64];
        if n <= 4096 {
            for (b, slot) in basis.iter_mut().enumerate() {
                *slot = self.shift_steps_small(1u64 << b, n);
            }
            return basis;
        }
        fn apply(m: &[u64; 64], x: u64) -> u64 {
            let mut r = 0;
            let mut x = x;
            while x != 0 {
                r ^= m[x.trailing_zeros() as usize];
                x &= x - 1;
            }
            r
        }
        let mut p = [0u64; 64];
        for (b, slot) in p.iter_mut().enumerate() {
            *slot = self.extend_byte(1u64 << b, 0);
            basis[b] = 1u64 << b;
        }
        let mut k = n;
        while k > 0 {
            if k & 1 == 1 {
                for x in basis.iter_mut() {
                    *x = apply(&p, *x);
                }
            }
            k >>= 1;
            if k > 0 {
                let q = p;
                for x in p.iter_mut() {
                    *x = apply(&q, *x);
                }
            }
        }
        basis
    }

    pub fn shift_steps(&self, fp: u64, n: u64) -> u64 {
        if HAS_CLMUL {
            return self.shift_clmul(fp, n);
        }
        if n > 4096 {
            let basis = self.shift_basis(n);
            let mut r = 0;
            let mut x = fp;
            while x != 0 {
                r ^= basis[x.trailing_zeros() as usize];
                x &= x - 1;
            }
            return r;
        }
        self.shift_steps_small(fp, n)
    }

    fn shift_steps_small(&self, mut fp: u64, mut n: u64) -> u64 {
        while n >= 8 {
            fp = self.extend8(fp, 0);
            n -= 8;
        }
        if n >= 4 {
            fp = self.extend4(fp, 0);
            n -= 4;
        }
        while n > 0 {
            fp = self.extend_byte(fp, 0);
            n -= 1;
        }
        fp
    }

    /// `extend_byte(fp, tag)` followed by `extend_int(.., x)`.
    #[inline]
    pub fn extend_tag_int(&self, fp: u64, tag: u8, x: i32) -> u64 {
        self.extend_int(self.extend_byte(fp, tag), x)
    }

    #[inline]
    pub fn new_fp(&self) -> u64 {
        self.irred_poly
    }

    #[inline]
    pub fn extend_byte(&self, fp: u64, b: u8) -> u64 {
        (fp >> 8) ^ self.table[((b as u64 ^ fp) & 0xff) as usize]
    }

    /// `Extend(long, char)`: only the low byte of the UTF-16 code unit is used.
    #[inline]
    pub fn extend_char(&self, fp: u64, c: u16) -> u64 {
        (fp >> 8) ^ self.table[((c as u64 ^ fp) & 0xff) as usize]
    }

    #[inline]
    pub fn extend_int(&self, fp: u64, x: i32) -> u64 {
        self.extend4(fp, x as u32)
    }

    #[inline]
    pub fn extend_long(&self, fp: u64, x: u64) -> u64 {
        self.extend8(fp, x)
    }

    /// `Extend(long, String)`: iterates Java chars (UTF-16 code units).
    pub fn extend_str(&self, mut fp: u64, s: &str) -> u64 {
        if s.is_ascii() {
            let b = s.as_bytes();
            let (chunks, mut rest) = b.as_chunks::<8>();
            for c in chunks {
                fp = self.extend8(fp, u64::from_le_bytes(*c));
            }
            if rest.len() >= 4 {
                fp = self.extend4(fp, u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]));
                rest = &rest[4..];
            }
            for &x in rest {
                fp = self.extend_byte(fp, x);
            }
            return fp;
        }
        for c in s.encode_utf16() {
            fp = self.extend_char(fp, c);
        }
        fp
    }
}

/// Java `String.length()` (UTF-16 code units).
pub fn java_len(s: &str) -> i32 {
    if s.is_ascii() {
        return s.len() as i32;
    }
    s.encode_utf16().count() as i32
}

#[cfg(test)]
mod tests {
    use super::*;
    /// The sliced extend functions agree with the byte-at-a-time definition.
    #[test]
    fn slicing_matches_bytewise() {
        for idx in [0usize, 1, 7, 130] {
            let f = Fp64::new(idx);
            let bytes = |mut fp: u64, bs: &[u8]| {
                for &b in bs {
                    fp = f.extend_byte(fp, b);
                }
                fp
            };
            let mut seed = 0x9e3779b97f4a7c15u64 ^ idx as u64;
            for _ in 0..2000 {
                seed = seed
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let fp = seed;
                let x = (seed >> 17) as i32;
                assert_eq!(f.extend_int(fp, x), bytes(fp, &(x as u32).to_le_bytes()));
                assert_eq!(
                    f.extend_long(fp, seed.rotate_left(13)),
                    bytes(fp, &seed.rotate_left(13).to_le_bytes())
                );
            }
            for s in [
                "",
                "a",
                "abcdefg",
                "abcdefgh",
                "abcdefghi",
                "the quick brown fox jumps",
            ] {
                assert_eq!(f.extend_str(f.new_fp(), s), bytes(f.new_fp(), s.as_bytes()));
            }
        }
    }

    /// `F(fp, bytes) = shift(fp, len) ^ F(0, bytes)`.
    #[test]
    fn shift_linearity() {
        let f = Fp64::new(3);
        for len in [0usize, 1, 7, 8, 31, 32, 33, 100, 517] {
            let bytes: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
            let run = |mut fp: u64| {
                for &b in &bytes {
                    fp = f.extend_byte(fp, b);
                }
                fp
            };
            for fp in [f.new_fp(), 0x0123_4567_89ab_cdef, u64::MAX] {
                assert_eq!(run(fp), f.shift(fp, len as u64) ^ run(0), "len {}", len);
            }
        }
    }

    /// Square-and-multiply shifts (long values) agree with stepping.
    #[test]
    fn shift_large() {
        let f = Fp64::new(5);
        for n in [4097u64, 5000, 65_537, 1_000_003] {
            for fp in [f.new_fp(), 0x0123_4567_89ab_cdef, u64::MAX] {
                assert_eq!(f.shift_steps(fp, n), f.shift_steps_small(fp, n), "n {}", n);
                assert_eq!(f.shift(fp, n), f.shift_steps_small(fp, n), "n {}", n);
            }
        }
    }

    /// Shifts by carry-less multiplication agree with stepping byte by byte.
    #[test]
    fn shift_clmul_matches_steps() {
        for idx in [0usize, 3, 64, 130] {
            let f = Fp64::new(idx);
            let mut seed = 0x2545_f491_4f6c_dd1du64 ^ idx as u64;
            for n in (0u64..300).chain([1000, 4095, 4096, 4097, 65_535, 65_536, 70_001, 1_000_003]) {
                seed = seed
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                for fp in [seed, f.new_fp(), u64::MAX, 1, 1 << 63] {
                    let mut want = fp;
                    if n <= 4096 {
                        for _ in 0..n {
                            want = f.extend_byte(want, 0);
                        }
                    } else {
                        want = f.shift_steps_small(fp, n);
                    }
                    assert_eq!(f.shift_clmul(fp, n), want, "poly {} n {}", idx, n);
                }
            }
        }
    }

    #[test]
    fn deterministic() {
        let f = Fp64::new(0);
        let a = f.extend_str(f.new_fp(), "abc");
        let b = f.extend_str(f.new_fp(), "abc");
        assert_eq!(a, b);
        assert_ne!(a, f.extend_str(f.new_fp(), "abd"));
    }
}

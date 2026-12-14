"""Exhaustive search for related inputs elt(E(x')) = alpha^s * elt(E(x)) at small sizes."""
import sys, random
import numpy as np
from math import log2

# ---------- GF(2)[X] helpers on Python ints ----------
def pmulmod(a, b, f, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n & 1: a ^= f
    return r
def pmod(a, f):
    df = f.bit_length() - 1
    while a and a.bit_length() - 1 >= df:
        a ^= f << (a.bit_length() - 1 - df)
    return a
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def x_pow_2k(k, f, n):          # X^(2^k) mod f
    r = 2
    for _ in range(k): r = pmulmod(r, r, f, n)
    return r
def irreducible(f):
    n = f.bit_length() - 1
    if x_pow_2k(n, f, n) != 2: return False
    for q in {p for p in range(2, n + 1) if n % p == 0 and all(p % r for r in range(2, p))}:
        if pgcd(x_pow_2k(n // q, f, n) ^ 2, f) != 1: return False
    return True
def sparse_modulus(n):
    for k in range(1, n):                       # trinomials X^n + X^k + 1
        f = (1 << n) | (1 << k) | 1
        if irreducible(f): return f
    for a in range(1, n):                       # pentanomials
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                f = (1 << n) | (1 << c) | (1 << b) | (1 << a) | 1
                if irreducible(f): return f
def dense_modulus(n, rng):
    while True:
        f = (1 << n) | rng.getrandbits(n) | 1
        if irreducible(f): return f

# ---------- encodings, entry k at alpha^k ----------
def all_inputs(d):
    return ((np.arange(1 << d)[:, None] >> np.arange(d)) & 1).astype(np.int64)
def pack(bits):
    return (bits.astype(np.uint64) << np.arange(bits.shape[1], dtype=np.uint64)).sum(axis=1, dtype=np.uint64)
def enc_nonsystematic(X, G):                    # bin1(z) || bin0(z) || 1 || 1,  z = G x
    z = (X @ G.T) % 3
    ones = np.ones((X.shape[0], 2), dtype=np.int64)
    return pack(np.hstack([(z == 2), (z == 1), ones]).astype(np.int64))
def enc_systematic(X, Gp):                      # x || bin1(z) || bin0(z) || 1 || 1,  z = G' x
    z = (X @ Gp.T) % 3
    ones = np.ones((X.shape[0], 2), dtype=np.int64)
    return pack(np.hstack([X, (z == 2), (z == 1), ones]).astype(np.int64))

def count_related(E, f, n):
    """number of (x, x', s) with s in [1, n-1] and E(x') = alpha^s E(x); returns total and per-shift dict"""
    S = np.unique(E)
    dup = len(E) - len(S)
    mask = np.uint64((1 << n) - 1); low = np.uint64(f & ((1 << n) - 1)); top = np.uint64(n - 1)
    u = E.copy(); per = {}
    for s in range(1, n):
        carry = (u >> top) & np.uint64(1)
        u = ((u << np.uint64(1)) & mask) ^ (carry * low)
        c = int(np.isin(u, S, assume_unique=False).sum())
        if c: per[s] = c
    return sum(per.values()), per, dup

def run(kind, d, rp, trials, seed):
    rng_py = random.Random(seed); rng = np.random.default_rng(seed)
    n = (2 * rp + 2) if kind == "nonsys" else (d + 2 * rp + 2)
    X = all_inputs(d)
    out = []
    for modname in ("sparse", "dense"):
        f = sparse_modulus(n) if modname == "sparse" else dense_modulus(n, rng_py)
        for _ in range(trials):
            G = rng.integers(0, 3, (rp, d))
            E = enc_nonsystematic(X, G) if kind == "nonsys" else enc_systematic(X, G)
            tot, per, dup = count_related(E, f, n)
            out.append((modname, bin(f).count("1"), tot, per, dup))
    return n, out

if __name__ == "__main__":
    cases = [("sys", 16, 7)] + [("nonsys", 16, r) for r in (14, 16, 18, 20, 22, 24)] + [("nonsys", 20, r) for r in (24, 26, 30)]
    for kind, d, rp in cases:
        n, out = run(kind, d, rp, trials=3, seed=1000 * d + rp)
        model = 2 * d - (rp + 2) * log2(3) if kind == "nonsys" else (d - 2) - (rp + 2) * log2(3)
        print(f"{kind:6} d={d:2} r'={rp:2} n={n:2}  model log2 E/branch(s=2)={model:6.1f}")
        for modname, w, tot, per, dup in out:
            shown = dict(sorted(per.items())[:6])
            print(f"      {modname:6} (weight {w:2}) related={tot:5}  dup_encodings={dup}  by shift {shown}{' ...' if len(per) > 6 else ''}")
        sys.stdout.flush()

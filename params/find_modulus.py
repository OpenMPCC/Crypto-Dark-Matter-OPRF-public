"""Find irreducible pentanomials X^n + X^c + X^b + X^a + 1 with the smallest c (then b, a)."""
import sys, time
SPREAD = [sum(((i >> k) & 1) << (2 * k) for k in range(8)) for i in range(256)]

def reduce(a, f, n):
    # f = X^n + low; fold high part repeatedly: X^n == low
    low = f ^ (1 << n)
    while a >> n:
        hi = a >> n
        a = (a & ((1 << n) - 1)) ^ clmul_small(hi, low)
    return a
def clmul_small(h, low):           # low is sparse: multiply by each of its terms
    r = 0; k = 0
    while low:
        if low & 1: r ^= h << k
        low >>= 1; k += 1
    return r
def square(a, f, n):
    r = 0; i = 0
    while a:
        r |= SPREAD[a & 0xff] << (16 * i); a >>= 8; i += 1
    return reduce(r, f, n)
def mulmod(a, b, f, n):
    r = 0; k = 0
    while b:
        if b & 1: r ^= a << k
        b >>= 1; k += 1
    return reduce(r, f, n)
def gcd(a, b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a
def x_pow_2k(k, f, n):
    r = 2
    for _ in range(k): r = square(r, f, n)
    return r
def irreducible(f):
    n = f.bit_length() - 1
    if x_pow_2k(n, f, n) != 2: return False
    for q in [p for p in range(2, n + 1) if n % p == 0 and all(p % r for r in range(2, p))]:
        if gcd(f, x_pow_2k(n // q, f, n) ^ 2) != 1: return False
    return True

n = int(sys.argv[1]); want = int(sys.argv[2])
t0 = time.time(); found = []
for c in range(3, n // 2):
    for b in range(2, c):
        for a in range(1, b):
            f = (1 << n) | (1 << c) | (1 << b) | (1 << a) | 1
            if irreducible(f):
                found.append((c, b, a)); print(f"X^{n} + X^{c} + X^{b} + X^{a} + 1", flush=True)
                if len(found) >= want: print(f"({time.time()-t0:.1f}s)"); sys.exit()

"""Repeat the related-input search with the lowest irreducible pentanomial of each degree."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, related_inputs as ss
from math import log2
def lowest_pentanomial(n):
    for c in range(3, n):
        for b in range(2, c):
            for a in range(1, b):
                f = (1 << n) | (1 << c) | (1 << b) | (1 << a) | 1
                if ss.irreducible(f): return f, (c, b, a)
for d, rp in [(16, 16), (16, 18), (16, 20), (16, 22), (16, 24), (20, 30)]:
    n = 2 * rp + 2; X = ss.all_inputs(d)
    f, ex = lowest_pentanomial(n)
    rng = np.random.default_rng(1000 * d + rp)
    counts = []
    for _ in range(3):
        G = rng.integers(0, 3, (rp, d))
        tot, per, _ = ss.count_related(ss.enc_nonsystematic(X, G), f, n)
        counts.append(tot)
    model = 2 * d - (rp + 2) * log2(3)
    print(f"d={d} r'={rp} n={n} modulus X^{n}+X^{ex[0]}+X^{ex[1]}+X^{ex[2]}+1  model {model:6.1f}  related over all shifts: {counts}", flush=True)

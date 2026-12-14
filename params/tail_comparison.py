"""Compare the tails 1||1 and 0||1 on the same codes and moduli (related inputs over all shifts)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, related_inputs as ss
from math import log2

def enc_tail(X, G, tail):           # bin1(z) || bin0(z) || tail
    z = (X @ G.T) % 3
    T = np.tile(np.array(tail, dtype=np.int64), (X.shape[0], 1))
    return ss.pack(np.hstack([(z == 2), (z == 1), T]).astype(np.int64))

import random
for d, rp in [(16, 14), (16, 16), (16, 18), (16, 20)]:
    n = 2 * rp + 2; X = ss.all_inputs(d)
    seed = 1000 * d + rp
    rng_py = random.Random(seed); rng = np.random.default_rng(seed)
    print(f"d={d} r'={rp} n={n}")
    for modname in ("sparse", "dense"):
        f = ss.sparse_modulus(n) if modname == "sparse" else ss.dense_modulus(n, rng_py)
        assert not (f >> (n - 1)) & 1 or modname == "dense"
        for _ in range(3):
            G = rng.integers(0, 3, (rp, d))
            res = {}
            for tail in ((1, 1), (0, 1)):
                tot, per, _ = ss.count_related(enc_tail(X, G, tail), f, n)
                res[tail] = (tot, per.get(1, 0))
            topbit = (f >> (n - 1)) & 1
            print(f"   {modname:6} X^(n-1) in f: {topbit}   tail 1||1: total {res[(1,1)][0]:4} (shift 1: {res[(1,1)][1]:3})   tail 0||1: total {res[(0,1)][0]:4} (shift 1: {res[(0,1)][1]:3})")
